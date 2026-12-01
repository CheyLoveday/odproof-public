"""Linux-only containment primitives.  No unisolated execution fallback exists.

A trusted caller must supply an already delegated cgroup-v2 hierarchy whose
processes live in a protected ``supervisor`` leaf.  A fresh candidate leaf is
created and limited before a child is admitted.  Bubblewrap supplies disjoint
mount/PID/network/IPC/UTS/cgroup namespaces; it is not a cgroup substitute.
"""

from __future__ import annotations

import os
import re
import resource
import selectors
import stat
import subprocess
import sys
import time
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import IO, BinaryIO, cast

from formal_code import source

_PROGRESS_INTERVAL = 10.0
_MAX_READ = 16_384
_MAX_COUNTER = (1 << 63) - 1
_DIGEST = re.compile(r"[0-9a-f]{32}\Z")
_NUMBER = re.compile(rb"(?:0|[1-9][0-9]{0,18})\n?\Z")
_FIELD = re.compile(rb"([a-z][a-z0-9_]*(?:\.[a-z][a-z0-9_]*)*) ([0-9]+)\Z")


class NativeError(RuntimeError):
    """A required native control is unavailable, changed, or unresolved."""


class ResourceLimitExceeded(NativeError):
    """A sticky cgroup resource event occurred."""

    def __init__(self, message: str, sample: CgroupSample):
        super().__init__(message)
        self.sample = sample


@dataclass(frozen=True, slots=True)
class Allocation:
    """One explicit finite stage selection, not a workload-size prediction."""

    memory_bytes: int
    supervisor_reserve_bytes: int
    processes: int
    cpu_quota_us: int
    cpu_period_us: int
    wall_seconds: float
    log_bytes: int
    storage_bytes: int

    def __post_init__(self) -> None:
        integers = (
            self.memory_bytes,
            self.supervisor_reserve_bytes,
            self.processes,
            self.cpu_quota_us,
            self.cpu_period_us,
            self.log_bytes,
            self.storage_bytes,
        )
        if any(type(value) is not int or value <= 0 for value in integers):
            raise NativeError("Every native allocation must be a positive integer")
        if type(self.wall_seconds) not in (int, float) or not 0 < self.wall_seconds <= 365 * 86400:
            raise NativeError("A finite positive wall deadline is required")
        if not 1_000 <= self.cpu_period_us <= 1_000_000:
            raise NativeError("CPU period is outside the cgroup-v2 interface range")
        if not 1_000 <= self.cpu_quota_us <= 64 * self.cpu_period_us:
            raise NativeError("CPU quota is outside the selected interface range")


@dataclass(frozen=True, slots=True)
class CgroupSample:
    cpu_ms: int
    memory_peak_bytes: int
    tasks: int
    memory_events: tuple[tuple[str, int], ...]
    pid_max_events: int
    memory_current_bytes: int | None = None


@dataclass(frozen=True, slots=True)
class Mount:
    """An explicitly selected bind mount in the candidate filesystem."""

    source: Path
    destination: str
    writable: bool = False

    def __post_init__(self) -> None:
        destination = PurePosixPath(self.destination)
        if (
            not isinstance(self.source, Path)
            or not self.source.is_absolute()
            or type(self.destination) is not str
            or not destination.is_absolute()
            or ".." in destination.parts
            or self.destination == "/"
            or type(self.writable) is not bool
        ):
            raise NativeError("Unsafe sandbox mount selection")


@dataclass(frozen=True, slots=True)
class ProcessResult:
    argv: tuple[str, ...]
    returncode: int | None
    complete: bool
    cleanup_confirmed: bool
    timed_out: bool
    output_limit_exceeded: bool
    log_bytes_retained: int
    log_truncated: bool
    resource_sample: CgroupSample | None
    resource_error: str | None
    elapsed_ms: int | None = None


def _number(raw: bytes) -> int:
    if _NUMBER.fullmatch(raw) is None:
        raise NativeError("Malformed cgroup counter")
    value = int(raw)
    if value > _MAX_COUNTER:
        raise NativeError("Cgroup counter exceeds the supported integer range")
    return value


def _fields(raw: bytes, required: frozenset[str]) -> dict[str, int]:
    if not 0 < len(raw) <= _MAX_READ:
        raise NativeError("Missing or oversized cgroup fields")
    values: dict[str, int] = {}
    for line in raw.splitlines():
        match = _FIELD.fullmatch(line)
        if match is None:
            raise NativeError("Malformed cgroup field")
        name = match[1].decode("ascii")
        if name in values:
            raise NativeError("Duplicate cgroup field")
        values[name] = _number(match[2])
    if not required <= values.keys():
        raise NativeError("Required cgroup field is absent")
    return values


def _proc_read(name: str, limit: int = _MAX_READ) -> bytes:
    """Read a bounded kernel interface, never an operator-supplied substitute."""
    try:
        with Path(name).open("rb") as stream:
            raw = stream.read(limit + 1)
        if not raw or len(raw) > limit:
            raise NativeError(f"Missing or oversized kernel interface: {name}")
        return raw
    except OSError as error:
        raise NativeError(f"Cannot observe kernel interface: {name}") from error


def _kernel_path(raw: bytes) -> PurePosixPath:
    try:
        value = raw.decode("utf-8", "strict")
        path = PurePosixPath(value)
        if (
            not path.is_absolute()
            or value.startswith("//")
            or str(path) != value
            or ".." in path.parts
            or "\x00" in value
        ):
            raise NativeError("Unsafe or namespace-relative cgroup path")
        return path
    except UnicodeError as error:
        raise NativeError("Invalid kernel path encoding") from error


def _membership() -> PurePosixPath:
    if sys.platform != "linux":
        raise NativeError("Native verification requires Linux")
    rows = _proc_read("/proc/self/cgroup").splitlines()
    if len(rows) != 1 or not rows[0].startswith(b"0::/"):
        raise NativeError("A single unified cgroup-v2 membership is required")
    return _kernel_path(rows[0][3:])


@dataclass(frozen=True, slots=True)
class _CgroupMount:
    point: Path
    root: PurePosixPath
    device: int


def _mount_path(raw: bytes) -> PurePosixPath:
    # proc(5) escapes these four bytes; do not apply a general escape decoder.
    value = re.sub(rb"\\(040|011|012|134)", lambda m: bytes([int(m[1], 8)]), raw)
    return _kernel_path(value)


def _cgroup_mount(path: Path) -> _CgroupMount:
    """Use the most specific actual mount, including non-cgroup overmounts."""
    matches: list[tuple[Path, list[bytes], list[bytes]]] = []
    for row in _proc_read("/proc/self/mountinfo", 1024**2).splitlines():
        before, separator, after = row.partition(b" - ")
        fields, filesystem = before.split(), after.split()
        if not separator or len(fields) < 6 or len(filesystem) != 3:
            raise NativeError("Malformed process mount information")
        point = Path(str(_mount_path(fields[4])))
        if path.is_relative_to(point):
            matches.append((point, fields, filesystem))
    if not matches:
        raise NativeError("Selected cgroup path has no observable mount")
    depth = max(len(point.parts) for point, _, _ in matches)
    selected = [row for row in matches if len(row[0].parts) == depth]
    if len(selected) != 1:
        raise NativeError("Ambiguous stacked cgroup mount; qualification required")
    point, fields, filesystem = selected[0]
    if filesystem[0] != b"cgroup2":
        raise NativeError("Selected hierarchy is not on an actual cgroup-v2 mount")
    device = fields[2].split(b":")
    if len(device) != 2 or not all(re.fullmatch(rb"[0-9]+", n) for n in device):
        raise NativeError("Invalid cgroup mount device")
    return _CgroupMount(point, _mount_path(fields[3]), os.makedev(*map(int, device)))


def _directory_identity(path: Path) -> tuple[int, int]:
    descriptor = source._open_directory(path)
    try:
        value = os.fstat(descriptor)
        return value.st_dev, value.st_ino
    finally:
        os.close(descriptor)


def _supervisor_membership(root: Path) -> _CgroupMount:
    """Require actual controller membership, not a plausible reserve pathname."""
    before = _membership()
    supervisor = root / "supervisor"
    mount = _cgroup_mount(supervisor)
    logical = mount.root.joinpath(*supervisor.relative_to(mount.point).parts)
    if logical != before:
        raise NativeError("The controller is not in the selected supervisor leaf")
    parent_mount = _cgroup_mount(root)
    if parent_mount != mount:
        raise NativeError("Supervisor and delegated parent have different mount identities")
    observed = mount.point.joinpath(*before.relative_to(mount.root).parts)
    identity = _directory_identity(supervisor)
    if identity[0] != mount.device or identity != _directory_identity(observed):
        raise NativeError("Supervisor cgroup directory identity does not match membership")
    pids = _root_read(supervisor, "cgroup.procs").splitlines()
    if any(_number(pid) == 0 for pid in pids) or str(os.getpid()).encode() not in pids:
        raise NativeError("Controller PID is absent from the actual supervisor cgroup")
    if _membership() != before or _cgroup_mount(supervisor) != mount:
        raise NativeError("Controller membership or mount changed during admission")
    return mount


def delegated_root(explicit: Path | None = None) -> Path:
    """Locate a prepared domain without moving processes or changing privilege."""
    membership = _membership()
    if explicit is not None:
        root = source._absolute(explicit)
        if root.name in {"", ".", ".."}:
            raise NativeError("Invalid delegated cgroup root")
        return root
    if membership.name != "supervisor":
        raise NativeError(
            "A prepared DelegateSubgroup=supervisor cgroup is required; "
            "the current process is not in its supervisor leaf"
        )
    # The conventional mount need not be /sys/fs/cgroup. Resolve every visible
    # cgroup2 view and require a unique actual directory identity.
    candidates: dict[tuple[int, int], Path] = {}
    for row in _proc_read("/proc/self/mountinfo", 1024**2).splitlines():
        before, _, after = row.partition(b" - ")
        fields = before.split()
        if after.split()[:1] != [b"cgroup2"] or len(fields) < 6:
            continue
        mount_root = _mount_path(fields[3])
        if membership.is_relative_to(mount_root):
            point = Path(str(_mount_path(fields[4])))
            supervisor = point.joinpath(*membership.relative_to(mount_root).parts)
            root = supervisor.parent
            _supervisor_membership(root)
            candidates[_directory_identity(supervisor)] = root
    if len(candidates) != 1:
        raise NativeError("Cannot uniquely resolve the controller's supervisor cgroup mount")
    return next(iter(candidates.values()))


def _root_read(root: Path, name: str) -> bytes:
    fd = source._open_directory(root)
    try:
        descriptor = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=fd)
        try:
            raw = os.read(descriptor, _MAX_READ + 1)
            if len(raw) > _MAX_READ or os.read(descriptor, 1):
                raise NativeError("Oversized cgroup control")
            return raw
        finally:
            os.close(descriptor)
    except OSError as error:
        raise NativeError(f"Cannot read delegated cgroup control {name}: {error}") from error
    finally:
        os.close(fd)


def inspect_delegated_root(root: Path, allocation: Allocation) -> None:
    """Fail before candidate execution unless the parent/reserve is usable."""
    if type(allocation) is not Allocation:
        raise NativeError("An explicit native allocation is required")
    try:
        mount = _supervisor_membership(root)
        if _root_read(root, "cgroup.procs") != b"":
            raise NativeError("Delegated parent must contain no direct processes")
        controllers = set(_root_read(root, "cgroup.controllers").split())
        enabled = set(_root_read(root, "cgroup.subtree_control").split())
        if not {b"cpu", b"memory", b"pids"} <= controllers:
            raise NativeError("Delegated cpu, memory and pids controllers are required")
        # The kernel returns bare controller names.  The +/- prefixes belong
        # only to commands written to cgroup.subtree_control, not its readback.
        if not {b"cpu", b"memory", b"pids"} <= enabled:
            raise NativeError("Delegated cpu, memory and pids distribution must be pre-enabled")
        supervisor = root / "supervisor"
        reserve = _number(_root_read(supervisor, "memory.low"))
        if reserve < allocation.supervisor_reserve_bytes:
            raise NativeError("The independent supervisor memory reserve is too small")
        tasks = _root_read(supervisor, "pids.max").strip()
        if tasks != b"max" and _number(tasks) < 2:
            raise NativeError("The supervisor has no independent task reserve")
        # Prove writability of only fresh-child creation and parent membership
        # controls without modifying them.  Actual configure/join checks follow.
        if not os.access(root, os.W_OK | os.X_OK):
            raise NativeError("The delegated cgroup directory is not writable")
        _inspect_capacity(root, mount, allocation)
    except OSError as error:
        raise NativeError(f"Cannot inspect delegated cgroup root: {error}") from error


def _inspect_capacity(root: Path, mount: _CgroupMount, allocation: Allocation) -> None:
    """Necessary observed ceilings, not a workload forecast or a RAM guarantee."""
    totals = [
        row for row in _proc_read("/proc/meminfo").splitlines() if row.startswith(b"MemTotal:")
    ]
    if len(totals) != 1 or (match := re.fullmatch(rb"MemTotal: +([0-9]+) kB", totals[0])) is None:
        raise NativeError("Cannot observe guest physical memory capacity")
    selected = allocation.memory_bytes + allocation.supervisor_reserve_bytes
    if selected > _number(match[1]) * 1024:
        raise NativeError("Candidate memory plus supervisor reserve exceeds guest physical memory")
    cursor = root
    while cursor != mount.point:
        # Hidden ancestors above a delegated mount are not observable. They
        # remain a host-qualification obligation; do not invent their capacity.
        maximum = _root_read(cursor, "memory.max").strip()
        if maximum != b"max" and selected > _number(maximum):
            raise NativeError(
                "Candidate memory plus supervisor reserve exceeds ancestor memory.max"
            )
        task_maximum = _root_read(cursor, "pids.max").strip()
        if task_maximum != b"max" and allocation.processes + 2 > _number(task_maximum):
            raise NativeError("Candidate tasks plus supervisor reserve exceeds ancestor pids.max")
        cursor = cursor.parent


def _create_candidate(root: Path, run_id: str) -> tuple[int, tuple[int, int, int, int]]:
    if type(run_id) is not str or _DIGEST.fullmatch(run_id) is None:
        raise NativeError("A fresh 128-bit run identity is required")
    parent_fd = source._open_directory(root)
    child_fd: int | None = None
    try:
        name = "candidate-" + run_id
        os.mkdir(name, 0o755, dir_fd=parent_fd)
        child_fd = os.open(name, source._DIR_FLAGS, dir_fd=parent_fd)
        value = os.fstat(child_fd)
        if not stat.S_ISDIR(value.st_mode):
            raise NativeError("Candidate cgroup is not a directory")
        identity = (value.st_dev, value.st_ino, value.st_mode, value.st_uid)
        return child_fd, identity
    except OSError as error:
        if child_fd is not None:
            os.close(child_fd)
        raise NativeError(f"Cannot create the fresh candidate cgroup: {error}") from error
    finally:
        os.close(parent_fd)


class OwnedCgroup:
    """One fresh protected leaf, configured once and then closed to admission."""

    _READ = frozenset(
        {
            "cgroup.type",
            "cgroup.events",
            "cgroup.procs",
            "cgroup.subtree_control",
            "cpu.max",
            "cpu.stat",
            "memory.max",
            "memory.swap.max",
            "memory.oom.group",
            "memory.current",
            "memory.peak",
            "memory.swap.current",
            "memory.events",
            "pids.max",
            "pids.current",
            "pids.events",
        }
    )
    _WRITE = frozenset(
        {
            "cpu.max",
            "memory.max",
            "memory.swap.max",
            "memory.oom.group",
            "pids.max",
            "cgroup.procs",
            "cgroup.kill",
        }
    )

    def __init__(self, fd: int, identity: tuple[int, int, int, int], allocation: Allocation):
        if type(fd) is not int or fd < 0 or type(allocation) is not Allocation:
            raise NativeError("Invalid owned cgroup selection")
        self.fd = os.dup(fd)
        self.identity = identity
        self.allocation = allocation
        self.armed = False
        self.stopped = False
        self._configuration_attempted = False
        self._counters: dict[str, int] = {}
        try:
            os.set_inheritable(self.fd, False)
            self._root()
        except BaseException:
            self.close()
            raise

    @classmethod
    def create(cls, root: Path, run_id: str, allocation: Allocation) -> OwnedCgroup:
        inspect_delegated_root(root, allocation)
        fd, identity = _create_candidate(root, run_id)
        try:
            return cls(fd, identity, allocation)
        finally:
            os.close(fd)

    def __enter__(self) -> OwnedCgroup:
        return self

    def __exit__(self, kind: object, value: object, traceback: object) -> None:
        try:
            if not self.stopped:
                self.kill()
        finally:
            self.close()

    def close(self) -> None:
        if self.fd >= 0:
            descriptor, self.fd = self.fd, -1
            os.close(descriptor)

    def _root(self) -> None:
        value = os.fstat(self.fd)
        observed = (value.st_dev, value.st_ino, value.st_mode, value.st_uid)
        if not stat.S_ISDIR(value.st_mode) or observed != self.identity or value.st_mode & 0o022:
            raise NativeError("Candidate cgroup identity or ownership changed")

    def _open(self, name: str, *, write: bool = False) -> int:
        if name not in (self._WRITE if write else self._READ):
            raise NativeError("Unknown cgroup operation")
        self._root()
        descriptor = os.open(
            name,
            (os.O_WRONLY if write else os.O_RDONLY) | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC,
            dir_fd=self.fd,
        )
        try:
            self._control(descriptor)
            return descriptor
        except BaseException:
            os.close(descriptor)
            raise

    def _control(self, descriptor: int) -> None:
        value = os.fstat(descriptor)
        if (
            not stat.S_ISREG(value.st_mode)
            or value.st_nlink != 1
            or value.st_uid != self.identity[3]
            or value.st_mode & 0o022
            or value.st_dev != self.identity[0]
        ):
            raise NativeError("Unsafe or changed cgroup control")

    def _read(self, name: str) -> bytes:
        descriptor = self._open(name)
        try:
            raw = bytearray()
            while len(raw) <= _MAX_READ:
                chunk = os.read(descriptor, _MAX_READ + 1 - len(raw))
                if not chunk:
                    break
                raw.extend(chunk)
            if len(raw) > _MAX_READ:
                raise NativeError("Oversized cgroup control")
            self._control(descriptor)
            self._root()
            return bytes(raw)
        finally:
            os.close(descriptor)

    def _write(self, name: str, value: bytes) -> None:
        descriptor = self._open(name, write=True)
        try:
            if os.write(descriptor, value) != len(value):
                raise NativeError("Partial cgroup write; state is unresolved")
            self._control(descriptor)
            self._root()
        finally:
            os.close(descriptor)

    def _settings(self) -> dict[str, bytes]:
        selected = self.allocation
        return {
            "memory.max": f"{selected.memory_bytes}\n".encode(),
            "memory.swap.max": b"0\n",
            "memory.oom.group": b"1\n",
            "pids.max": f"{selected.processes}\n".encode(),
            "cpu.max": f"{selected.cpu_quota_us} {selected.cpu_period_us}\n".encode(),
        }

    def configure(self) -> None:
        if self._configuration_attempted or self.stopped:
            raise NativeError("A candidate cgroup cannot be reused")
        self._configuration_attempted = True
        if self._read("cgroup.type") != b"domain\n":
            raise NativeError("Unsupported cgroup topology")
        if self._read("cgroup.subtree_control") not in (b"", b"\n"):
            raise NativeError("A private leaf cgroup is required")
        if self.empty() is not True or self._read("cgroup.procs") != b"":
            raise NativeError("A fresh empty candidate cgroup is required")
        sample = self._observe()
        if (
            sample.cpu_ms != 0
            or sample.memory_peak_bytes != 0
            or sample.tasks != 0
            or any(value for _, value in sample.memory_events)
            or sample.pid_max_events != 0
            or any(self._counters.values())
        ):
            raise NativeError("Previously used candidate cgroup refused")
        descriptor = self._open("cgroup.kill", write=True)
        os.close(descriptor)  # Confirm cleanup is available before admission.
        for name, value in self._settings().items():
            self._write(name, value)
        for name, expected in self._settings().items():
            if self._read(name) != expected:
                raise NativeError("A configured cgroup limit differs from the selection")
        self.armed = True

    def _observe(self) -> CgroupSample:
        cpu = _fields(self._read("cpu.stat"), frozenset({"usage_usec", "user_usec", "system_usec"}))
        memory = _number(self._read("memory.current"))
        peak = _number(self._read("memory.peak"))
        tasks = _number(self._read("pids.current"))
        swap = _number(self._read("memory.swap.current"))
        memory_events = _fields(self._read("memory.events"), frozenset({"max", "oom", "oom_kill"}))
        pid_events = _fields(self._read("pids.events"), frozenset({"max"}))
        self._counter("cpu.usage_usec", cpu["usage_usec"])
        self._counter("memory.peak", peak)
        for name, value in memory_events.items():
            self._counter("memory.events." + name, value)
        self._counter("pids.events.max", pid_events["max"])
        if peak < memory or swap != 0:
            raise NativeError("Contradictory cgroup memory observation")
        sample = CgroupSample(
            (cpu["usage_usec"] + 999) // 1000,
            peak,
            tasks,
            tuple(sorted(memory_events.items())),
            pid_events["max"],
            memory,
        )
        if any(memory_events.get(name, 0) for name in ("max", "oom", "oom_kill", "oom_group_kill")):
            raise ResourceLimitExceeded("CGROUP_MEMORY_LIMIT", sample)
        if pid_events["max"]:
            raise ResourceLimitExceeded("CGROUP_PROCESS_LIMIT", sample)
        return sample

    def _counter(self, name: str, value: int) -> None:
        if value < self._counters.get(name, 0):
            raise NativeError("Sticky cgroup counter decreased or reset")
        self._counters[name] = value

    def sample(self) -> CgroupSample:
        if not self.armed:
            raise NativeError("Candidate cgroup limits were not configured")
        for name, expected in self._settings().items():
            if self._read(name) != expected:
                raise NativeError("Candidate cgroup limit changed during execution")
        return self._observe()

    def contains(self, pid: int) -> bool:
        if type(pid) is not int or not 0 < pid < (1 << 31):
            raise NativeError("Invalid candidate PID")
        values = tuple(_number(line) for line in self._read("cgroup.procs").splitlines())
        return pid in values

    def join(self, pid: int) -> None:
        """Join one process while admission is closed; used before exec/release."""
        if not self.armed or self.stopped:
            raise NativeError("Candidate admission is not open")
        self._write("cgroup.procs", f"{pid}\n".encode())

    def kill(self) -> None:
        self.stopped = True
        self._write("cgroup.kill", b"1\n")

    def empty(self) -> bool:
        first = _fields(self._read("cgroup.events"), frozenset({"populated", "frozen"}))
        if first["populated"] not in (0, 1) or first["frozen"] != 0:
            raise NativeError("Candidate cgroup is frozen or has invalid events")
        count = _number(self._read("pids.current"))
        last = _fields(self._read("cgroup.events"), frozenset({"populated", "frozen"}))
        return first["populated"] == count == last["populated"] == 0


def _wait_for_empty(group: OwnedCgroup, timeout_seconds: float = 5.0) -> bool:
    """Observe actual emptiness after kill; task retirement can finish later."""
    deadline = time.monotonic() + timeout_seconds
    while True:
        if group.empty():
            return True
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return False
        time.sleep(min(0.01, remaining))


def sandbox_argv(
    command: tuple[str, ...],
    *,
    mounts: tuple[Mount, ...],
    environment: dict[str, str],
    block_fd: int,
    working_directory: str = "/work",
) -> tuple[str, ...]:
    """Build the fixed role sandbox; only selected paths cross its boundary."""
    if not command or any(type(arg) is not str or not arg or "\x00" in arg for arg in command):
        raise NativeError("Invalid trusted sandbox command")
    if type(block_fd) is not int or block_fd < 0:
        raise NativeError("Invalid admission descriptor")
    result = [
        "/usr/bin/bwrap",
        "--unshare-user",
        "--unshare-pid",
        "--unshare-net",
        "--unshare-ipc",
        "--unshare-uts",
        "--unshare-cgroup",
        "--disable-userns",
        "--cap-drop",
        "ALL",
        "--new-session",
        "--die-with-parent",
        "--clearenv",
        "--setenv",
        "LANG",
        "C",
        "--setenv",
        "HOME",
        "/work/home",
        "--setenv",
        "TMPDIR",
        "/work/tmp",
        "--ro-bind",
        "/usr",
        "/usr",
        "--symlink",
        "usr/bin",
        "/bin",
        "--symlink",
        "usr/lib",
        "/lib",
        "--symlink",
        "usr/lib64",
        "/lib64",
        "--proc",
        "/proc",
        "--dir",
        "/dev",
        "--dev-bind",
        "/dev/null",
        "/dev/null",
        "--dev-bind",
        "/dev/zero",
        "/dev/zero",
        "--dev-bind",
        "/dev/urandom",
        "/dev/urandom",
    ]
    destinations: set[str] = set()
    for mount in mounts:
        if type(mount) is not Mount or mount.destination in destinations:
            raise NativeError("Duplicate or invalid sandbox mount")
        destinations.add(mount.destination)
        result.extend(
            ["--bind" if mount.writable else "--ro-bind", str(mount.source), mount.destination]
        )
    result.extend(["--dir", "/work", "--dir", "/work/home", "--dir", "/work/tmp"])
    selected_environment = {"PATH": "/opt/lean/bin:/usr/local/bin:/usr/bin:/bin", **environment}
    for name, value in selected_environment.items():
        if (
            type(name) is not str
            or re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name) is None
            or type(value) is not str
            or "\x00" in value
        ):
            raise NativeError("Invalid sandbox environment")
        result.extend(["--setenv", name, value])
    result.extend(
        [
            "--remount-ro",
            "/",
            "--chdir",
            working_directory,
            "--block-fd",
            str(block_fd),
            "--",
            *command,
        ]
    )
    return tuple(result)


def _join_before_exec(group: OwnedCgroup) -> None:
    group.join(os.getpid())
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


@dataclass(frozen=True, slots=True)
class ProcessProgress:
    pid: int
    elapsed_ms: int
    log_bytes: int
    sample: CgroupSample | None


def run_sandboxed(
    group: OwnedCgroup,
    command: tuple[str, ...],
    *,
    mounts: tuple[Mount, ...],
    environment: dict[str, str],
    stdout: BinaryIO,
    stderr: BinaryIO,
    working_directory: str = "/work",
    progress: Callable[[ProcessProgress], None] | None = None,
    cancel_requested: Callable[[], bool] | None = None,
) -> ProcessResult:
    """Run one fixed trusted command after confirmed limited membership.

    The command names trusted executables, never a candidate-selected shell.
    Logs are incrementally bounded.  The final cgroup kill handles descendants;
    an unobserved cleanup or resource read never becomes a completed PASS.
    """
    if not group.armed or group.stopped:
        raise NativeError("A configured fresh candidate cgroup is required")
    read_fd, write_fd = os.pipe()
    os.set_inheritable(read_fd, True)
    os.set_inheritable(write_fd, False)
    argv = sandbox_argv(
        command,
        mounts=mounts,
        environment=environment,
        block_fd=read_fd,
        working_directory=working_directory,
    )
    process: subprocess.Popen[bytes] | None = None
    try:
        process = subprocess.Popen(
            argv,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env={},
            close_fds=True,
            pass_fds=(read_fd,),
            preexec_fn=lambda: _join_before_exec(group),
        )
        os.close(read_fd)
        read_fd = -1
        started = time.monotonic()
        deadline = started + group.allocation.wall_seconds
        while not group.contains(process.pid):
            if process.poll() is not None:
                raise NativeError("Candidate admission process exited before release")
            if time.monotonic() >= deadline:
                raise NativeError("Candidate cgroup membership was not confirmed")
            time.sleep(0.002)
        cancelled = cancel_requested is not None and cancel_requested()
        if not cancelled and os.write(write_fd, b"1") != 1:
            raise NativeError("Could not release the admitted candidate")
        os.close(write_fd)
        write_fd = -1
    except BaseException:
        if process is not None:
            try:
                group.kill()
            finally:
                process.wait()
        raise
    finally:
        if read_fd >= 0:
            os.close(read_fd)
        if write_fd >= 0:
            os.close(write_fd)

    assert process.stdout is not None and process.stderr is not None
    streams = {process.stdout: stdout, process.stderr: stderr}
    selector = selectors.DefaultSelector()
    for stream in streams:
        os.set_blocking(stream.fileno(), False)
        selector.register(stream, selectors.EVENT_READ)
    timed_out = output_exceeded = truncated = False
    next_progress = started
    retained = 0
    monitor_errors: list[str] = []
    kill_error: str | None = None
    cleanup_deadline: float | None = None

    def stop() -> float:
        nonlocal cleanup_deadline, kill_error
        if cleanup_deadline is None:
            cleanup_deadline = time.monotonic() + 5
            try:
                group.kill()
            except (OSError, NativeError) as error:
                kill_error = str(error)
        return cleanup_deadline

    if cancelled:
        stop()
    while selector.get_map() or (cleanup_deadline is None and process.poll() is None):
        now = time.monotonic()
        if cleanup_deadline is None:
            if cancel_requested is not None and cancel_requested():
                cancelled = True
                stop()
            elif now >= deadline:
                timed_out = True
                stop()
            elif progress is not None and now >= next_progress and process.poll() is None:
                live_sample = None
                try:
                    live_sample = group.sample()
                except ResourceLimitExceeded as error:
                    live_sample = error.sample
                except (OSError, NativeError):
                    # A diagnostic snapshot cannot stand in for final observation.
                    pass
                try:
                    progress(
                        ProcessProgress(
                            process.pid, int((now - started) * 1000), retained, live_sample
                        )
                    )
                except (OSError, ValueError):
                    progress = None
                next_progress = now + _PROGRESS_INTERVAL
        remaining = (deadline if cleanup_deadline is None else cleanup_deadline) - now
        if remaining <= 0:
            monitor_errors.append("Candidate log pipes did not close after cleanup request")
            break
        wait = min(0.05, remaining)
        if not selector.get_map():
            time.sleep(wait)
            continue
        events = selector.select(wait)
        for key, _ in events:
            stream = cast("IO[bytes]", key.fileobj)
            sink = streams[stream]
            try:
                chunk = os.read(stream.fileno(), 65536)
                if not chunk:
                    selector.unregister(stream)
                    stream.close()
                    continue
                allowance = group.allocation.log_bytes - retained
                kept = chunk[: max(0, allowance)]
                if kept:
                    sink.write(kept)
                    sink.flush()
                    retained += len(kept)
                if len(kept) != len(chunk):
                    truncated = True
                    output_exceeded = True
                    stop()
            except (OSError, ValueError) as error:
                monitor_errors.append(str(error))
                stop()
                selector.unregister(stream)
                stream.close()
    elapsed_ms = int((time.monotonic() - started) * 1000)
    selector.close()
    for stream in streams:
        stream.close()

    returncode = process.poll()
    reap_deadline = stop()
    if returncode is None:
        try:
            returncode = process.wait(timeout=max(0.0, reap_deadline - time.monotonic()))
        except subprocess.TimeoutExpired:
            monitor_errors.append("Candidate reaping timed out")
    log_sync_failed = False
    for sink in streams.values():
        try:
            sink.flush()
            os.fsync(sink.fileno())
        except (OSError, ValueError) as error:
            monitor_errors.append(str(error))
            log_sync_failed = True
    cleanup_confirmed = False
    resource_error: str | None = kill_error
    if log_sync_failed:
        resource_error = (
            "LOG_SYNC_FAILED" if resource_error is None else resource_error + ";LOG_SYNC_FAILED"
        )
    if cancelled:
        resource_error = "CANCELLED" if resource_error is None else f"CANCELLED;{resource_error}"
    if returncode is not None and kill_error is None:
        try:
            cleanup_confirmed = _wait_for_empty(group)
        except (OSError, NativeError) as error:
            resource_error = (
                str(error) if resource_error is None else resource_error + ";" + str(error)
            )
    # Sample after the independent cleanup observation so final task counts and
    # late sticky events are retained, including the counters on exhaustion.
    sample: CgroupSample | None = None
    try:
        sample = group.sample()
    except ResourceLimitExceeded as error:
        sample = error.sample
        resource_error = str(error) if resource_error is None else resource_error + ";" + str(error)
    except (OSError, NativeError) as error:
        resource_error = str(error) if resource_error is None else resource_error + ";" + str(error)
        monitor_errors.append(str(error))
    return ProcessResult(
        argv,
        returncode,
        returncode is not None and not truncated and not monitor_errors,
        cleanup_confirmed,
        timed_out,
        output_exceeded,
        retained,
        truncated,
        sample,
        resource_error,
        elapsed_ms,
    )
