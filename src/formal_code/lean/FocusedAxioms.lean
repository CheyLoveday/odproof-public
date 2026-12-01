import Lean

open Lean

-- Open the checked scratch as data. Its initializers and extension handlers
-- do not supply the query commands or stdout for this readback.
abbrev Readback := StateT Environment Id

instance : MonadEnv Readback where
  getEnv := get
  modifyEnv := modify

def main (roots : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `ODProofScratch }] {} (loadExts := false)
  let some index := env.getModuleIdx? `ODProofScratch
    | throw <| IO.userError "Compiled scratch module is missing"
  let data := env.header.moduleData[index.toNat]!
  for name in data.constNames do
    let (axioms, _) := ((collectAxioms name : Readback (Array Name)).run env)
    if axioms.contains `sorryAx then
      IO.eprintln s!"Unfinished scratch declaration: {name} uses sorryAx"
      return 1
  for query in roots do
    let parts := query.splitOn "="
    let raw := parts.head!
    let root := raw.toName
    let some declaration := env.find? root | do
      IO.eprintln s!"Unknown declaration: {raw}"
      return 1
    if let [_root, expected] := parts then
      let witness := expected.toName
      let some contract := env.find? witness | do
        IO.eprintln s!"Unknown frozen statement witness: {expected}"
        return 1
      let witnessModule := (env.getModuleIdxFor? witness).bind
        (fun idx => env.header.moduleNames[idx.toNat]?)
      let levels := declaration.levelParams.map Level.param
      let actualType := declaration.type
      let reviewedType := contract.type.instantiateLevelParams contract.levelParams levels
      if witnessModule != some `ODProofScratch ||
          contract.levelParams.length != levels.length || !actualType.equal reviewedType then
        IO.eprintln s!"Declaration statement differs from frozen scratch witness: {raw}"
        return 1
    let (axioms, _) := ((collectAxioms root : Readback (Array Name)).run env)
    let row := Json.mkObj [
      ("root", toJson raw), ("axioms", toJson (axioms.map Name.toString))
    ]
    IO.println row.compress
  return 0
