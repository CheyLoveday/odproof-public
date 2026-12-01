-- Trusted judge source: parses only NDJSON, never imports a candidate olean.
import Lake.Check.Compare
import Lake.Check.Axioms
import Lean.Data.Json.FromToJson
import NameCodec
import Interfaces

open Lean LeanExport Lake.Check

-- Exact primitive roots used by Lake 4.35.0's comparator.
def primitives : Array Name := #[
  `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod,
  `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft,
  `Nat.shiftRight, `String.ofList, `Char.ofNat, `List, `eagerReduce,
  `Nat, `String, `String.mk, `Char, `optParam, `autoParam, `semiOutParam, `outParam]

-- Fixed constructor read-back only. No candidate evaluator or olean import.
def claimNat? (e : Expr) : Option Nat := do
  let e := e.consumeMData
  let n ← match e with
    | .lit (.natVal n) => some n
    | _ => e.nat?
  if n > 9223372036854775807 then none
  else if e.equal (mkRawNatLit n) || e.equal (mkNatLit n) then some n else none

def claimInt? (e : Expr) : Option Int := do
  let e := e.consumeMData
  let n ← e.int?
  if n < -9223372036854775808 || n > 9223372036854775807 then none
  else if e.equal (mkIntLit n) then some n else none

def claimScalar? (e : Expr) : Option Json := do
  let e := e.consumeMData
  if let some n := claimNat? e then
    some <| Json.mkObj [("kind", toJson "natural"), ("value", toJson n)]
  else if let some n := claimInt? e then
    some <| Json.mkObj [("kind", toJson "integer"), ("value", toJson n)]
  else if e.equal (mkConst ``Bool.true) then
    some <| Json.mkObj [("kind", toJson "boolean"), ("value", toJson true)]
  else if e.equal (mkConst ``Bool.false) then
    some <| Json.mkObj [("kind", toJson "boolean"), ("value", toJson false)]
  else none

def claimName? (e : Expr) : Option Name := do
  let .const n [] := e.consumeMData | none
  some n

def protectedClaimName? (protectedNames : Array Name) (e : Expr) : Option Name := do
  let name ← claimName? e
  if protectedNames.contains name then some name else none

def claimResult? (protectedNames : Array Name) (e : Expr) : Option Json := do
  let e := e.consumeMData
  if let some n := protectedClaimName? protectedNames e then
    some <| Json.mkObj [("numerator", toJson n.toString), ("denominator", Json.null)]
  else if e.isAppOfArity ``Prod.mk 4 then
    let args := e.getAppArgs
    let n ← protectedClaimName? protectedNames args[2]!
    let d ← protectedClaimName? protectedNames args[3]!
    if !((args[0]!.equal (mkConst ``Nat) || args[0]!.equal (mkConst ``Int)) && args[1]!.equal (mkConst ``Nat)) then none
    else some <| Json.mkObj [("numerator", toJson n.toString), ("denominator", toJson d.toString)]
  else none

def claimArgument? (protectedNames : Array Name) (e : Expr) : Option Json := do
  if let some scalar := claimScalar? e then some scalar
  else if let some n := protectedClaimName? protectedNames e then
    some <| Json.mkObj [("kind", toJson "declaration"), ("name", toJson n.toString)]
  else
    let pair ← claimResult? protectedNames e
    let n ← (pair.getObjValAs? String "numerator").toOption
    let d ← (pair.getObjValAs? String "denominator").toOption
    some <| Json.mkObj [("kind", toJson "rational_ref"), ("numerator", toJson n), ("denominator", toJson d)]

def claimEndpoint? (protectedNames : Array Name) (info : ConstantInfo) : Option Json := do
  let .thmInfo d := info | none
  let type := d.type.consumeMData
  let equality := type.isAppOfArity ``Eq 3
  let expression := if equality then type.getAppArgs[1]! else type
  let .const function [] := expression.getAppFn | none
  if !protectedNames.contains function then none else do
    let args := expression.getAppArgs
    if args.size > 512 then none else do
      let arguments ← args.mapM (claimArgument? protectedNames)
      let result ← if equality then claimResult? protectedNames type.getAppArgs[2]! else some Json.null
      some <| Json.mkObj [("form", toJson (if equality then "equality" else "application")),
        ("function", toJson function.toString), ("arguments", Json.arr arguments), ("result", result)]

-- Match the reviewed soundness interface at the closed acceptance inputs.
-- The result does not depend on the chosen proof body of the application.
def claimCertificateJoins (soundness validity acceptance application : Expr) : Bool := Id.run do
  -- This join covers closed, constant-headed applications. An additional
  -- outer premise is not discharged by the checked validity and acceptance.
  let .const .. := application.consumeMData.getAppFn | return false
  let acceptance := acceptance.consumeMData
  if !acceptance.isAppOfArity ``Eq 3 then return false
  let equality := acceptance.getAppArgs
  if !equality[0]!.isConstOf ``Bool then return false
  let arguments := equality[1]!.getAppArgs
  if arguments.isEmpty || arguments.size > 512 then return false
  let mut quantified := soundness
  for _ in arguments do
    let .forallE _ _ body _ := quantified.consumeMData | return false
    quantified := body
  let .forallE _ valid afterValidity _ := quantified.consumeMData | return false
  let .forallE _ accepted result _ := afterValidity.consumeMData | return false
  if !valid.hasLooseBVars ||
      !(List.range arguments.size).any (fun i => result.hasLooseBVar (i + 2)) then return false
  let accepted := accepted.consumeMData
  if !accepted.isAppOfArity ``Eq 3 then return false
  let checker := accepted.getAppArgs[1]!
  -- All quantified inputs must occur in the soundness checker premise.
  -- Otherwise substituting under unused binders could erase an unrelated premise.
  if !checker.getAppFn.eqv equality[1]!.getAppFn ||
      checker.getAppArgs.size != arguments.size then return false
  for i in [:arguments.size] do
    if !checker.getAppArgs[i]!.eqv (.bvar (arguments.size - i)) then return false
  let mut conclusion := soundness
  for argument in arguments do
    let .forallE _ _ body _ := conclusion.consumeMData | return false
    conclusion := body.instantiate1 argument
  -- Validity and acceptance are distinct, non-dependent proof premises.
  -- The protected equality and terminal statement remain checked by Lean.
  if validity.eqv application || validity.eqv acceptance then return false
  for premise in #[validity, acceptance] do
    let .forallE _ domain body _ := conclusion.consumeMData | return false
    if !domain.eqv premise || body.hasLooseBVar 0 then return false
    conclusion := body.lowerLooseBVars 1 1
  return conclusion.eqv application

def readCertificateJoins (config : Json) (lookup : Name → Option ConstantInfo) :
    IO (Array (Array String)) := do
  let .ok selection := config.getObjVal? "certificate_roles" | return #[]
  let rows ← IO.ofExcept selection.getArr?
  let mut result := #[]
  for row in rows do
    let roles ← readNames (Json.mkObj [("roles", row)]) "roles"
    let #[soundness, validity, acceptance, application] := roles
      | throw <| IO.userError "Four selected certificate roles required"
    let theoremType := fun name => do
      let .thmInfo info ← lookup name | none
      some info.type
    let joined := do
      claimCertificateJoins (← theoremType soundness) (← theoremType validity)
        (← theoremType acceptance) (← theoremType application)
    if joined == some true then
      result := result.push (roles.map Name.toString)
  return result

def claimScalarType (type : Expr) : Bool :=
  type.equal (mkConst ``Nat) || type.equal (mkConst ``Int) || type.equal (mkConst ``Bool) ||
    (type.isAppOfArity ``Prod 2 &&
      (type.getAppArgs[0]!.equal (mkConst ``Nat) || type.getAppArgs[0]!.equal (mkConst ``Int)) &&
      type.getAppArgs[1]!.equal (mkConst ``Nat))

def claimDataType (type : Expr) : Bool :=
  claimScalarType type || (type.isAppOfArity ``List 1 && claimScalarType type.getAppArgs[0]!)

def claimLiteralType (type : Expr) : Bool :=
  claimDataType type || (type.isAppOfArity ``List 1 &&
    type.getAppArgs[0]!.isAppOfArity ``Prod 2 &&
    type.getAppArgs[0]!.getAppArgs[0]!.equal (mkConst ``String) &&
    claimDataType type.getAppArgs[0]!.getAppArgs[1]!)

-- The exporter can share literal constructor spines through closed lets.
-- Follow only lexical bindings, leaving functions and other expressions opaque.
private partial def claimHead? (fuel : Nat) (bindings : List Expr) (e : Expr) :
    Option (Expr × List Expr) := do
  if fuel == 0 then none else
    match e.consumeMData with
    | .letE _ _ value body _ => claimHead? (fuel - 1) (value :: bindings) body
    | .bvar index =>
      let value :: outer := bindings.drop index | none
      claimHead? (fuel - 1) outer value
    | head => some (head, bindings)

-- The fuel and 512-cell list bound are operational read limits, not theorem bounds.
partial def claimData? (fuel : Nat) (lookup : Name → Option ConstantInfo)
    (protectedNames : Array Name) (type value : Expr) (bindings : List Expr := []) :
    Option Json := do
  if fuel == 0 then none else do
    let fuel := fuel - 1
    let type := type.consumeMData
    let (value, bindings) ← claimHead? fuel bindings value
    if let some name := claimName? value then
      if protectedNames.contains name then
        let some (.defnInfo d) := lookup name | none
        if !(d.type.equal type) then none else
          return ← claimData? fuel lookup protectedNames type d.value
    if type.equal (mkConst ``Nat) then
      let n ← claimNat? value
      return Json.mkObj [("kind", toJson "natural"), ("value", toJson n)]
    if type.equal (mkConst ``Int) then
      let n ← claimInt? value
      return Json.mkObj [("kind", toJson "integer"), ("value", toJson n)]
    if type.equal (mkConst ``Bool) then
      if value.equal (mkConst ``Bool.true) || value.equal (mkConst ``Bool.false) then
        return ← claimScalar? value
      else none
    if type.isAppOfArity ``Prod 2 && value.isAppOfArity ``Prod.mk 4 then
      let types := type.getAppArgs
      let args := value.getAppArgs
      if !(args[0]!.equal types[0]! && args[1]!.equal types[1]! && types[1]!.equal (mkConst ``Nat)) then none else do
        let n ← claimData? fuel lookup protectedNames types[0]! args[2]! bindings
        let d ← claimData? fuel lookup protectedNames types[1]! args[3]! bindings
        let numerator ← (n.getObjValAs? Int "value").toOption
        let denominator ← (d.getObjValAs? Nat "value").toOption
        if denominator == 0 then none else do
          let gcd := numerator.natAbs.gcd denominator
          return Json.mkObj [("kind", toJson "rational"),
            ("numerator", toJson (numerator / Int.ofNat gcd)),
            ("denominator", toJson (denominator / gcd))]
    if !type.isAppOfArity ``List 1 then none else do
      let element := type.getAppArgs[0]!
      let records := element.isAppOfArity ``Prod 2 && element.getAppArgs[0]!.equal (mkConst ``String)
      let rec collect (remaining : Nat) (xs : Expr) (scope : List Expr)
          (acc : Array Json) : Option (Array Json) := do
        if remaining == 0 then none else do
          let (xs, scope) ← claimHead? fuel scope xs
          if xs.isAppOfArity ``List.nil 1 && xs.getAppArgs[0]!.equal element then return acc
          if !xs.isAppOfArity ``List.cons 3 || acc.size >= 512 then none else do
            let args := xs.getAppArgs
            if !args[0]!.equal element then none else do
              let item ← if records then do
                let (head, headScope) ← claimHead? fuel scope args[1]!
                if !head.isAppOfArity ``Prod.mk 4 then none else do
                  let row := head.getAppArgs
                  if !(row[0]!.equal (mkConst ``String) && row[1]!.equal element.getAppArgs[1]!) then none else do
                    let (.lit (.strVal key), _) ← claimHead? fuel headScope row[2]! | none
                    if key.utf8ByteSize == 0 || key.utf8ByteSize > 128 then none else do
                      let data ← claimData? fuel lookup protectedNames row[1]! row[3]! headScope
                      pure <| Json.mkObj [("record_id", toJson key), ("value", data)]
                else claimData? fuel lookup protectedNames element args[1]! scope
              collect (remaining - 1) args[2]! scope (acc.push item)
      let rows ← collect 513 value bindings #[]
      return Json.mkObj [("kind", toJson (if records then "records" else "sequence")),
        ((if records then "records" else "items"), Json.arr rows)]

def claimLiteral? (lookup : Name → Option ConstantInfo) (protectedNames : Array Name)
    (info : ConstantInfo) : Option Json := do
  let .defnInfo d := info | none
  if !d.levelParams.isEmpty || !claimLiteralType d.type then none else
    claimData? 2048 lookup protectedNames d.type d.value

-- Charge complete encoded rows, commas and array brackets, never just values.
-- A selected readable row cannot disappear on overflow: refuse the whole read.
partial def readbackNodes : Json → Nat
  | .arr values => 1 + values.foldl (fun n value => n + readbackNodes value) 0
  | .obj values => 1 + values.foldl (fun n _ value => n + 1 + readbackNodes value) 0
  | _ => 1

def pushInventoryRow (rows : Array Json) (used limit : Nat) (row : Json)
    : IO (Array Json × Nat) := do
  let next := used + row.compress.utf8ByteSize + (if rows.isEmpty then 0 else 1)
  if next > limit then
    throw <| IO.Error.resourceExhausted none 0 "Complete claim readback exceeds encoded array capacity"
  pure (rows.push row, next)

def claimRow? (rows : Array Json) (used : Nat) (row : Json) : Option (Array Json × Nat) := do
  if readbackNodes row > 100000 then none else do
    let next := used + row.compress.utf8ByteSize + (if rows.isEmpty then 0 else 1)
    if next > 1048576 then none else some (rows.push row, next)

def readbackRefusal (name : Name) (reason : String) : Json :=
  Json.mkObj [("name", toJson name.toString), ("reason", toJson reason)]

def inspectorOutputFits (limit : Nat) (output : String) : Bool :=
  output.utf8ByteSize + 1 ≤ limit

private def rejectInspection (reason : String) : IO UInt32 := do
  IO.eprintln reason
  return 3

def main (args : List String) : IO UInt32 := do
  try
    let (inventoryOnly, selectedArgs, outputLimit) ← match args with
      | ["--inventory-only", solution, "--max-output-bytes", bytes] =>
        pure (true, [solution], bytes.toNat?)
      | ["--inventory-only", solution] =>
        pure (true, [solution], some 33554432)
      | ["--proof-only", solution, config, "--max-output-bytes", bytes] =>
        pure (false, [solution, config], bytes.toNat?)
      | [solution, "--max-output-bytes", bytes] =>
        pure (false, [solution], bytes.toNat?)
      | [challenge, solution, config, "--max-output-bytes", bytes] =>
        pure (false, [challenge, solution, config], bytes.toNat?)
      | _ => pure (false, args, some 33554432)
    let some outputLimit := outputLimit
      | throw <| IO.userError "Exact finite inspector output capacity required"
    if outputLimit == 0 || outputLimit > 1073741824 then
      throw <| IO.userError "Inspector output capacity outside supported range"
    let args := selectedArgs
    let solutionPath ← match args with
      | [_, solution, _] => pure solution
      | [solution, _] => pure solution
      | [solution] => pure solution
      | _ => throw <| IO.userError "One inventory export or two exports plus protected config required"
    let solution ← parseStream <| .ofHandle (← IO.FS.Handle.mk solutionPath .read)
    let mut targets : Array Name := #[]
    let mut protectedDefinitions : Array Name := #[]
    let mut axioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]
    let mut axiomFree : Array Name := #[]
    let mut certificateJoins : Option (Array (Array String)) := none
    if let [_, configPath] := args then
      let config ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile configPath)
      targets ← readNames config "theorem_names"
      axioms ← readNames config "permitted_axioms"
      axiomFree ← readNames config "axiom_free_controls"
      for name in targets do
        unless (solution.constMap[name]?).any (fun info => match info with
            | .thmInfo _ => true | _ => false) do
          return ← rejectInspection s!"Selected target is not an exported theorem: '{name}'"
      if let .error reason := checkAxioms solution targets #[] axioms then
        return ← rejectInspection reason
      if let .error reason := checkAxioms solution axiomFree #[] #[] then
        return ← rejectInspection reason
    if let [challengePath, _, configPath] := args then
      let config ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile configPath)
      targets ← readNames config "theorem_names"
      protectedDefinitions ← readNames config "protected_definition_names"
      let dependencyProtected ← readNames config "dependency_protected_definition_names"
      let allProtected := (protectedDefinitions ++ dependencyProtected).foldl
        (fun names name => if names.contains name then names else names.push name) #[]
      axioms ← readNames config "permitted_axioms"
      axiomFree ← readNames config "axiom_free_controls"
      let holes ← readNames config "definition_holes"
      if !holes.isEmpty then throw <| IO.userError "Definition holes are unsupported"
      let challenge ← parseStream <| .ofHandle (← IO.FS.Handle.mk challengePath .read)
      if let .error reason := compareAt challenge solution targets #[] (primitives ++ allProtected) then
        return ← rejectInspection reason
      -- These two observations are emitted BEFORE the ordinary exporter's
      -- binder-erasing expression interning. The supervisor binds their actual
      -- protected producer stages; this decoder grants no authority to JSON.
      let (expected, actual) ← try
          let expected ← IO.ofExcept <| Lean.Json.parse
            (← IO.FS.readFile "/inputs/reference-interfaces.json")
          let actual ← IO.ofExcept <| Lean.Json.parse
            (← IO.FS.readFile "/inputs/candidate-interfaces.json")
          let expected ← IO.ofExcept <| OdProofInterfaces.decode expected targets allProtected
          let actual ← IO.ofExcept <| OdProofInterfaces.decode actual targets allProtected
          IO.ofExcept <| OdProofInterfaces.bindsExport expected challenge.constMap
          IO.ofExcept <| OdProofInterfaces.bindsExport actual solution.constMap
          pure (expected, actual)
        catch error =>
          throw <| IO.Error.unsupportedOperation 0 s!"INTERFACE_EVIDENCE_UNAVAILABLE: {error}"
      if let .error reason := OdProofInterfaces.compare expected actual then
        return ← rejectInspection reason
      if let .error reason := checkAxioms solution targets #[] axioms then
        return ← rejectInspection reason
      if let .error reason := checkAxioms solution axiomFree #[] #[] then
        return ← rejectInspection reason
      if (config.getObjVal? "certificate_roles").isOk then
        certificateJoins := some (← readCertificateJoins config (fun name => solution.constMap[name]?))
    let mut units := #[]
    let mut unitBytes := 2
    for name in solution.constOrder do
      let some info := solution.constMap[name]?
        | throw <| IO.userError "Missing exported unit"
      -- checkAxioms accepts theorem/definition targets, not arbitrary constants.
      -- The explicitly named inventory-only mode is non-strict; BOTH proof
      -- verification modes audit every exported axiom, including unused ones.
      if !inventoryOnly then
        if let .axiomInfo _ := info then
          unless axioms.contains name do
            return ← rejectInspection s!"Illegal axiom detected: '{name}'"
      let collect : StateM (Array String) Unit :=
        runForUsedConsts info fun n => modify (fun refs => refs.push n.toString)
      let refs := (collect.run #[]).2
      let (nextUnits, nextUnitBytes) ← pushInventoryRow units unitBytes outputLimit (Json.mkObj [
        ("name", toJson name.toString), ("references", toJson refs)])
      units := nextUnits
      unitBytes := nextUnitBytes
    let mut literalDefinitions := #[]
    let mut endpointBindings := #[]
    let mut literalBytes := 2
    let mut endpointBytes := 2
    let mut literalRefusals : Array Json := #[]
    let mut endpointRefusals : Array Json := #[]
    let mut theoremTargets : Array String := #[]
    let mut falseBooleanEqualities : Array String := #[]
    for name in targets do
      if let some info@(.thmInfo theoremInfo) := solution.constMap[name]? then
        theoremTargets := theoremTargets.push name.toString
        let type := theoremInfo.type.consumeMData
        if type.isAppOfArity ``Eq 3 then
          let args := type.getAppArgs
          if args[0]!.isConstOf ``Bool &&
              (args[1]!.consumeMData.isConstOf ``Bool.false ||
                args[2]!.consumeMData.isConstOf ``Bool.false) then
            falseBooleanEqualities := falseBooleanEqualities.push name.toString
        if let some value := claimEndpoint? protectedDefinitions info then
          let row := Json.mkObj [("name", toJson name.toString), ("binding", value)]
          if let some (nextRows, nextBytes) := claimRow? endpointBindings endpointBytes row then
            endpointBindings := nextRows
            endpointBytes := nextBytes
          else
            endpointRefusals := endpointRefusals.push (readbackRefusal name "capacity")
        else
          endpointRefusals := endpointRefusals.push (readbackRefusal name "unsupported-syntax")
    for name in protectedDefinitions do
      let value := (solution.constMap[name]?).bind fun info =>
        claimLiteral? (fun n => solution.constMap[n]?) protectedDefinitions info
      if let some value := value then
        let row := Json.mkObj [("name", toJson name.toString), ("value", value)]
        if let some (nextRows, nextBytes) := claimRow? literalDefinitions literalBytes row then
          literalDefinitions := nextRows
          literalBytes := nextBytes
        else
          literalRefusals := literalRefusals.push (readbackRefusal name "capacity")
      else
        literalRefusals := literalRefusals.push (readbackRefusal name "unsupported-syntax")
    let fields : List (String × Json) := [
      ("claim_readback_version", toJson "endpoint-syntax-v2"),
      ("claim_readback_inventory_complete", toJson true),
      ("literal_refusals", toJson literalRefusals),
      ("endpoint_refusals", toJson endpointRefusals),
      ("endpoint_bindings", Json.arr endpointBindings),
      ("literal_definitions", Json.arr literalDefinitions),
      ("theorem_targets", toJson theoremTargets),
      ("false_boolean_equalities", toJson falseBooleanEqualities),
      ("targets", toJson (targets.map Name.toString)),
      ("definition_holes", toJson (#[] : Array String)),
      ("binder_annotations_checked", toJson (args.length == 3)),
      ("lossless_interface_observations_compared", toJson (args.length == 3)),
      ("all_exported_axioms_checked", toJson (!inventoryOnly)),
      ("proof_only", toJson (args.length ≤ 2 && !inventoryOnly)),
      ("inventory_only", toJson inventoryOnly),
      ("protected_definition_names", toJson (protectedDefinitions.map Name.toString)),
      ("permitted_axioms", toJson (axioms.map Name.toString)),
      ("axiom_free_controls", toJson (axiomFree.map Name.toString)),
      ("used_axioms", toJson ((usedAxioms solution).map (·.1.toString))),
      ("units", Json.arr units)]
    let fields := fields ++ (certificateJoins.toList.map fun rows => ("certificate_joins", toJson rows))
    let output := (Json.mkObj fields).compress
    if !inspectorOutputFits outputLimit output then
      throw <| IO.Error.resourceExhausted none 0 "Complete inspector wrapper exceeds selected output capacity"
    IO.println output
    return 0
  catch e =>
    IO.eprintln e.toString
    -- Parse, I/O and capacity failures cannot attest a rejected proof.
    return 2
