-- Lossless mathematical-interface observations. Never imports candidate oleans.
-- The isolated producer passes its environment; the judge reads data only.
import Lean.Environment
import Lean.Data.Json.FromToJson

open Lean

namespace OdProofInterfaces

def formatVersion : String := "odproof-exact-interfaces-v1"

partial def encodeName : Name → Json
  | .anonymous => toJson (#[] : Array Json)
  | .str parent text => toJson #[toJson "str", encodeName parent, toJson text]
  | .num parent value => toJson #[toJson "num", encodeName parent, toJson value]

partial def decodeName (value : Json) : Except String Name := do
  match ← value.getArr? with
  | #[] => pure .anonymous
  | #[tag, parent, text] =>
    match ← tag.getStr? with
    | "str" => pure <| .str (← decodeName parent) (← text.getStr?)
    | "num" => pure <| .num (← decodeName parent) (← text.getNat?)
    | _ => throw "Unknown name constructor"
  | _ => throw "Malformed structural name"

partial def encodeLevel : Level → Except String Json
  | .zero => pure <| toJson #[toJson "zero"]
  | .succ level => return toJson #[toJson "succ", ← encodeLevel level]
  | .max a b => return toJson #[toJson "max", ← encodeLevel a, ← encodeLevel b]
  | .imax a b => return toJson #[toJson "imax", ← encodeLevel a, ← encodeLevel b]
  | .param name => pure <| toJson #[toJson "param", encodeName name]
  | .mvar _ => throw "Universe metavariables are unsupported"

partial def decodeLevel (value : Json) : Except String Level := do
  match ← value.getArr? with
  | #[tag] =>
    if (← tag.getStr?) == "zero" then pure .zero else throw "Unknown universe constructor"
  | #[tag, value] =>
    match ← tag.getStr? with
    | "succ" => return .succ (← decodeLevel value)
    | "param" => return .param (← decodeName value)
    | _ => throw "Unknown universe constructor"
  | #[tag, a, b] =>
    match ← tag.getStr? with
    | "max" => return .max (← decodeLevel a) (← decodeLevel b)
    | "imax" => return .imax (← decodeLevel a) (← decodeLevel b)
    | _ => throw "Unknown universe constructor"
  | _ => throw "Malformed universe"

def encodeBinder : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

def decodeBinder (value : Json) : Except String BinderInfo := do
  match ← value.getStr? with
  | "default" => pure .default
  | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit
  | "instImplicit" => pure .instImplicit
  | _ => throw "Unknown binder annotation"

structure Encoding where
  -- Ordinary BEq Expr is alpha equivalence and erases binder annotations.
  -- ExprStructEq uses Expr.equal, including binder names and annotations.
  seen : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]

abbrev Encoder := StateT Encoding (Except String)

partial def encodeExpr (expression : Expr) : Encoder Nat := do
  let expression := expression.consumeMData
  if let some index := (← get).seen[ExprStructEq.mk expression]? then return index
  let row : Json ← (do
    match expression with
      | .bvar index => pure <| toJson #[toJson "bvar", toJson index]
      | .sort level => return toJson #[toJson "sort", ← liftM (encodeLevel level)]
      | .const name levels =>
        return toJson #[toJson "const", encodeName name, toJson (← liftM (levels.mapM encodeLevel))]
      | .app fn argument =>
        return toJson #[toJson "app", toJson (← encodeExpr fn), toJson (← encodeExpr argument)]
      | .lam name type body binder | .forallE name type body binder =>
        let tag := if expression.isLambda then "lam" else "forallE"
        return toJson #[toJson tag, encodeName name, toJson (← encodeExpr type),
          toJson (← encodeExpr body), encodeBinder binder]
      | .letE name type value body _ =>
        -- As in the checker export, nonDep is a compiler hint, not an interface.
        return toJson #[toJson "letE", encodeName name, toJson (← encodeExpr type),
          toJson (← encodeExpr value), toJson (← encodeExpr body)]
      | .lit (.natVal n) => pure <| toJson #[toJson "natVal", toJson n]
      | .lit (.strVal text) => pure <| toJson #[toJson "strVal", toJson text]
      | .proj name index value =>
        return toJson #[toJson "proj", encodeName name, toJson index, toJson (← encodeExpr value)]
      | .mdata _ value => encodeExpr value
      | .fvar _ | .mvar _ => throw "Free variables or metavariables in completed interface")
  let state ← get
  let index := state.nodes.size
  set (Encoding.mk (state.seen.insert (ExprStructEq.mk expression) index) (state.nodes.push row))
  return index

def decodeExpr (nodes : Array Expr) (row : Json) : Except String Expr := do
  let nodeAt (index : Json) : Except String Expr := do
    let index ← index.getNat?
    if index < nodes.size then pure nodes[index]! else throw "Forward or missing expression index"
  match ← row.getArr? with
  | #[tag, value] =>
    match ← tag.getStr? with
    | "bvar" => return .bvar (← value.getNat?)
    | "sort" => return .sort (← decodeLevel value)
    | "natVal" => return .lit (.natVal (← value.getNat?))
    | "strVal" => return .lit (.strVal (← value.getStr?))
    | _ => throw "Unknown expression constructor"
  | #[tag, a, b] =>
    match ← tag.getStr? with
    | "app" => return .app (← nodeAt a) (← nodeAt b)
    | "const" => return .const (← decodeName a) (← (← b.getArr?).toList.mapM decodeLevel)
    | _ => throw "Unknown expression constructor"
  | #[tag, name, index, value] =>
    if (← tag.getStr?) == "proj" then
      return .proj (← decodeName name) (← index.getNat?) (← nodeAt value)
    else throw "Unknown expression constructor"
  | #[tag, name, a, b, c] =>
    match ← tag.getStr? with
    | "lam" => return .lam (← decodeName name) (← nodeAt a) (← nodeAt b) (← decodeBinder c)
    | "forallE" => return .forallE (← decodeName name) (← nodeAt a) (← nodeAt b) (← decodeBinder c)
    | "letE" => return .letE (← decodeName name) (← nodeAt a) (← nodeAt b) (← nodeAt c) false
    | _ => throw "Unknown expression constructor"
  | _ => throw "Malformed expression row"

structure Interface where
  name : Name
  kind : String
  levels : List Name
  type : Expr
  value : Option Expr
  deriving Inhabited

def encodeDeclaration (find : Name → Option ConstantInfo) (name : Name) (body : Bool) : Encoder Json := do
  let some info := find name | throw s!"Missing selected declaration {name}"
  let kind ← match info with
    | .thmInfo _ => pure "theorem"
    | .defnInfo _ => pure "definition"
    | _ => throw s!"Unsupported selected declaration kind: {name}"
  let value ← if body then
      match info with
      | .defnInfo d => toJson <$> encodeExpr d.value
      | _ => throw s!"Protected definition is not a definition: {name}"
    else pure Json.null
  return toJson #[encodeName name, toJson kind, toJson (info.levelParams.map encodeName),
    toJson (← encodeExpr info.type), value]

def produce (find : Name → Option ConstantInfo) (targets definitions : Array Name) : Except String Json := do
  let action : Encoder (Array Json) := do
    let targets ← targets.mapM (fun name => encodeDeclaration find name false)
    let definitions ← definitions.mapM (fun name => encodeDeclaration find name true)
    pure (targets ++ definitions)
  let (declarations, state) ← action.run {}
  return Json.mkObj [
    ("format", toJson formatVersion), ("targets", toJson (targets.map encodeName)),
    ("definitions", toJson (definitions.map encodeName)), ("nodes", toJson state.nodes),
    ("declarations", toJson declarations)]

def decode (document : Json) (targets definitions : Array Name) : Except String (Array Interface) := do
  let object ← document.getObj?
  if object.size != 5 then throw "Closed interface observation required"
  if (← document.getObjValAs? String "format") != formatVersion then throw "Unknown interface format"
  for (key, expected) in [("targets", targets), ("definitions", definitions)] do
    let actual ← (← document.getObjValAs? (Array Json) key).mapM decodeName
    if actual != expected then throw "Selected declaration inventory differs"
  let mut nodes := #[]
  for row in (← document.getObjValAs? (Array Json) "nodes") do
    nodes := nodes.push (← decodeExpr nodes row)
  let nodeAt (value : Json) : Except String Expr := do
    let index ← value.getNat?
    if index < nodes.size then pure nodes[index]! else throw "Missing interface expression"
  let rows ← document.getObjValAs? (Array Json) "declarations"
  if rows.size != targets.size + definitions.size then throw "Incomplete interface inventory"
  let mut result := #[]
  for i in [:rows.size] do
    let #[name, kind, levels, type, value] ← rows[i]!.getArr?
      | throw "Malformed declaration interface"
    let name ← decodeName name
    let expected := (targets ++ definitions)[i]!
    if name != expected then throw "Reordered or substituted declaration interface"
    let kind ← kind.getStr?
    if kind != "theorem" && kind != "definition" then throw "Unknown declaration kind"
    let value ← if i < targets.size then
        if value == Json.null then pure none else throw "Unexpected target proof body"
      else if kind == "definition" then some <$> nodeAt value
      else throw "Protected definition kind differs"
    let levels ← (← levels.getArr?).toList.mapM decodeName
    let type ← nodeAt type
    result := result.push { name, kind, levels, type, value }
  return result

def bindsExport (interfaces : Array Interface) (constants : Std.HashMap Name ConstantInfo) : Except String Unit := do
  for row in interfaces do
    let some info := constants[row.name]? | throw s!"Interface absent from checked export: {row.name}"
    let kind := match info with
      | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | _ => "unsupported"
    if row.kind != kind || row.levels != info.levelParams || !row.type.eqv info.type then
      throw s!"Interface does not bind checked export: {row.name}"
    if let some value := row.value then
      let .defnInfo definition := info | throw "Protected body missing from export"
      if !value.eqv definition.value then throw s!"Body does not bind checked export: {row.name}"

def compare (expected actual : Array Interface) : Except String Unit := do
  if expected.size != actual.size then throw "Interface inventories differ"
  for i in [:expected.size] do
    let a := expected[i]!
    let b := actual[i]!
    if a.name != b.name || a.kind != b.kind || a.levels != b.levels || !a.type.equal b.type then
      throw s!"Exact target type/binder mismatch: {a.name}"
    match a.value, b.value with
    | none, none => pure ()
    | some aValue, some bValue =>
      if !aValue.equal bValue then throw s!"Exact protected definition mismatch: {a.name}"
    | _, _ => throw s!"Protected body presence differs: {a.name}"

end OdProofInterfaces
