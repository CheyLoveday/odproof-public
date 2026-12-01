-- Canonical declaration-name intake shared by protected inspector modes.
import Lean.Data.Json.FromToJson

open Lean

def readNames (config : Json) (key : String) : IO (Array Name) := do
  let strings : Array String ← IO.ofExcept <| fromJson? (← IO.ofExcept <| config.getObjVal? key)
  -- Use upstream Lake comparator's codec, including quoted/Unicode and numeric
  -- components. Canonical round trips prevent a spelling from changing scope.
  strings.mapM fun text => do
    let name := text.toName
    if name.isAnonymous || name.toString != text then
      throw <| IO.userError "Declaration name is not in canonical Lean String.toName form"
    pure name
