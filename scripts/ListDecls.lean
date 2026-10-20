import WeaklyModularCurvature

/-! Prints every non-internal declaration of the namespace `WeaklyModularCurvature`, one per
line after `DECL `, for `lean4export ... -- <declarations>` in `scripts/nanoda_check.sh`. -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (`WeaklyModularCurvature).isPrefixOf n && !n.isInternal then
      names := names.push n
  for n in names.qsort (fun a b => a.toString < b.toString) do
    IO.println s!"DECL {n}"
