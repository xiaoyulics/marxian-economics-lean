import Grundrisse

/-! Axiom audit: run `lake env lean scripts/AxiomAudit.lean` from the project root. It lists, for
every declaration of `Grundrisse`, any axiom other than `propext`,
`Classical.choice` and `Quot.sound`. Expected output: an empty list. -/
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut bad : Array (Name × Name) := #[]
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let mut perLib : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.map₁.toList do
    let some modIdx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[modIdx.toNat]!
    let root := modName.getRoot
    if root != `Grundrisse then continue
    if n.isInternal then continue
    match ci with
    | .thmInfo _ => nThm := nThm + 1
    | _ => nDef := nDef + 1
    perLib := perLib.insert modName ((perLib.getD modName 0 : Nat) + 1)
    let axs ← liftCoreM <| Lean.collectAxioms n
    for a in axs do
      if !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound) then
        bad := bad.push (n, a)
  logInfo (toString nThm ++ " theorems, " ++ toString nDef ++ " other declarations")
  logInfo (toString (perLib.toList.map fun (a, b) => (toString a, b)))
  logInfo ("non-standard axioms: " ++ toString (bad.toList.map fun (a, b) => (toString a, toString b)))
