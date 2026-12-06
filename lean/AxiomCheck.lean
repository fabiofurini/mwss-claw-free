import MwssClawFree
/-! Axiom audit: every declaration of the `MwssClawFree` library (all modules whose name starts with
`MwssClawFree`) may depend only on `propext`, `Classical.choice` and `Quot.sound`.
Compiler-generated auxiliary declarations are skipped; the kernel does not check them. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut bad : Array (Name × Name) := #[]
  let mut used : NameSet := {}
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      let str := name.toString
      let compilerAux := ["_cstage", "._spec", "._at.", "_elambda", "_rarg", "._boxed", "._lambda",
        "._closed", "._unsafe_rec", "._override"].any (fun p => (str.splitOn p).length > 1)
      if (`MwssClawFree).isPrefixOf mod && !compilerAux then
        n := n + 1
        let axs ← liftCoreM (collectAxioms name)
        for a in axs do
          used := used.insert a
          unless ok.contains a do bad := bad.push (name, a)
  logInfo m!"AXIOMCHECK constants={n} axioms_used={used.toList} bad_count={bad.size} bad={bad.toList.take 20}"
