module

import EMC
import Lean.Util.CollectAxioms

/-! Check transitive axiom dependencies by source module, including vendored modules. -/

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[`Common, `FixK, `LargeKT, `SharpTailMatching, `FixT, `EMC]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : NameSet := {}
  let mut used : NameSet := {}
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless roots.any (fun root => root.isPrefixOf mod) do continue
    modules := modules.insert mod
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "{mod} declaration {name} depends on unexpected axiom {ax}"
      used := used.insert ax
    checked := checked + 1
  for root in roots do
    unless modules.toList.any (fun mod => root.isPrefixOf mod) do
      throwError "No declarations found under module {root}"
  logInfo m!"Checked {checked} declarations in {modules.toList.length} project modules."
  logInfo m!"Axioms used: {used.toList}"

#print axioms FixK.fixed_rank
#print axioms LargeKT.existence
#print axioms FixT.fixed_strip
#print axioms EMC.erdos_matching
#check EMC.erdos_matching
