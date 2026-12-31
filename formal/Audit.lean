import Broadcast
import CensusTables
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#check Tiling.main_theorem
#check Tiling.centered_theorem
#check Tiling.original_theorem
#print axioms Tiling.connected
#print axioms Tiling.mem_transmitters
#print axioms Tiling.reception_eq
#print axioms Tiling.pattern_broadcast
#print axioms Tiling.pattern_density
#print axioms Tiling.verified
#print axioms Tiling.check_sound
#print axioms Tiling.local_inequality
#print axioms Tiling.expansion_checked
#print axioms Tiling.cancellation
#print axioms Tiling.boundary
#print axioms Tiling.lower_all
#print axioms Tiling.density_iff
#print axioms Tiling.lower_eq
#print axioms Tiling.minimum_four
#print axioms Tiling.main_theorem
#print axioms Tiling.centered_theorem
#print axioms Tiling.original_theorem

set_option maxHeartbeats 3000000 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut seen : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Broadcast).isPrefixOf mod || mod == `Census || mod == `CensusTables do continue
    modules := modules + 1
    let data := env.header.moduleData[i]!
    for c in data.constants do
      decls := decls + 1
      if let .thmInfo _ := c then thms := thms + 1
      if let .axiomInfo _ := c then throwError "local axiom {c.name}"
      for ax in ← collectAxioms c.name do
        unless allowed.contains ax do
          throwError "unexpected dependency {ax} in {c.name}"
        seen := seen.insert ax
    logInfo m!"checked {mod} ({data.constants.size} declarations)"
  if modules != 19 || thms == 0 then throwError "empty audit"
  logInfo m!"PASS {modules} modules, {decls} declarations, {thms} theorems. Axioms {seen.toList}"
