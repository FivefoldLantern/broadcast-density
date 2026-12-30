import Broadcast.Data
import Lean.Elab.Command

/- A leaf evaluates all 2^16 assignments to the core for one fixed exterior.
   The generated declarations split the kernel workload into small closed
   equations. Only these equations and 'combine' are used by 'verified'. -/
namespace Tiling
set_option maxRecDepth 6000
set_option maxHeartbeats 0
set_option Elab.async false
def block : Nat → Nat → Bool
  | 0, i => verify 16 (i * 65536)
  | n+1, i => block n (2*i) && block n (2*i+1)
theorem combine {n i : Nat} (l : block n (2*i) = true) (r : block n (2*i+1) = true) :
    block (n+1) i = true := Bool.and_eq_true_iff.mpr ⟨l,r⟩

open Lean Elab Command in
run_cmd do
  let name := fun (n i : Nat) => mkIdent (Name.mkSimple s!"node_{n}_{i}")
  for n in [1:13] do
    for i in [:2^(12-n)] do
      let id := name n i
      let level := Syntax.mkNumLit (toString n)
      let start := Syntax.mkNumLit (toString i)
      if n == 1 then
        elabCommand (← `(theorem $id : block $level $start = true := by decide +kernel))
      else
        let l := name (n-1) (2*i)
        let r := name (n-1) (2*i+1)
        elabCommand (← `(theorem $id : block $level $start = true :=
          combine (i := $start) $l $r))

theorem verified : block 12 0 = true := node_12_0
end Tiling
