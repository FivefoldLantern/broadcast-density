import Broadcast.Main
import Broadcast.Certificate

/-! A set-theoretic interface matching the definitions in the two papers.
    The Boolean indicator used for finite computation loses no subsets. -/
namespace Tiling
open Filter Topology
open scoped Classical

noncomputable def indicator (S : Set Vertex) : Towers := fun u => decide (u ∈ S)

noncomputable def transmitters (S : Set Vertex) (t : ℕ) (v : Vertex) : Finset Vertex :=
  (ball t v).filter (· ∈ S)

theorem mem_transmitters (S : Set Vertex) {t : ℕ} (ht : 0 < t) (u v : Vertex) :
    u ∈ transmitters S t v ↔ u ∈ S ∧ H.dist u v < t := by
  rw [transmitters, Finset.mem_filter, mem_ball ht, and_comm]

def Dominates (S : Set Vertex) (t r : ℕ) : Prop :=
  ∀ v, r ≤ ∑ u ∈ transmitters S t v, (t - H.dist u v)

noncomputable def fraction (S : Set Vertex) (n : ℕ) : ℝ :=
  (((patch n).filter (· ∈ S)).card:ℝ) / ((patch n).card:ℝ)

def attainable (t r : ℕ) : Set ℝ :=
  {x | ∃ S : Set Vertex, Dominates S t r ∧ Tendsto (fraction S) atTop (𝓝 x)}

theorem dominates_iff (S : Set Vertex) (t r : ℕ) :
    Dominates S t r ↔ Broadcast (indicator S) t r := by
  simp only [Dominates,transmitters,Finset.sum_filter,Broadcast,reception,indicator,decide_eq_true_eq]

theorem fraction_eq (S : Set Vertex) : fraction S = ratio patch (indicator S) := by
  funext n
  rw [ratio_card]
  simp [fraction,indicator]

theorem attainable_eq (t r : ℕ) : attainable t r = densities patch t r := by
  ext x
  constructor
  · rintro ⟨S,h,hx⟩
    rw [fraction_eq] at hx
    exact ⟨indicator S,(dominates_iff _ _ _).mp h,hx⟩
  · rintro ⟨T,h,hx⟩
    let S : Set Vertex := {v | T v}
    have he : indicator S = T := by funext v; simp [indicator,S]
    refine ⟨S, ?_, ?_⟩
    · rw [dominates_iff,he]; exact h
    · rw [fraction_eq,he]; exact hx

theorem achieved (p : Plan) :
    value p ∈ attainable 4 (demand p) := by
  rw [attainable_eq,densities_eq]
  exact attain p

/-- If the optimum is expressed as a minimum, any such minimum is bounded
    by the displayed witness. Only the third optimum is claimed exact. -/
theorem least_le_witness (p : Plan) {x : ℝ} (hx : IsLeast (attainable 4 (demand p)) x) :
    x ≤ value p := hx.2 (achieved p)

/-- Full result with arbitrary tower subsets, the original graph-distance
    rule, and the actual union of the centered octagons. -/
theorem original_theorem :
    sInf (attainable 4 2) ≤ 1/10 ∧
    sInf (attainable 4 3) ≤ 1/8 ∧
    sInf (attainable 4 4) = 5/36 ∧
    IsLeast (attainable 4 4) (5/36) ∧
    ∀ S : Set Vertex, Dominates S 4 4 → 5/36 ≤ liminf (fraction S) atTop := by
  simp only [attainable_eq,dominates_iff,fraction_eq]
  obtain ⟨a,b,c,d,e⟩ := centered_theorem
  exact ⟨a,b,c,d,fun S => e (indicator S)⟩
end Tiling
