import Broadcast.Density
import Broadcast.Lower
import Broadcast.Patterns

namespace Tiling
open Plan Filter Topology
set_option maxHeartbeats 1600000

noncomputable def value (p : Plan) : ℝ :=
  (towersPer p:ℝ) / (4*((reps p).length:ℝ))

theorem value_A : value A = 1/10 := by norm_num [value,reps,towersPer]
theorem value_B : value B = 1/8 := by norm_num [value,reps,towersPer]
theorem value_C : value C = 5/36 := by norm_num [value,reps,towersPer]

theorem pattern_close (p : Plan) (n : ℕ) (hn : 0 < n) :
    |ratio box (pattern p) n - value p| ≤ 4 / (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let m : ℝ := (reps p).length
  have hm : 0 < m := by cases p <;> norm_num [m,reps]
  let a : ℝ := count (pattern p) (box n)
  let k : ℝ := towersPer p
  have h : |4*(n:ℝ)^2*k - m*a| ≤ m*(56*n) := by
    unfold m a k
    exact_mod_cast pattern_error p n
  rw [abs_sub_comm,box_ratio,value]
  change |k/(4*m) - a/(16*(n:ℝ)^2)| ≤ _
  rw [show k/(4*m) - a/(16*(n:ℝ)^2) = (4*n^2*k - m*a)/(16*m*n^2) by
        field_simp; ring, abs_div, abs_of_pos (by positivity : 0 < 16*m*n^2)]
  apply (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 16*m*n^2)).trans
  field_simp
  nlinarith

theorem pattern_density (p : Plan) : HasDensity box (pattern p) (value p) := by
  have h : Tendsto (fun n => ratio box (pattern p) n - value p) atTop (𝓝 0) :=
    close_zero 4 (pattern_close p)
  simpa [HasDensity] using h.add (tendsto_const_nhds (x := value p))

theorem attain (p : Plan) : value p ∈ densities box 4 (demand p) :=
  ⟨pattern p, pattern_broadcast p, pattern_density p⟩

theorem finite_ratio {T : Towers} (h : Broadcast T 4 4) (n : ℕ) (hn : 0 < n) :
    (5:ℝ)/36 - 6/(n:ℝ) ≤ ratio box T n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h' := finite_lower h n
  rw [Q_size] at h'
  have hi : 40*(4*(n:ℝ)^2) ≤ 72*(count T (box n):ℝ) + 6592*n := by exact_mod_cast h'
  rw [box_ratio]
  field_simp
  linarith

/-- No period, density limit, or extra feasibility hypothesis is assumed. -/
theorem lower_all {T : Towers} (h : Broadcast T 4 4) :
    (5:ℝ)/36 ≤ lowerDensity box T := by
  have ht : Tendsto (fun n : ℕ => (5:ℝ)/36 - 6/(n:ℝ)) atTop (𝓝 (5/36)) := by
    simpa using (tendsto_const_nhds (x := (5:ℝ)/36)).sub (reciprocal 6)
  rw [lowerDensity, ← ht.liminf_eq]
  exact liminf_le_liminf ((eventually_ge_atTop 1).mono fun n hn => finite_ratio h n hn)
    ht.isBoundedUnder_ge (cobelow box T)

theorem minimum_four : IsLeast (densities box 4 4) ((5:ℝ)/36) := by
  constructor
  · rw [← value_C]; exact attain C
  · rintro x ⟨T,h,hx⟩
    have he : lowerDensity box T = x := Tendsto.liminf_eq hx
    exact (lower_all h).trans he.le

theorem upper (p : Plan) : delta box 4 (demand p) ≤ value p :=
  csInf_le (densities_bdd _ _ _) (attain p)

/-- Theorem 1.1, with the cell windows of the manuscript. -/
theorem main_theorem :
    delta box 4 2 ≤ 1/10 ∧
    delta box 4 3 ≤ 1/8 ∧
    delta box 4 4 = 5/36 ∧
    ∀ T : Towers, Broadcast T 4 4 → 5/36 ≤ lowerDensity box T := by
  refine ⟨(upper A).trans value_A.le, (upper B).trans value_B.le, ?_, fun _ h => lower_all h⟩
  exact le_antisymm ((upper C).trans value_C.le)
    (le_csInf ⟨_,minimum_four.1⟩ minimum_four.2)

/-- The same assertions for the centered octagon patches in Definition 4.2.
    Demand four also has an attained minimum in that convention. -/
theorem centered_theorem :
    delta patch 4 2 ≤ 1/10 ∧
    delta patch 4 3 ≤ 1/8 ∧
    delta patch 4 4 = 5/36 ∧
    IsLeast (densities patch 4 4) (5/36) ∧
    ∀ T : Towers, Broadcast T 4 4 → 5/36 ≤ lowerDensity patch T := by
  simp only [delta, densities_eq, lower_eq]
  exact ⟨main_theorem.1, main_theorem.2.1, main_theorem.2.2.1, minimum_four, main_theorem.2.2.2⟩

end Tiling
