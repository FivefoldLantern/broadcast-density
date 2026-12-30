import Broadcast.Patch
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp

namespace Tiling
open Filter Topology
set_option maxHeartbeats 1200000

abbrev Windows := ℕ → Finset Vertex

noncomputable def ratio (W : Windows) (T : Towers) (n : ℕ) : ℝ :=
  (count T (W n) : ℝ) / ((W n).card : ℝ)

theorem ratio_card (W : Windows) (T : Towers) (n : ℕ) :
    ratio W T n = (((W n).filter (fun v => T v)).card:ℝ) / ((W n).card:ℝ) := by
  rw [ratio,count_card,Int.cast_natCast]

def HasDensity (W : Windows) (T : Towers) (x : ℝ) : Prop :=
  Tendsto (ratio W T) atTop (𝓝 x)

noncomputable def lowerDensity (W : Windows) (T : Towers) : ℝ :=
  liminf (ratio W T) atTop

def densities (W : Windows) (t r : ℕ) : Set ℝ :=
  {x | ∃ T : Towers, Broadcast T t r ∧ HasDensity W T x}

noncomputable def delta (W : Windows) (t r : ℕ) : ℝ := sInf (densities W t r)

theorem ratio_bounds (W : Windows) (T : Towers) (n : ℕ) :
    0 ≤ ratio W T n ∧ ratio W T n ≤ 1 := by
  rw [ratio_card]
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)⟩

theorem below (W : Windows) (T : Towers) :
    IsBoundedUnder (· ≥ ·) atTop (ratio W T) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (ratio_bounds W T n).1)

theorem cobelow (W : Windows) (T : Towers) :
    IsCoboundedUnder (· ≥ ·) atTop (ratio W T) :=
  (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (ratio_bounds W T n).2)).isCoboundedUnder_ge

theorem densities_bdd (W : Windows) (t r : ℕ) : BddBelow (densities W t r) := by
  refine ⟨0, ?_⟩
  rintro x ⟨T,_,h⟩
  exact ge_of_tendsto h (Eventually.of_forall fun n => (ratio_bounds W T n).1)

theorem reciprocal (c : ℝ) : Tendsto (fun n : ℕ => c / (n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem close_zero {f : ℕ → ℝ} (c : ℝ) (h : ∀ n : ℕ, 0 < n → |f n| ≤ c / (n:ℝ)) :
    Tendsto f atTop (𝓝 0) := by
  have ht := reciprocal c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (a := (0:ℝ))
      (g := fun n : ℕ => -(c / (n:ℝ))) (by simpa using ht.neg) ht
  · exact (eventually_ge_atTop 1).mono fun n hn => (abs_le.mp (h n hn)).1
  · exact (eventually_ge_atTop 1).mono fun n hn => (abs_le.mp (h n hn)).2

theorem box_ratio (T : Towers) (n : ℕ) :
    ratio box T n = (count T (box n) : ℝ) / (16*(n:ℝ)^2) := by
  simp [ratio]

theorem patch_close (T : Towers) (n : ℕ) (hn : 0 < n) :
    |ratio patch T n - ratio box T n| ≤ 3 / (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : |(count T (patch n):ℝ) - count T (box n)| ≤ 40*(n:ℝ) := by
    exact_mod_cast patch_error T n
  have hr := ratio_bounds box T n
  have eq : ratio patch T n - ratio box T n =
      (((count T (patch n):ℝ) - count T (box n)) - (8*n)*ratio box T n) /
        (16*(n:ℝ)^2+8*n) := by
    rw [box_ratio,ratio,patch_size]
    push_cast
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < 16*(n:ℝ)^2+8*n)]
  have hh : |((count T (patch n):ℝ) - count T (box n)) - (8*n)*ratio box T n| ≤ 48*n := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (by positivity : (0:ℝ) ≤ 8*n)]
    nlinarith [hr.2]
  apply (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 16*(n:ℝ)^2+8*n)).trans
  field_simp
  nlinarith

theorem patch_diff (T : Towers) :
    Tendsto (fun n => ratio patch T n - ratio box T n) atTop (𝓝 0) :=
  close_zero 3 (patch_close T)

theorem density_iff (T : Towers) (x : ℝ) :
    HasDensity patch T x ↔ HasDensity box T x := by
  unfold HasDensity
  constructor
  · intro h; simpa using h.sub (patch_diff T)
  · intro h; simpa using (patch_diff T).add h

theorem lower_transfer (W V : Windows) (T : Towers)
    (h : Tendsto (fun n => ratio V T n - ratio W T n) atTop (𝓝 0)) :
    lowerDensity W T ≤ lowerDensity V T := by
  unfold lowerDensity
  apply (le_liminf_iff (cobelow V T) (below V T)).2
  intro a ha
  obtain ⟨b,hab,hb⟩ := exists_between ha
  have hw := (le_liminf_iff (cobelow W T) (below W T)).1 le_rfl b hb
  have hv := h.eventually (lt_mem_nhds (show a-b < 0 by linarith))
  filter_upwards [hw,hv] with n hw' hv'
  change a-b < ratio V T n - ratio W T n at hv'
  linarith

theorem lower_eq (T : Towers) : lowerDensity patch T = lowerDensity box T := by
  exact le_antisymm (lower_transfer patch box T (by simpa using (patch_diff T).neg))
    (lower_transfer box patch T (patch_diff T))

theorem densities_eq (t r : ℕ) : densities patch t r = densities box t r := by
  ext x
  simp [densities,density_iff]

end Tiling
