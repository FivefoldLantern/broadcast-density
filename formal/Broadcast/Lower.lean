import Mathlib.Algebra.BigOperators.Ring.Finset
import Broadcast.Normalize
import Broadcast.Local

namespace Tiling
open Finset Port
set_option maxHeartbeats 1400000

theorem local_inequality (T : Towers) (z : Cell) (h : ∀ d, 4 ≤ reception T 4 (z,d)) :
    40 ≤ poly T z score := by
  simp only [reception_eq] at h
  have hl := local_raw (bits T z) (h N) (h E) (h S) (h W)
  rw [poly_raw,debit_score]
  omega

theorem mon_bounds (T : Towers) (s : List Vertex) (z : Cell) :
    0 ≤ mon T s z ∧ mon T s z ≤ 1 := by
  unfold mon
  cases s.all (fun p => T (shift z p)) <;> decide

theorem term_bound (T : Towers) (a : Term) (n : ℕ)
    (ha : |(base a).1| + |(base a).2| ≤ 2) :
    |(∑ z ∈ Q n, termAt T z a) - ∑ z ∈ Q n, coeff a * mon T (shape a) z| ≤
    (a.1:ℤ) * (8*n) := by
  have h := move n (mon T (shape a)) 1 (mon_bounds T _) (base a)
  have hb : |coeff a| = (a.1:ℤ) := by unfold coeff; split <;> simp
  simp only [termAt, ← mul_sum, ← mul_sub, abs_mul, hb]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply h.trans
  nlinarith

theorem poly_bound (T : Towers) (n : ℕ) (f : Formula)
    (h : f.all (fun a => decide (|(base a).1| + |(base a).2| ≤ 2)) = true) :
    |(∑ z ∈ Q n, poly T z f) - ∑ z ∈ Q n, total T z (collect f)| ≤
    (mass f:ℤ) * (8*n) := by
  induction f with
  | nil => simp [poly,total,collect,mass]
  | cons a f ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp (z : Cell) : poly T z (a::f) = termAt T z a + poly T z f := rfl
    have hm : mass (a::f) = a.1 + mass f := rfl
    simp only [hp,collect_step,sum_add_distrib,hm,Nat.cast_add,add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (term_bound T a n h.1) (ih h.2))

theorem boundary (T : Towers) (n : ℕ) :
    |(∑ z ∈ Q n, poly T z score) - 72 * count T (box n)| ≤ 6592 * (n:ℤ) := by
  have h := poly_bound T n score small_moves
  simp only [cancellation,← mul_sum,mass_score,← count_box] at h
  exact h.trans (le_of_eq (by push_cast; ring))

theorem finite_lower {T : Towers} (h : Broadcast T 4 4) (n : ℕ) :
    40 * ((Q n).card:ℤ) ≤ 72 * count T (box n) + 6592 * (n:ℤ) := by
  have hu := (abs_le.mp (boundary T n)).2
  have hl : ∑ _z ∈ Q n, (40:ℤ) ≤ ∑ z ∈ Q n, poly T z score :=
    sum_le_sum fun z _ => local_inequality T z (fun d => h (z,d))
  rw [sum_const,nsmul_eq_mul] at hl
  linarith
end Tiling
