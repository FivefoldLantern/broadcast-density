import Broadcast.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Each possible assignment to the low k variables is one radix-2048 digit.
   We prove the input at every digit and exclude carries even in partial sums. -/
namespace Tiling
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

theorem ones_bit (k u : ℕ) :
    (ones k).testBit u = decide (u % 11 = 0 ∧ u < 11 * 2^k) := by
  induction k generalizing u with
  | zero =>
    rw [ones]
    change (2^0 : ℕ).testBit _ = _
    rw [Nat.testBit_two_pow]
    simp only [pow_zero]
    exact decide_eq_decide.mpr (by omega)
  | succ k ih =>
    rw [ones, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, pow_succ]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem col_bit (k t i j : ℕ) :
    (col t i k).testBit (11*j) =
      (decide (j < 2^k) && if i < k then j.testBit i else t.testBit i) := by
  induction k generalizing j with
  | zero =>
    rw [col]
    by_cases h : j = 0
    · subst j; cases ht : t.testBit i <;> simp
    · rw [Nat.testBit_lt_two_pow (by
          have := Nat.one_lt_two_pow (n := 11*j) (by omega)
          split <;> omega)]
      simp [h]
  | succ k ih =>
    rw [col, pow_succ]
    by_cases he : i = k
    · subst i
      rw [if_pos rfl, Nat.testBit_shiftLeft, ones_bit, if_pos (by omega)]
      by_cases hl : j < 2^k
      · simp [show ¬11*j ≥ 11*2^k by omega, Nat.testBit_lt_two_pow hl]
      by_cases hu : j < 2^k*2
      · have hd : j / 2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [Nat.testBit_eq_decide_div_mod_eq, hd, hu, show 11*j ≥ 11*2^k by omega,
              show (11*j-11*2^k)%11 = 0 by omega, show 11*j-11*2^k < 11*2^k by omega]
      · simp [hu, show ¬11*j-11*2^k < 11*2^k by omega]
    · rw [if_neg he, Nat.testBit_or, Nat.testBit_shiftLeft, ← Nat.mul_sub, ih, ih]
      by_cases hl : j < 2^k
      · simp [hl, show ¬11*j ≥ 11*2^k by omega, show j < 2^k*2 by omega,
              show (i < k+1) = (i < k) by apply propext; omega]
      by_cases hu : j < 2^k*2
      · have heq : j % 2^k = j - 2^k := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        simp only [hl, decide_false, Bool.false_and, Bool.false_or, hu, decide_true, Bool.true_and,
          show 11*j ≥ 11*2^k by omega, ← heq, Nat.mod_lt j (Nat.two_pow_pos k),
          show (i < k+1) = (i < k) by apply propext; omega]
        split
        · rename_i hi; simp [Nat.testBit_mod_two_pow, hi]
        · rfl
      · simp [hl, hu, show ¬j-2^k < 2^k by omega]

def Sparse (a : ℕ) : Prop := ∀ u, a.testBit u = true → u % 11 = 0

theorem sparse_one (k : ℕ) : Sparse (ones k) := by
  intro u hu
  rw [ones_bit, decide_eq_true_eq] at hu
  exact hu.1

theorem sparse_gate {o : ℕ} (ho : Sparse o) (v : ℕ → ℕ) (l : List ℕ) :
    Sparse (gate o v l) := by
  induction l with
  | nil => exact ho
  | cons i l ih =>
    intro u h
    rw [gate, Nat.testBit_and, Bool.and_eq_true] at h
    exact ih u h.2

theorem sparse_xor {o a : ℕ} (ho : Sparse o) (ha : Sparse a) : Sparse (o ^^^ a) := by
  intro u h
  rw [Nat.testBit_xor] at h
  cases e : o.testBit u
  · exact ha u (by simpa [e] using h)
  · exact ho u e

theorem digit_bit {a : ℕ} (ha : Sparse a) (j : ℕ) :
    (a / 2^(11*j)) % 2048 = (a.testBit (11*j)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((a / 2^(11*j)) % 2^11).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_bool_toNat]
  by_cases h : i = 0
  · simp [h]
  by_cases hi : i < 11
  · have hf : a.testBit (i + 11*j) = false := by
      by_contra! h'
      have := ha _ (by simpa using h')
      omega
    simp [hf, h]
  simp [hi,h]

theorem sparse_low {a : ℕ} (ha : Sparse a) (j : ℕ) :
    (a % 2^(11*j))*2047 ≤ 2^(11*j)-1 := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [Nat.mul_succ 11 j, pow_add, Nat.mod_mul, show 2^11 = (2048:ℕ) by rfl, digit_bit ha]
    have := Nat.two_pow_pos (11*j)
    cases a.testBit (11*j) <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one] <;> omega

structure Lane (j a v w : ℕ) : Prop where
  low : a % 2^(11*j)*2047 ≤ w * (2^(11*j)-1)
  digit : (a / 2^(11*j)) % 2048 = v
  bound : v ≤ w

theorem Lane.atom {a : ℕ} (ha : Sparse a) (j : ℕ) :
    Lane j a (a.testBit (11*j)).toNat 1 :=
  ⟨by simpa using sparse_low ha j, digit_bit ha j, by cases a.testBit (11*j) <;> decide⟩

theorem Lane.add {j a b x y u v : ℕ} (ha : Lane j a x u) (hb : Lane j b y v)
    (hs : u+v < 2048) : Lane j (a+b) (x+y) (u+v) := by
  have hp := Nat.two_pow_pos (11*j)
  have hl : (a % 2^(11*j) + b % 2^(11*j))*2047 ≤ (u+v)*(2^(11*j)-1) := by
    rw [add_mul, add_mul]
    exact Nat.add_le_add ha.low hb.low
  have hl' := hl.trans (Nat.mul_le_mul_right _ (show u+v ≤ 2047 by omega))
  have hn : a % 2^(11*j) + b % 2^(11*j) < 2^(11*j) := by omega
  have hxy := Nat.add_le_add ha.bound hb.bound
  refine ⟨?_, ?_, hxy⟩
  · rw [Nat.add_mod, Nat.mod_eq_of_lt hn]
    exact hl
  · rw [Nat.add_div hp, if_neg (by omega), add_zero, Nat.add_mod, ha.digit, hb.digit, Nat.mod_eq_of_lt (by omega)]

theorem Lane.scale {j a x : ℕ} (ha : Lane j a x 1) (m : ℕ) (hm : m < 2048) :
    Lane j (a*m) (x*m) m := by
  induction m with
  | zero => simp; exact ⟨by simp, by simp, le_rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact (ih (by omega)).add ha hm

end Tiling
