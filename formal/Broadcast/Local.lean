import Broadcast.Enumeration
import Broadcast.Sound

namespace Tiling

theorem block_spec (m n : ℕ) (h : block n (m / 2^n) = true) :
    verify 16 (m * 65536) = true := by
  induction n with
  | zero => simpa [block] using h
  | succ n ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, block, Bool.and_eq_true] at h
    apply ih
    rcases show m / 2^n = 2 * (m / 2^n / 2) ∨ m / 2^n = 2 * (m / 2^n / 2) + 1 by omega with he | he
    · rw [he]; exact h.1
    · rw [he]; exact h.2

/-- No constraints on the 28 bits beyond the four receptions. -/
theorem local_raw (x : Bits)
    (hn : 4 ≤ raw x r0) (he : 4 ≤ raw x r1) (hs : 4 ≤ raw x r2) (hw : 4 ≤ raw x r3) :
    308 ≤ raw x score := by
  obtain ⟨j,hj,hj'⟩ := encode_bits x 16
  obtain ⟨m,hm,hm'⟩ := encode_bits (fun i => x (i+16)) 12
  have hv : verify 16 (m * 65536) = true :=
    block_spec m 12 (by rw [Nat.div_eq_of_lt hm]; exact verified)
  refine check_sound hj ?_ hv hn he hs hw
  intro i hi
  rw [col_bit, decide_eq_true hj, Bool.true_and]
  by_cases h : i < 16
  · rw [if_pos h, hj' i h]
  · rw [if_neg h, show (65536:ℕ) = 2^16 by rfl, Nat.testBit_mul_two_pow,
        decide_eq_true (by omega : 16 ≤ i), Bool.true_and, hm' (i-16) (by omega),
        Nat.sub_add_cancel (by omega)]

end Tiling
