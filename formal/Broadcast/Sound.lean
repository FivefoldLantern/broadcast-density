import Broadcast.Lanes

namespace Tiling
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
abbrev Bits := ℕ → Bool

def mass : Formula → ℕ
  | [] => 0
  | (w,_,_) :: fs => w + mass fs

/-- Negative terms are complemented. This adds the sum of their magnitudes. -/
def raw (x : Bits) : Formula → ℕ
  | [] => 0
  | (w,b,l) :: fs => (if b then !(l.all x) else l.all x).toNat * w + raw x fs

def bounded (fs : Formula) : Bool := fs.all fun a => a.2.2.all (· < 28)

theorem gate_bit {v : ℕ → ℕ} {o j : ℕ} {x : Bits}
    (ho : o.testBit (11*j) = true) (hv : ∀ i < 28, (v i).testBit (11*j) = x i)
    (l : List ℕ) (hl : l.all (· < 28) = true) :
    (gate o v l).testBit (11*j) = l.all x := by
  induction l with
  | nil => exact ho
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [gate, Nat.testBit_and, hv _ hl.1, ih hl.2, List.all_cons]

theorem calc_lane {v : ℕ → ℕ} {o j : ℕ} {x : Bits}
    (hs : Sparse o) (ho : o.testBit (11*j) = true)
    (hv : ∀ i < 28, (v i).testBit (11*j) = x i)
    (fs : Formula) (h : bounded fs = true) (hm : mass fs < 2048) :
    Lane j (calcF o v fs) (raw x fs) (mass fs) := by
  induction fs with
  | nil => exact ⟨by simp [calcF,mass], by simp [calcF,raw], le_rfl⟩
  | cons a fs ih =>
    rcases a with ⟨w,b,l⟩
    rw [bounded, List.all_cons, Bool.and_eq_true] at h
    rw [mass] at hm
    have h1 := gate_bit ho hv l h.1
    have h2 := sparse_gate hs v l
    have hl : Lane j (if b then o ^^^ gate o v l else gate o v l)
        (if b then !(l.all x) else l.all x).toNat 1 := by
      cases b
      · simpa [h1] using Lane.atom h2 j
      · simpa [Nat.testBit_xor,ho,h1] using Lane.atom (sparse_xor hs h2) j
    exact (hl.scale w (by omega)).add (ih h.2 (by omega)) hm

theorem Lane.high {j a x w : ℕ} (ha : Lane j a x w) :
    a.testBit (11*j + 10) = decide (1024 ≤ x) := by
  rw [Nat.add_comm, Nat.testBit_add]
  have e := congrArg (fun y : ℕ => y.testBit 10) ha.digit
  change ((a / 2^(11*j)) % 2^11).testBit 10 = x.testBit 10 at e
  rw [Nat.testBit_mod_two_pow, show decide (10 < 11) = true by rfl, Bool.true_and] at e
  rw [e, Nat.testBit_eq_decide_div_mod_eq, show 2^10 = (1024:ℕ) by rfl]
  have : x < 2048 := ha.digit ▸ Nat.mod_lt _ (by decide : 0 < 2048)
  exact decide_eq_decide.mpr (by omega)

theorem threshold {v : ℕ → ℕ} {o j : ℕ} {x : Bits}
    (hs : Sparse o) (ho : o.testBit (11*j) = true)
    (hv : ∀ i < 28, (v i).testBit (11*j) = x i)
    (fs : Formula) (h : bounded fs = true) (m : ℕ) (hm : mass fs + m < 2048) :
    (calcF o v fs + o*m).testBit (11*j+10) = decide (1024 ≤ raw x fs + m) := by
  have hat : Lane j o 1 1 := by simpa [ho] using Lane.atom hs j
  simpa using ((calc_lane hs ho hv fs h (by omega)).add (hat.scale m (by omega)) hm).high

theorem check_sound {k t j : ℕ} {x : Bits} (hj : j < 2^k)
    (hv : ∀ i < 28, (col t i k).testBit (11*j) = x i)
    (hk : verify k t = true)
    (hn : 4 ≤ raw x r0) (he : 4 ≤ raw x r1) (hs : 4 ≤ raw x r2) (hw : 4 ≤ raw x r3) :
    308 ≤ raw x score := by
  have ho : (ones k).testBit (11*j) = true := by rw [ones_bit, decide_eq_true_eq]; omega
  have ht : (ones k <<< 10).testBit (11*j+10) = true := by simp [Nat.testBit_shiftLeft, ho]
  have h := threshold (sparse_one k) ho hv
  unfold verify check at hk
  have z := congrArg (fun y : ℕ => y.testBit (11*j+10)) (eq_of_beq hk)
  simp only [Nat.testBit_and, Nat.testBit_xor, ht, Nat.zero_testBit,
    h r0 (by decide +kernel) 1020 (by decide +kernel),
    h r1 (by decide +kernel) 1020 (by decide +kernel),
    h r2 (by decide +kernel) 1020 (by decide +kernel),
    h r3 (by decide +kernel) 1020 (by decide +kernel),
    h score (by decide +kernel) 716 (by decide +kernel)] at z
  by_contra! hnot
  simp [show 1024 ≤ raw x r0 + 1020 by omega, show 1024 ≤ raw x r1 + 1020 by omega,
        show 1024 ≤ raw x r2 + 1020 by omega, show 1024 ≤ raw x r3 + 1020 by omega,
        show ¬1024 ≤ raw x score + 716 by omega] at z

theorem encode_bits (x : Bits) (n : ℕ) :
    ∃ j < 2^n, ∀ i < n, j.testBit i = x i := by
  induction n with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨j,hj,h⟩ := ih
    rw [pow_succ]
    cases he : x n with
    | false =>
      refine ⟨j, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact h i hi
      · rw [Nat.testBit_lt_two_pow hj, he]
    | true =>
      refine ⟨2^n+j, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · rw [Nat.testBit_two_pow_add_gt hi, h i hi]
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj, he]; rfl

end Tiling
