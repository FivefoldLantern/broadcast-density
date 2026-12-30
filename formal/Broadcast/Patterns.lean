import Broadcast.Reception
import Broadcast.Window
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Tiling
open Port Finset
inductive Plan | A | B | C deriving DecidableEq, Repr
open Plan

def demand : Plan → ℕ | A => 2 | B => 3 | C => 4
def towersPer : Plan → ℤ | A => 2 | B => 2 | C => 10

/-- A and B have sheared periods. For C, y congruent to 2 is row -1. -/
def phase : Plan → Cell → Cell
  | A, (x,y) => ((x+y)%5, 0)
  | B, (x,y) => ((x+y)%4, 0)
  | C, (x,y) => (x%6, y%3)

def letter : Plan → Cell → Option Port
  | A,(0,0) => some N
  | A,(3,0) => some S
  | B,(0,0) => some N
  | B,(2,0) => some E
  | C,(0,0) => some N
  | C,(3,0) => some S
  | C,(1,2) => some W
  | C,(2,2) => some N
  | C,(4,2) => some N
  | C,(5,2) => some E
  | C,(1,1) => some S
  | C,(2,1) => some E
  | C,(4,1) => some W
  | C,(5,1) => some S
  | _,_ => none

def pattern (p : Plan) : Towers := fun v => decide (letter p (phase p v.1) = some v.2)

def reps : Plan → List Cell
  | A => [(0,0),(1,0),(2,0),(3,0),(4,0)]
  | B => [(0,0),(1,0),(2,0),(3,0)]
  | C => [(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),
          (0,1),(1,1),(2,1),(3,1),(4,1),(5,1),
          (0,2),(1,2),(2,2),(3,2),(4,2),(5,2)]

theorem phase_mem (p : Plan) (z : Cell) : phase p z ∈ reps p := by
  rcases z with ⟨x,y⟩
  cases p with
  | A | B => simp [phase,reps]; omega
  | C =>
    rcases (show y%3 = 0 ∨ y%3 = 1 ∨ y%3 = 2 by omega) with h|h|h <;>
      simp [phase,reps,h] <;> omega

theorem phase_add (p : Plan) (z a : Cell) : phase p (phase p z + a) = phase p (z+a) := by
  rcases z with ⟨x,y⟩
  rcases a with ⟨u,v⟩
  cases p <;> simp [phase, add_left_comm, add_comm] <;> omega

theorem at_phase (p : Plan) (z a : Cell) (d : Port) :
    pattern p (phase p z+a,d) = pattern p (z+a,d) := by simp [pattern,phase_add]

theorem bits_phase (p : Plan) (z : Cell) :
    bits (pattern p) (phase p z) = bits (pattern p) z :=
  funext fun i => at_phase p z (site i).1 (site i).2

def table (p : Plan) (z : Cell) : List ℕ :=
  [N,E,S,W].map (fun d => raw (bits (pattern p) z) (row d))

def tileSum (T : Towers) (z : Cell) (l : List Cell) : ℤ :=
  (l.map fun a => occ T (z+a)).sum

def good (p : Plan) (z : Cell) : Bool :=
  (table p z).all (fun r => decide (demand p ≤ r)) &&
    decide (tileSum (pattern p) z (reps p) = towersPer p)

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem patterns_checked (p : Plan) : (reps p).all (good p) = true := by
  cases p <;> decide +kernel

theorem pattern_broadcast (p : Plan) : Broadcast (pattern p) 4 (demand p) := by
  rintro ⟨z,d⟩
  rw [reception_eq, ← bits_phase p z]
  have h := List.all_eq_true.mp (patterns_checked p) _ (phase_mem p z)
  rw [good, Bool.and_eq_true] at h
  apply of_decide_eq_true
  exact List.all_eq_true.mp h.1 _ (List.mem_map.mpr ⟨d, by cases d <;> simp, rfl⟩)

theorem uniform (p : Plan) (z : Cell) :
    tileSum (pattern p) z (reps p) = towersPer p := by
  have h := List.all_eq_true.mp (patterns_checked p) _ (phase_mem p z)
  rw [good, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa only [tileSum,occ,at_phase] using h.2

theorem tile_bound (T : Towers) (n : ℕ) (l : List Cell)
    (hl : l.all (fun a => decide (|a.1| + |a.2| ≤ 7)) = true) :
    |(∑ z ∈ Q n, tileSum T z l) - (l.length:ℤ) * count T (box n)| ≤
    (l.length:ℤ) * (56*n) := by
  induction l with
  | nil => simp [tileSum]
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hl
    have h := move n (occ T) 4 (occ_bounds T) a
    rw [← count_box] at h
    have h' := h.trans (show 2*(n:ℤ)*(|a.1|+|a.2|)*4 ≤ 56*n by nlinarith [hl.1])
    have hc (z : Cell) : tileSum T z (a::l) = occ T (z+a) + tileSum T z l := rfl
    simp only [hc,List.length_cons,Nat.cast_add,Nat.cast_one,sum_add_distrib]
    rw [add_comm (l.length:ℤ), add_mul, one_mul, add_sub_add_comm, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add h' (ih hl.2))

theorem pattern_error (p : Plan) (n : ℕ) :
    |(4*(n:ℤ)^2)*towersPer p - ((reps p).length:ℤ)*count (pattern p) (box n)| ≤
      ((reps p).length:ℤ) * (56*n) := by
  have h := tile_bound (pattern p) n (reps p) (by cases p <;> decide +kernel)
  simpa only [uniform,sum_const,nsmul_eq_mul,Q_size,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using h

end Tiling
