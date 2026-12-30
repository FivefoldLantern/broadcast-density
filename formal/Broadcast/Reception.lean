import Broadcast.Graph
import Broadcast.Sound

namespace Tiling
open Port
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

def sites : List Vertex :=
  [((0,0),N),
    ((0,0),E),
    ((0,0),S),
    ((0,0),W),
    ((-1,0),E),
    ((0,-1),N),
    ((0,1),S),
    ((1,0),W),
    ((-1,0),N),
    ((-1,0),S),
    ((0,-1),E),
    ((0,-1),W),
    ((0,1),E),
    ((0,1),W),
    ((1,0),N),
    ((1,0),S),
    ((-1,-1),N),
    ((-1,-1),E),
    ((-1,0),W),
    ((-1,1),E),
    ((-1,1),S),
    ((0,-1),S),
    ((0,1),N),
    ((1,-1),N),
    ((1,-1),W),
    ((1,0),E),
    ((1,1),S),
    ((1,1),W)]

def site (i : ℕ) : Vertex := sites[i]?.getD (0,N)
def bits (T : Towers) (z : Cell) : Bits := fun i => T (shift z (site i))

def row : Port → Formula
  | N => r0
  | E => r1
  | S => r2
  | W => r3

def powerAt (v u : Vertex) : ℕ :=
  if u ∈ reach 0 v then 4 else if u ∈ reach 1 v then 3 else
  if u ∈ reach 2 v then 2 else if u ∈ reach 3 v then 1 else 0

theorem powerAt_eq (v u : Vertex) : powerAt v u = 4 - H.dist u v := by
  rw [SimpleGraph.dist_comm]
  simp only [powerAt, mem_reach]
  split_ifs <;> omega

abbrev Term := ℕ × Bool × List ℕ
def point (a : Term) := site (a.2.2.headD 0)
def support (f : Formula) : List Vertex := f.map point
def valid (d : Port) (a : Term) : Bool :=
  !a.2.1 && decide (a.2.2.length = 1) && decide (a.2.2.headD 0 < 28) &&
  decide (powerAt (0,d) (point a) = a.1)

/-- Each row names precisely the radius-three ball, without duplicates,
    and its coefficients are derived from the edges of H. -/
theorem row_spec (d : Port) :
    (support (row d)).Nodup ∧
    (support (row d)).toFinset = ball 4 (0,d) ∧
    (row d).all (valid d) = true := by
  cases d <;> decide +kernel

theorem ball_shift (d : Port) (z : Cell) :
    ball 4 (z,d) = ((support (row d)).map (shift z)).toFinset := by
  ext u
  rw [List.mem_toFinset,List.mem_map]
  simp only [← List.mem_toFinset (l := support (row d)), (row_spec d).2.1]
  rw [show (z,d) = shift z (0,d) by simp [shift]]
  simp only [ball, reach_shift, List.mem_toFinset,List.mem_map]

theorem raw_sum (T : Towers) (z : Cell) (d : Port) (f : Formula)
    (h : f.all (valid d) = true) :
    raw (bits T z) f =
    (((support f).map (shift z)).map
       (fun u => if T u then 4 - H.dist u (z,d) else 0)).sum := by
  induction f with
  | nil => simp [raw,support]
  | cons a f ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha,hf⟩ := h
    rcases a with ⟨w,b,l⟩
    simp only [valid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ha
    rcases ha with ⟨⟨⟨rfl,hl⟩,_⟩,hw⟩
    cases l with
    | nil => simp at hl
    | cons i l =>
      have : l = [] := by simpa using hl
      subst l
      change powerAt (0,d) (site i) = w at hw
      rw [powerAt_eq] at hw
      have hd : 4 - H.dist (shift z (site i)) (z,d) = w := by
        rw [show (z,d) = shift z (0,d) by simp [shift], dist_shift]
        exact hw
      rw [raw, ih hf]
      simp only [support, List.map_cons, point, List.headD_cons, List.sum_cons, List.all_cons,
        List.all_nil, Bool.and_true, Bool.false_eq_true, if_false, bits, hd]
      cases T (shift z (site i)) <;> simp

theorem reception_eq (T : Towers) (z : Cell) (d : Port) :
    reception T 4 (z,d) = raw (bits T z) (row d) := by
  rw [reception, ball_shift, List.sum_toFinset _ ((row_spec d).1.map (shift_inj z)),
      raw_sum T z d _ (row_spec d).2.2]
end Tiling
