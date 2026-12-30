import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Tiling
open SimpleGraph

inductive Port | N | E | S | W deriving DecidableEq, Repr, Inhabited
open Port
abbrev Cell := ℤ × ℤ
abbrev Vertex := Cell × Port
abbrev Towers := Vertex → Bool

def shift (z : Cell) (p : Vertex) : Vertex := (z+p.1, p.2)
@[simp] theorem shift_zero (p : Vertex) : shift 0 p = p := by simp [shift]
@[simp] theorem shift_add (a b : Cell) (p : Vertex) :
    shift a (shift b p) = shift (a+b) p := by simp [shift, add_assoc]

theorem shift_inj (a : Cell) : Function.Injective (shift a) := by
  rintro ⟨u,d⟩ ⟨v,e⟩ h
  simpa [shift] using h

/-- The two edges along the square and the edge to the opposite port. -/
def nbr : Vertex → List Vertex
  | ((x,y),N) => [((x,y),E), ((x,y),W), ((x,y+1),S)]
  | ((x,y),E) => [((x,y),N), ((x,y),S), ((x+1,y),W)]
  | ((x,y),S) => [((x,y),E), ((x,y),W), ((x,y-1),N)]
  | ((x,y),W) => [((x,y),N), ((x,y),S), ((x-1,y),E)]

theorem nbr_symm {u v : Vertex} (h : v ∈ nbr u) : u ∈ nbr v := by
  rcases u with ⟨⟨x,y⟩,d⟩
  cases d <;> simp only [nbr,List.mem_cons,List.not_mem_nil,or_false] at h <;>
    rcases h with rfl|rfl|rfl <;> simp [nbr]

def H : SimpleGraph Vertex where
  Adj u v := v ∈ nbr u
  symm := ⟨fun _ _ => nbr_symm⟩
  loopless := ⟨by rintro ⟨⟨x,y⟩,d⟩; cases d <;> simp [nbr]⟩

theorem same (c : Cell) (d : Port) : H.Reachable (c,N) (c,d) := by
  rcases c with ⟨x,y⟩
  cases d with
  | N => exact Reachable.refl _
  | S =>
    have h : H.Adj ((x,y),N) ((x,y),E) := by simp [H,nbr]
    exact h.reachable.trans (Adj.reachable (by simp [H,nbr]))
  | _ => exact Adj.reachable (by simp [H,nbr])

theorem via {a b : Cell} (d e : Port) (h : H.Adj (a,d) (b,e)) :
    H.Reachable (a,N) (b,N) := ((same a d).trans h.reachable).trans (same b e).symm

theorem from_origin (p : Vertex) : H.Reachable (0,N) p := by
  rcases p with ⟨⟨x,y⟩,d⟩
  refine Reachable.trans ?_ (same _ d)
  have horiz : H.Reachable (0,N) ((x,0),N) := by
    induction x using Int.induction_on with
    | zero => exact Reachable.refl _
    | succ i h => exact h.trans (via E W (by simp [H,nbr]))
    | pred i h => exact h.trans (via W E (by simp [H,nbr]))
  induction y using Int.induction_on with
  | zero => exact horiz
  | succ i h => exact h.trans (via N S (by simp [H,nbr]))
  | pred i h => exact h.trans (via S N (by simp [H,nbr]))

theorem connected : H.Connected :=
  ⟨fun u v => (from_origin u).symm.trans (from_origin v)⟩

/-- All endpoints of walks of length at most n. Repetitions are removed
    when forming the finite set, before summing signal. -/
def reach : ℕ → Vertex → List Vertex
  | 0, u => [u]
  | n+1, u => u :: (nbr u).flatMap (reach n)

theorem reach_walk (n : ℕ) (u v : Vertex) :
    v ∈ reach n u ↔ ∃ p : H.Walk u v, p.length ≤ n := by
  induction n generalizing u with
  | zero =>
    constructor
    · simp only [reach, List.mem_singleton]; rintro rfl; exact ⟨.nil, le_rfl⟩
    · rintro ⟨p,h⟩
      cases p with
      | nil => simp [reach]
      | cons a p => simp at h
  | succ n ih =>
    simp only [reach, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨w, hw, hv⟩)
      · exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨p,hp⟩ := (ih w).mp hv
      exact ⟨.cons hw p, Nat.succ_le_succ hp⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => exact .inl rfl
      | cons a p => exact .inr ⟨_, a, (ih _).mpr ⟨p,Nat.le_of_succ_le_succ hp⟩⟩

theorem mem_reach (n : ℕ) (u v : Vertex) :
    v ∈ reach n u ↔ H.dist u v ≤ n := by
  rw [reach_walk]
  constructor
  · rintro ⟨p,hp⟩; exact (dist_le p).trans hp
  intro h
  obtain ⟨p,hp⟩ := connected.exists_walk_length_eq_dist u v
  exact ⟨p, hp.le.trans h⟩

theorem nbr_shift (z : Cell) (u : Vertex) : nbr (shift z u) = (nbr u).map (shift z) := by
  rcases z with ⟨a,b⟩
  rcases u with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [shift, nbr, sub_eq_add_neg, add_assoc]

theorem reach_shift (z : Cell) (n : ℕ) (u : Vertex) :
    reach n (shift z u) = (reach n u).map (shift z) := by
  induction n generalizing u with
  | zero => simp [reach]
  | succ n ih => simp [reach,nbr_shift,List.flatMap_map,List.map_flatMap,ih]

theorem dist_shift (z : Cell) (u v : Vertex) :
    H.dist (shift z u) (shift z v) = H.dist u v := by
  have h (n : ℕ) : H.dist (shift z u) (shift z v) ≤ n ↔ H.dist u v ≤ n := by
    rw [← mem_reach, ← mem_reach, reach_shift]
    simp [(shift_inj z).eq_iff]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

def ball (t : ℕ) (v : Vertex) : Finset Vertex := (reach (t-1) v).toFinset

theorem mem_ball {t : ℕ} (ht : 0 < t) (v u : Vertex) :
    u ∈ ball t v ↔ H.dist u v < t := by
  rw [ball, List.mem_toFinset, mem_reach, SimpleGraph.dist_comm]; omega

/-- Equation (1.1), including the receiver itself when it is a tower. -/
noncomputable def reception (T : Towers) (t : ℕ) (v : Vertex) : ℕ :=
  ∑ u ∈ ball t v, if T u then t - H.dist u v else 0

def Broadcast (T : Towers) (t r : ℕ) : Prop := ∀ v, r ≤ reception T t v
end Tiling
