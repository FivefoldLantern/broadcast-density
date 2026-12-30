import Broadcast.Graph
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Tiling
open Finset Port
set_option maxHeartbeats 900000

def axis (n : ℕ) := Ico (-(n:ℤ)) (n:ℤ)
def Q (n : ℕ) : Finset Cell := axis n ×ˢ axis n
def ports : Finset Port := {N,E,S,W}
def box (n : ℕ) : Finset Vertex := Q n ×ˢ ports
def count (T : Towers) (s : Finset Vertex) : ℤ := ∑ v ∈ s, ((T v).toNat : ℤ)
def occ (T : Towers) (z : Cell) : ℤ :=
  ((T (z,N)).toNat : ℤ) + (T (z,E)).toNat + (T (z,S)).toNat + (T (z,W)).toNat

@[simp] theorem mem_ports (d : Port) : d ∈ ports := by cases d <;> decide
@[simp] theorem axis_size (n : ℕ) : (axis n).card = 2*n := by
  rw [axis,Int.card_Ico]; omega
@[simp] theorem Q_size (n : ℕ) : (Q n).card = 4*n^2 := by
  simp [Q]; ring
@[simp] theorem box_size (n : ℕ) : (box n).card = 16*n^2 := by
  rw [box,card_product,Q_size,show ports.card = 4 by decide]; ring

theorem occ_bounds (T : Towers) (z : Cell) : 0 ≤ occ T z ∧ occ T z ≤ 4 := by
  unfold occ
  cases T (z,N) <;> cases T (z,E) <;> cases T (z,S) <;> cases T (z,W) <;> decide

theorem count_box (T : Towers) (n : ℕ) : count T (box n) = ∑ z ∈ Q n, occ T z := by
  rw [count, box, sum_product]
  apply sum_congr rfl
  intro z _
  simp [ports, occ, add_assoc]

theorem count_card (T : Towers) (s : Finset Vertex) :
    count T s = ((s.filter (fun v => T v)).card : ℤ) := by
  have h : ((s.filter (fun v => T v)).card : ℤ) =
      ∑ v ∈ s.filter (fun v => T v), (1:ℤ) := by simp
  rw [h, sum_filter, count]
  apply sum_congr rfl
  intro v _
  cases T v <;> simp

theorem count_bounds (T : Towers) (s : Finset Vertex) :
    0 ≤ count T s ∧ count T s ≤ (s.card:ℤ) := by
  rw [count_card]
  exact ⟨by positivity, by exact_mod_cast card_filter_le _ _⟩

theorem sum_abs_bound {ι : Type} (s : Finset ι) (f : ι → ℤ) (b : ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ b) : |∑ i ∈ s, f i| ≤ (s.card:ℤ)*b := by
  apply (abs_sum_le_sum_abs f s).trans
  simpa using (sum_le_sum hf)

def lineSum (n : ℕ) (f : ℤ → ℤ) (d : ℤ) := ∑ i ∈ axis n, f (i+d)

theorem line_step (n : ℕ) (f : ℤ → ℤ) (b : ℤ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ b) (d : ℤ) :
    |lineSum n f (d+1) - lineSum n f d| ≤ b := by
  have h := sum_Ico_int_sub n (fun x => f (x+d))
  simp only [sum_sub_distrib, show ∀ i : ℤ, i + 1 + d = i + (d+1) from fun i => by omega] at h
  rw [abs_sub_comm]
  unfold lineSum axis
  rw [h, abs_le]
  have := hf (-↑n + d)
  have := hf (↑n + d)
  omega

theorem line_move (n : ℕ) (f : ℤ → ℤ) (b : ℤ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ b) (d : ℤ) :
    |lineSum n f d - ∑ i ∈ axis n, f i| ≤ |d| * b := by
  induction d using Int.induction_on with
  | zero => simp [lineSum]
  | succ i ih =>
    apply (abs_sub_le _ (lineSum n f i) _).trans
    apply (add_le_add (line_step n f b hf i) ih).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ (i:ℤ)+1),abs_of_nonneg (by positivity : 0 ≤ (i:ℤ)),add_mul,one_mul,add_comm]
  | pred i ih =>
    have h := line_step n f b hf (-↑i-1)
    rw [sub_add_cancel, abs_sub_comm] at h
    apply (abs_sub_le _ (lineSum n f (-↑i)) _).trans
    apply (add_le_add h ih).trans
    rw [show |-(i:ℤ)-1| = |-(i:ℤ)|+1 by rw [abs_of_nonpos (by omega : -(i:ℤ)-1 ≤ 0),
      abs_of_nonpos (by omega : -(i:ℤ) ≤ 0)]; omega,add_mul,one_mul,add_comm]

theorem move (n : ℕ) (f : Cell → ℤ) (b : ℤ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ b) (a : Cell) :
    |(∑ z ∈ Q n, f (z+a)) - ∑ z ∈ Q n, f z| ≤ 2*(n:ℤ)*(|a.1|+|a.2|)*b := by
  rcases a with ⟨u,v⟩
  simp only [Q,sum_product,Prod.mk_add_mk]
  apply (abs_sub_le _ (∑ x ∈ axis n, ∑ y ∈ axis n, f (x+u,y)) _).trans
  have h1 : |(∑ x ∈ axis n, ∑ y ∈ axis n, f (x+u,y+v)) -
      ∑ x ∈ axis n, ∑ y ∈ axis n, f (x+u,y)| ≤ ((axis n).card:ℤ) * (|v| * b) := by
    rw [← sum_sub_distrib]
    apply sum_abs_bound
    intro x _
    exact line_move n (fun y => f (x+u,y)) b (fun y => hf _) v
  have h2 : |(∑ x ∈ axis n, ∑ y ∈ axis n, f (x+u,y)) -
      ∑ x ∈ axis n, ∑ y ∈ axis n, f (x,y)| ≤ ((axis n).card:ℤ) * (|u| * b) := by
    rw [sum_comm, sum_comm (s := axis n) (t := axis n) (f := fun x y => f (x,y)), ← sum_sub_distrib]
    apply sum_abs_bound
    intro y _
    exact line_move n (fun x => f (x,y)) b (fun x => hf _) u
  apply (add_le_add h1 h2).trans
  rw [axis_size]
  push_cast
  exact le_of_eq (by ring)
end Tiling
