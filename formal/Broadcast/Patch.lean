import Broadcast.Window
namespace Tiling
open Port Finset
set_option maxHeartbeats 850000

/-- Corners of the unit cell with southwest corner (x,y), in cyclic order. -/
def oct : Cell → Finset Vertex
  | (x,y) => {((x,y),N), ((x,y),E), ((x+1,y),W), ((x+1,y),N),
              ((x+1,y+1),S), ((x+1,y+1),W), ((x,y+1),E), ((x,y+1),S)}

/-- Centered 2n by 2n octagon window, each vertex counted only once. -/
def patch (n : ℕ) : Finset Vertex := (Q n).biUnion oct

def strip (n : ℕ) : Port → Finset Cell
  | N => Icc (-(n:ℤ)) n ×ˢ axis n
  | E => axis n ×ˢ Icc (-(n:ℤ)) n
  | S => Icc (-(n:ℤ)) n ×ˢ Ioc (-(n:ℤ)) n
  | W => Ioc (-(n:ℤ)) n ×ˢ Icc (-(n:ℤ)) n

def incident (x y : ℤ) : Port → Cell × Cell
  | N => ((x,y),(x-1,y))
  | E => ((x,y),(x,y-1))
  | S => ((x,y-1),(x-1,y-1))
  | W => ((x-1,y),(x-1,y-1))

theorem oct_mem (x y : ℤ) (d : Port) (a : Cell) :
    ((x,y),d) ∈ oct a ↔ a = (incident x y d).1 ∨ a = (incident x y d).2 := by
  rcases a with ⟨u,v⟩
  cases d <;> simp [oct,incident] <;> omega

theorem patch_mem (n : ℕ) (z : Cell) (d : Port) : (z,d) ∈ patch n ↔ z ∈ strip n d := by
  rcases z with ⟨x,y⟩
  simp only [patch,mem_biUnion,oct_mem,and_or_left,exists_or,exists_eq_right]
  cases d <;> simp [incident,Q,axis,strip] <;> omega

theorem patch_size (n : ℕ) : (patch n).card = 16*n^2 + 8*n := by
  let f := fun d => strip n d ×ˢ ({d} : Finset Port)
  have h : patch n = ports.biUnion f := by
    ext ⟨z,d⟩
    simp only [patch_mem,mem_biUnion,mem_ports,true_and,f,mem_product,mem_singleton]
    simp
  have hd : (ports : Set Port).PairwiseDisjoint f := by
    intro i _ j _ hij
    rw [Function.onFun,Finset.disjoint_left]
    rintro ⟨z,d⟩ h₁ h₂
    simp only [f,mem_product,mem_singleton] at h₁ h₂
    exact hij (h₁.2.symm.trans h₂.2)
  have sizes (d : Port) : (f d).card = (2*n+1)*(2*n) := by
    have hc : ((n:ℤ) + 1 - -↑n).toNat = 2*n+1 := by omega
    have ho : ((n:ℤ) - -↑n).toNat = 2*n := by omega
    cases d <;> simp only [f, strip, card_product, card_singleton, mul_one, axis_size,
        Int.card_Icc,Int.card_Ioc,hc,ho] <;> ring
  rw [h,card_biUnion hd]
  simp only [sizes,sum_const,smul_eq_mul,show ports.card = 4 by decide]
  ring

theorem count_inc (T : Towers) {s t : Finset Vertex} (h : s ⊆ t) :
    count T s ≤ count T t ∧ count T t - count T s ≤ (t.card:ℤ) - s.card := by
  have h1 := count_bounds T (t \ s)
  rw [count, sum_sdiff_eq_sub h, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)] at h1
  unfold count
  omega

theorem patch_error (T : Towers) (n : ℕ) :
    |count T (patch n) - count T (box n)| ≤ 40 * (n:ℤ) := by
  cases n with
  | zero =>
    have h := count_bounds T (patch 0)
    have g := count_bounds T (box 0)
    simp only [box_size,patch_size] at h g
    rw [abs_le]; omega
  | succ n =>
    have hs : box n ⊆ patch (n+1) := by
      rintro ⟨⟨x,y⟩,d⟩ h
      simp [box,Q,axis] at h
      rw [patch_mem]
      cases d <;> simp [strip,axis] <;> omega
    have ht : box n ⊆ box (n+1) := by
      rintro ⟨⟨x,y⟩,d⟩ h
      simp [box,Q,axis] at h ⊢; omega
    have hp := count_inc T hs
    have hb := count_inc T ht
    rw [patch_size,box_size] at hp
    rw [box_size,box_size] at hb
    push_cast at hp hb ⊢
    rw [abs_le]
    constructor <;> linarith
end Tiling
