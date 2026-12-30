import Mathlib.Data.List.Sort
import Broadcast.Reception
import Broadcast.Window

namespace Tiling
open Port Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 7000

def coeff (a : Term) : ℤ := if a.2.1 then -(a.1:ℤ) else a.1
def debit : Formula → ℤ
  | [] => 0
  | (w,b,_) :: fs => (if b then (w:ℤ) else 0) + debit fs

def rank (p : Vertex) : ℤ :=
  12*p.1.1 + 4*p.1.2 + match p.2 with
  | N => 0 | E => 1 | S => 2 | W => 3
def ordered (a : Term) : List Vertex :=
  (a.2.2.map site).insertionSort (fun u v => rank u ≤ rank v)
def base (a : Term) : Cell := ((ordered a).headD (0,N)).1
def shape (a : Term) := (ordered a).map (shift (-base a))

def mon (T : Towers) (u : List Vertex) (z : Cell) : ℤ :=
  ((u.all fun p => T (shift z p)).toNat : ℤ)
def termAt (T : Towers) (z : Cell) (a : Term) : ℤ :=
  coeff a * mon T (shape a) (z+base a)

theorem unshift (T : Towers) (z : Cell) (a : Term) :
    mon T (shape a) (z+base a) = ((a.2.2.all (bits T z)).toNat : ℤ) := by
  unfold mon shape
  simp only [List.all_map, Function.comp_def, shift_add, add_neg_cancel_right]
  rw [ordered, (List.perm_insertionSort _ _).all_eq]
  simp [Function.comp_def]
  rfl

def poly (T : Towers) (z : Cell) (f : Formula) : ℤ :=
  (f.map (termAt T z)).sum

theorem poly_raw (T : Towers) (z : Cell) (f : Formula) :
    poly T z f = (raw (bits T z) f : ℤ) - debit f := by
  induction f with
  | nil => simp [poly,raw,debit]
  | cons a f ih =>
    rcases a with ⟨w,b,l⟩
    change termAt T z (w,b,l) + poly T z f = _
    rw [ih,termAt,unshift,raw,debit]
    simp only [coeff]
    cases b <;> cases h : l.all (bits T z) <;> simp <;> ring

/-- Collect coefficients with identical translated lists, keeping port labels. -/
abbrev Classes := List (List Vertex × ℤ)
def accumulate (u : List Vertex) (c : ℤ) : Classes → Classes
  | [] => [(u,c)]
  | (v,w) :: vs =>
    if u = v then (v,c+w) :: vs else (v,w) :: accumulate u c vs
def collect : Formula → Classes
  | [] => []
  | a :: f => accumulate (shape a) (coeff a) (collect f)
def trim (l : Classes) := l.filter fun a => decide (a.2 ≠ 0)

def singles : Classes :=
  [([(0,N)],72), ([(0,E)],72), ([(0,S)],72), ([(0,W)],72)]

def total (T : Towers) (z : Cell) (l : Classes) : ℤ :=
  (l.map fun a => a.2 * mon T a.1 z).sum

theorem total_cons (T : Towers) (z : Cell) (v : List Vertex) (w : ℤ) (l : Classes) :
    total T z ((v,w)::l) = w * mon T v z + total T z l := rfl

theorem accumulated (T : Towers) (z : Cell) (u : List Vertex) (c : ℤ) (l : Classes) :
    total T z (accumulate u c l) = c * mon T u z + total T z l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨v,w⟩
    rw [accumulate]
    split
    · subst u; rw [total_cons,total_cons,add_mul,add_assoc]
    · rw [total_cons,total_cons,ih,add_left_comm]

theorem trim_total (T : Towers) (z : Cell) (l : Classes) :
    total T z (trim l) = total T z l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨v,w⟩
    rw [trim,List.filter_cons]
    by_cases h : w = 0
    · subst w; simpa [total,trim] using ih
    · simp [total,trim,h] at ih ⊢; exact ih

theorem collect_step (T : Towers) (z : Cell) (a : Term) (f : Formula) :
    total T z (collect (a::f)) = coeff a * mon T (shape a) z + total T z (collect f) := by
  rw [collect,accumulated]

theorem debit_score : debit score = 268 := by decide +kernel
theorem mass_score : mass score = 824 := by decide +kernel
theorem small_moves : score.all (fun a => decide (|(base a).1| + |(base a).2| ≤ 2)) = true :=
  by decide +kernel
theorem classes_checked : (collect score).length = 90 ∧ (trim (collect score)).Perm singles :=
  by decide +kernel

theorem cancellation (T : Towers) (z : Cell) :
    total T z (collect score) = 72 * occ T z := by
  rw [← trim_total, total, (classes_checked.2.map _).sum_eq]
  simp [singles,mon,shift,occ]
  ring

end Tiling
