namespace Tiling
abbrev Formula := List (Nat × Bool × List Nat)
def gate (one : Nat) (v : Nat → Nat) : List Nat → Nat
  | [] => one
  | i :: is => v i &&& gate one v is
def calcF (one : Nat) (v : Nat → Nat) : Formula → Nat
  | [] => 0
  | (w,b,l) :: fs =>
    let a := gate one v l
    (if b then one ^^^ a else a) * w + calcF one v fs

def ones : Nat → Nat
  | 0 => 1
  | k+1 => ones k ||| (ones k <<< (11 * 2^k))
def col (t i : Nat) : Nat → Nat
  | 0 => if t.testBit i then 1 else 0
  | k+1 =>
    if i = k then ones k <<< (11 * 2^k)
    else col t i k ||| (col t i k <<< (11 * 2^k))

def check (s a b c d : Formula) (k t : Nat) : Bool :=
  let o := ones k
  let v := fun i => col t i k
  let sig := fun f => (calcF o v f + o * 1020)
  let value := calcF o v s + o * 716
  let top := o <<< 10
  ((sig a &&& sig b &&& sig c &&& sig d &&& top) &&& (top ^^^ value)) == 0
end Tiling
