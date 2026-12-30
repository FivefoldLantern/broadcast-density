import Broadcast.Patterns
import Mathlib.Data.List.Sort

/- Redundant cross-checks of the data in the manuscript. These equalities
   are checked by the kernel independently of the main argument. -/
namespace Tiling
open Port Plan
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

def representatives : Formula :=
  [(26, false, [0]),
   (18, false, [4]),
   (13, false, [8]),
   (2, false, [18]),
   (5, true, [0,1]),
   (4, true, [0,4]),
   (2, true, [0,8]),
   (3, true, [0,9]),
   (1, false, [0,10]),
   (3, true, [0,12]),
   (3, false, [0,17]),
   (2, true, [0,18]),
   (1, false, [0,19]),
   (1, false, [0,20]),
   (4, false, [4,7]),
   (1, true, [4,10]),
   (1, true, [4,11]),
   (2, true, [4,14]),
   (1, false, [4,16]),
   (2, false, [4,17]),
   (1, true, [4,21]),
   (1, false, [4,23]),
   (2, true, [8,10]),
   (2, true, [8,11]),
   (2, true, [8,13]),
   (1, false, [8,17]),
   (2, false, [8,19]),
   (1, false, [8,22]),
   (1, true, [8,27]),
   (5, false, [16,17]),
   (4, false, [16,18]),
   (2, false, [16,19]),
   (2, true, [16,20]),
   (3, false, [16,21]),
   (2, false, [18,21]),
   (4, true, [0,9,10]),
   (4, false, [0,17,18]),
   (4, false, [0,20,26]),
   (4, true, [4,11,13])]

def rotate : Vertex → Vertex
  | ((x,y),d) => ((y,-x), match d with
    | N => E | E => S | S => W | W => N)

def mirror : Vertex → Vertex
  | ((x,y),d) => ((-x,y), match d with
    | E => W | W => E | a => a)

def symmetries : List (Vertex → Vertex) :=
  [id,rotate,rotate ∘ rotate,rotate ∘ rotate ∘ rotate,
   mirror, rotate ∘ mirror, rotate ∘ rotate ∘ mirror,
   rotate ∘ rotate ∘ rotate ∘ mirror]

def imageTerm (a : Term) (g : Vertex → Vertex) : Term :=
  (a.1,a.2.1, (a.2.2.map (fun i => sites.idxOf (g (site i)))).insertionSort (· ≤ ·))

def expanded : Formula :=
  representatives.flatMap fun a => (symmetries.map (imageTerm a)).eraseDups

theorem support_checked :
    sites.length = 28 ∧ sites.Nodup ∧
    sites.toFinset = (ports.biUnion fun d => ball 4 (0,d)) := by decide +kernel

theorem symmetry_checked :
    symmetries.all (fun g => decide ((sites.map g).Perm sites)) = true := by decide +kernel

theorem expansion_checked :
    representatives.length = 39 ∧ score.length = 262 ∧
    (score.map Prod.snd |>.map Prod.snd).Nodup ∧ expanded.Perm score := by decide +kernel

def histogram (p : Plan) : List ℕ :=
  let values := (reps p).flatMap (table p)
  [2,3,4,5].map (fun i => values.count i)

theorem reception_table :
    histogram A = [6,6,8,0] ∧ histogram B = [0,4,10,2] ∧ histogram C = [0,0,50,22] :=
  by decide +kernel
end Tiling
