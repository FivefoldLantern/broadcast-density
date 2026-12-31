import Census
import Broadcast.Certificate
import Broadcast.Normalize

namespace Tiling.Census
open Port Plan

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

theorem core_actions :
    symmetries.map (fun g => (List.range 16).map (fun i => sites.idxOf (g (site i)))) =
      perms := by decide +kernel

def shellSizes (d : Port) : List ℕ :=
  (List.range 4).map fun r => ((ball (r+1) (0,d)) \
    (if r = 0 then ∅ else ball r (0,d))).card

theorem shells :
    ∀ d : Port, shellSizes d = [1,3,5,8] := by
  intro d
  cases d <;> decide +kernel

def capacity (r : ℕ) : ℕ :=
  min 4 r + 3 * min 3 r + 5 * min 2 r + 8

theorem bounds_table :
    capacity 2 = 2*13 ∧ capacity 3 = 3*10 ∧ capacity 4 = 31 ∧
    1*80 < 9*10 ∧ 1*7 < 1*8 ∧ 5*6 < 1*36 ∧
    1*10 < 1*13 ∧ 1*8 < 1*10 ∧ 4*36 < 5*31 ∧
    10 * capacity 4 = 310 ∧ 72*4 = 288 ∧ 310-288 = 22 := by decide +kernel

def row (p : Plan) (w : ℕ) (y : ℤ) : List (Option Port) :=
  (List.range w).map (fun x => letter p (phase p (x,y)))

theorem pattern_rows :
    row A 5 0 = [some N, none, none, some S, none] ∧
    row B 4 0 = [some N, none, some E, none] ∧
    row C 6 0 = [some N, none, none, some S, none, none] ∧
    row C 6 (-1) = [none, some W, some N, none, some N, some E] ∧
    row C 6 (-2) = [none, some S, some E, none, some W, some S] := by decide +kernel

def angle : Port → ℕ | N => 90 | E => 0 | S => 270 | W => 180

def marks : List (ℕ × ℤ × ℕ) :=
  ([0,-1,-2] : List ℤ).flatMap fun y => (List.range 6).filterMap fun (x : ℕ) =>
    (letter C (phase C (x,y))).map fun d => (x,y,angle d)

theorem figure_data :
    marks = [(0,0,90),(3,0,270),(1,-1,180),(2,-1,90),(4,-1,90),(5,-1,0),
      (1,-2,270),(2,-2,0),(4,-2,180),(5,-2,270)] := by decide +kernel

theorem lane_bounds :
    1024 * 4096 < 16777215 ∧ 824 + 4*1024 < 2^23 ∧ 4096 < 2^23 ∧
    2^28 = 268435456 ∧ 0x0104 = 2^2 + 2^8 := by decide +kernel

def power (d : Port) (i : ℕ) := powerAt (0,d) (site i)
def bands := [N,E,S,W]
def outside (d : Port) :=
  (List.range' 16 12).filter fun i => 0 < power d i

theorem reception_groups :
    bands.map (fun d => (List.range 16).filter (fun i => power d i == 0)) =
      [[10,11],[8,9],[12,13],[14,15]] ∧
    bands.map outside = [1,2,3,4].map group ∧
    bands.all (fun d => (outside d).all (fun i => power d i == 1)) = true ∧
    (bands.flatMap outside).Perm (List.range' 16 12) := by decide +kernel

theorem transported_groups :
    symmetries.all (fun g => bands.all (fun d =>
      bands.any (fun e => decide (((outside d).map (fun i => sites.idxOf (g (site i)))).Perm
        (outside e))))) = true := by decide +kernel

theorem coefficients :
    (representatives.filter fun a => a.2.1 &&
      (a.2.2.filter (· ≥ 16)).length ≥ 2).map (fun a => a.2.2) = [[16,20]] ∧
    (terms 0 ++ terms 1 ++ terms 2 ++ terms 3 ++ terms 4 ++ terms 5).Perm score := by
  decide +kernel

theorem completions :
    (List.range 5).map (fun s => ((List.range 8).filter fun k =>
      4 ≤ s + ((List.range 3).filter k.testBit).length).length) = [0,1,4,7,8] := by
  decide +kernel

#print axioms core_actions
#print axioms shells
#print axioms bounds_table
#print axioms pattern_rows
#print axioms figure_data
#print axioms lane_bounds
#print axioms coefficients
#print axioms completions
#print axioms reception_groups
#print axioms transported_groups
#print axioms Tiling.row_spec
#print axioms Tiling.reception_table
#print axioms Tiling.support_checked
#print axioms Tiling.symmetry_checked
#print axioms Tiling.expansion_checked
#print axioms Tiling.debit_score
#print axioms Tiling.mass_score
#print axioms Tiling.classes_checked
end Tiling.Census
