import Broadcast.Data

/-! Recompute the local counting tables. In the outer loop each base-2^24
digit represents one core, in increasing mask order. A test returns just
the low bit of each passing digit. The sentinel for the empty minimum
is 1024. The signed score is translated by the sum 268 of its debits. -/
namespace Tiling.Census
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option Elab.async false

def bits := 24
def unitMask : Nat → Nat
  | 0 => 1
  | k+1 => unitMask k ||| (unitMask k <<< (bits * 2^k))
def input (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    if j == k then unitMask k <<< (bits * 2^k)
    else input j k ||| (input j k <<< (bits * 2^k))

def o := unitMask 10
def h := 8388608
def yes (x y : Nat) := ((x + o*h - y) >>> 23) &&& o
def keep (m x : Nat) := (m*16777215) &&& x
def smaller (a b : Nat) := keep (yes a b) b ||| keep (o ^^^ yes a b) a
def sumDigits (x : Nat) := x % 16777215

def group : Nat → List Nat
  | 1 => [19,22,27]
  | 2 => [23,25,26]
  | 3 => [17,21,24]
  | _ => [16,18,20]

def bucket (xs : List Nat) : Nat :=
  if xs.all (· < 16) then 0 else
    ([1,2,3,4].find? fun j => xs.all fun i => i < 16 || (group j).contains i).getD 5
def terms (j : Nat) := score.filter (fun a => bucket a.2.2 == j)
def basic (j i : Nat) : Nat :=
  if i < 10 then input i 10 else if i < 16 && j.testBit (i-10) then o else 0
def signal (j : Nat) (r : Formula) := calcF o (basic j) r
def fill (j d k i : Nat) : Nat :=
  if i < 16 then basic j i else if k.testBit ((group d).idxOf i) then o else 0
def price (j d s k : Nat) :=
  let feasible := yes (s + o * ((List.range 3).filter k.testBit).length) (4*o)
  calcF o (fill j d k) (terms d) + (o ^^^ feasible)*1024
def cost (j d s : Nat) :=
  ((List.range 8).map (price j d s)).foldl smaller (o*1024)

/-- Multiply each digit by 0, 1, 4, 7 or 8 according to reception in the core. -/
def countNext (x s : Nat) :=
  keep (yes s o) x + keep (yes s (o*2)) x * 3 +
    keep (yes s (o*3)) x * 3 + keep (yes s (o*4)) x
def signals (j : Nat) := [r0,r1,r2,r3].map (signal j)
def totalWays (j : Nat) := sumDigits ((signals j).foldl countNext o)
def feasible (j : Nat) := (signals j).foldl (fun m s => m &&& yes s o) o
def bound (j : Nat) :=
  calcF o (basic j) (terms 0) + cost j 1 (signal j r0) +
    cost j 2 (signal j r1) + cost j 3 (signal j r2) + cost j 4 (signal j r3)
def screen (j : Nat) :=
  let m := feasible j
  let lo := bound j
  let le := m &&& yes (o*308) lo
  let lt := m &&& yes (o*307) lo
  [sumDigits m, totalWays j, sumDigits lt, sumDigits (lt ^^^ le)]

theorem cross_terms : (terms 5).all (fun a => !a.2.1) = true := by decide +kernel

def perms : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 2, 3, 0, 6, 4, 7, 5, 12, 13, 9, 8, 15, 14, 10, 11], [2, 3, 0, 1, 7, 6, 5, 4, 15, 14, 13, 12, 11, 10, 9, 8], [3, 0, 1, 2, 5, 7, 4, 6, 11, 10, 14, 15, 8, 9, 13, 12], [0, 3, 2, 1, 7, 5, 6, 4, 14, 15, 11, 10, 13, 12, 8, 9], [1, 0, 3, 2, 5, 4, 7, 6, 10, 11, 8, 9, 14, 15, 12, 13], [2, 1, 0, 3, 4, 6, 5, 7, 9, 8, 12, 13, 10, 11, 15, 14], [3, 2, 1, 0, 6, 7, 4, 5, 13, 12, 15, 14, 9, 8, 11, 10]]
def rows : List (Nat × Nat × Nat × Nat × Nat) := [
    (0x0001, 4, 28, 40, 7),
    (0x0010, 4, 28, 60, 0),
    (0x0011, 8, 40, 40, 4),
    (0x0030, 4, 38, 40, 3),
    (0x0060, 2, 40, 40, 4),
    (0x0101, 8, 37, 40, 1),
    (0x0102, 8, 40, 40, 8),
    (0x0104, 8, 36, 40, 1),
    (0x0108, 8, 39, 40, 2),
    (0x0110, 8, 40, 52, 0),
    (0x0120, 8, 31, 40, 1),
    (0x0140, 8, 31, 40, 1),
    (0x0180, 8, 31, 40, 6),
    (0x0380, 4, 40, 40, 2),
    (0x0540, 8, 40, 40, 2),
    (0x0640, 8, 40, 40, 2),
    (0x0680, 8, 40, 40, 3),
    (0x0a00, 4, 40, 72, 0),
    (0x0a40, 8, 40, 40, 3),
    (0x1400, 4, 22, 58, 0),
    (0x1480, 4, 40, 40, 4),
    (0x1500, 8, 33, 42, 0),
    (0x1800, 4, 22, 58, 0),
    (0x1900, 8, 33, 42, 0),
    (0x1a00, 8, 33, 42, 0),
    (0x1c00, 8, 36, 46, 0),
    (0x2900, 8, 33, 42, 0)]
def blocks : List (List Nat) := [
  [1020, 4098578, 24, 15],
  [1023, 4143883, 6, 6],
  [1023, 4143883, 6, 7],
  [1023, 4157056, 0, 1],
  [1023, 4143883, 6, 6],
  [1024, 4179776, 3, 1],
  [1024, 4179776, 3, 0],
  [1024, 4188832, 1, 0],
  [1023, 4143883, 6, 7],
  [1024, 4179776, 3, 0],
  [1024, 4179776, 3, 1],
  [1024, 4188832, 1, 0],
  [1023, 4157056, 0, 1],
  [1024, 4188832, 1, 0],
  [1024, 4188832, 1, 0],
  [1024, 4194304, 0, 0],
  [1023, 4158345, 9, 3],
  [1024, 4176561, 2, 2],
  [1024, 4176561, 2, 2],
  [1024, 4180800, 0, 0],
  [1024, 4176561, 2, 3],
  [1024, 4191264, 1, 0],
  [1024, 4191264, 1, 0],
  [1024, 4193344, 0, 0],
  [1024, 4176561, 2, 2],
  [1024, 4191264, 1, 0],
  [1024, 4191264, 1, 0],
  [1024, 4193344, 0, 0],
  [1024, 4180800, 0, 0],
  [1024, 4193344, 0, 0],
  [1024, 4193344, 0, 0],
  [1024, 4194304, 0, 0],
  [1023, 4158345, 9, 3],
  [1024, 4176561, 2, 3],
  [1024, 4176561, 2, 2],
  [1024, 4180800, 0, 0],
  [1024, 4176561, 2, 2],
  [1024, 4191264, 1, 0],
  [1024, 4191264, 1, 0],
  [1024, 4193344, 0, 0],
  [1024, 4176561, 2, 2],
  [1024, 4191264, 1, 0],
  [1024, 4191264, 1, 0],
  [1024, 4193344, 0, 0],
  [1024, 4180800, 0, 0],
  [1024, 4193344, 0, 0],
  [1024, 4193344, 0, 0],
  [1024, 4194304, 0, 0],
  [1023, 4170816, 2, 1],
  [1024, 4184512, 0, 0],
  [1024, 4184512, 0, 0],
  [1024, 4189184, 0, 0],
  [1024, 4184512, 0, 0],
  [1024, 4191744, 0, 0],
  [1024, 4191744, 0, 0],
  [1024, 4193792, 0, 0],
  [1024, 4184512, 0, 0],
  [1024, 4191744, 0, 0],
  [1024, 4191744, 0, 0],
  [1024, 4193792, 0, 0],
  [1024, 4189184, 0, 0],
  [1024, 4193792, 0, 0],
  [1024, 4193792, 0, 0],
  [1024, 4194304, 0, 0]]
abbrev Row := Nat × Nat × Nat × Nat × Nat
-- mask, number of images, L, minimum attainable score and number at 40.
def turn (a : Nat) (g : List Nat) :=
  ((List.range 16).filter a.testBit).foldl (fun z j => z ||| (1 <<< (g[j]?.getD 0))) 0
def orbit (a : Nat) := (perms.map (turn a)).eraseDups
def imageChecks (r : Row) :=
  let images := orbit r.1
  images.length == r.2.1 && images.all (fun a => r.1 ≤ a)

def labels := rows.flatMap fun r => (orbit r.1).map (fun a => (a,r.2.2.1))
def expected (j : Nat) :=
  (labels.filter (fun p => p.1 / 1024 == j)).foldl
    (fun a p => a + ((268+p.2) <<< (24*(p.1%1024)))) 0
def checkCore (j : Nat) (v : List Nat) :=
  screen j == v &&
    keep (feasible j &&& yes (308*o) (bound j)) (bound j) == expected j

-- Every core on or below the threshold is checked, including nonrepresentatives.
def completed (a j i : Nat) : Nat :=
  if i < 16 then (if a.testBit i then o else 0) else basic j (i-16)
def checkTail (a m j : Nat) :=
  let v := completed a j
  let f := ([r0,r1,r2,r3].map (calcF o v)).foldl (fun x s => x &&& yes s (4*o)) o
  let x := calcF o v score
  let below := f &&& yes ((267+m)*o) x
  let exactMin := f &&& yes ((268+m)*o) x
  (below == 0, sumDigits exactMin, sumDigits (f &&& yes (308*o) x))
def checkMin (r : Row) (a : Nat) : Bool :=
  let tails := (List.range 4).map (checkTail a r.2.2.2.1)
  tails.all Prod.fst &&
    (tails.map (fun t => t.2.1)).sum > 0 &&
    (tails.map (fun t => t.2.2)).sum == r.2.2.2.2
def checkClass (r : Row) := imageChecks r && (orbit r.1).all (checkMin r)

theorem distinct_cores :
    labels.length = 178 ∧ (labels.map Prod.fst).Nodup ∧
    labels.all (fun p => p.1 < 65536) = true ∧
    (rows.filter fun r => r.2.2.1 < 40).length = 16 ∧
    (rows.filter fun r => r.2.2.1 == 40).length = 11 := by decide +kernel

def atColumn (i : Nat) := (blocks.map fun row => row[i]?.getD 0).sum
def ties := (rows.map fun r => r.2.1 * r.2.2.2.2).sum
theorem totals :
    blocks.length = 64 ∧ 65536 - atColumn 0 = 13 ∧
    atColumn 1 = 267598488 ∧ atColumn 2 = 108 ∧ atColumn 3 = 70 ∧
    atColumn 0 - atColumn 2 - atColumn 3 = 65345 ∧ ties = 344 := by decide +kernel
def witness : Nat := 1 + 2^17 + 2^20 + 2^23 + 2^24
def atMask (a : Nat) (r : Formula) := calcF 1 (fun i => if a.testBit i then 1 else 0) r
theorem sample :
    [r0,r1,r2,r3].map (fun r => 4 - atMask 1 r) = [0,1,2,1] ∧
    8*7*4*7 = (1568:Nat) ∧ atMask witness score = 268+40 ∧
    [r0,r1,r2,r3].all (fun r => 4 ≤ atMask witness r) = true := by decide +kernel

theorem core_0 : checkCore 0 (blocks[0]?.getD []) = true := by decide +kernel
theorem core_1 : checkCore 1 (blocks[1]?.getD []) = true := by decide +kernel
theorem core_2 : checkCore 2 (blocks[2]?.getD []) = true := by decide +kernel
theorem core_3 : checkCore 3 (blocks[3]?.getD []) = true := by decide +kernel
theorem core_4 : checkCore 4 (blocks[4]?.getD []) = true := by decide +kernel
theorem core_5 : checkCore 5 (blocks[5]?.getD []) = true := by decide +kernel
theorem core_6 : checkCore 6 (blocks[6]?.getD []) = true := by decide +kernel
theorem core_7 : checkCore 7 (blocks[7]?.getD []) = true := by decide +kernel
theorem core_8 : checkCore 8 (blocks[8]?.getD []) = true := by decide +kernel
theorem core_9 : checkCore 9 (blocks[9]?.getD []) = true := by decide +kernel
theorem core_10 : checkCore 10 (blocks[10]?.getD []) = true := by decide +kernel
theorem core_11 : checkCore 11 (blocks[11]?.getD []) = true := by decide +kernel
theorem core_12 : checkCore 12 (blocks[12]?.getD []) = true := by decide +kernel
theorem core_13 : checkCore 13 (blocks[13]?.getD []) = true := by decide +kernel
theorem core_14 : checkCore 14 (blocks[14]?.getD []) = true := by decide +kernel
theorem core_15 : checkCore 15 (blocks[15]?.getD []) = true := by decide +kernel
theorem core_16 : checkCore 16 (blocks[16]?.getD []) = true := by decide +kernel
theorem core_17 : checkCore 17 (blocks[17]?.getD []) = true := by decide +kernel
theorem core_18 : checkCore 18 (blocks[18]?.getD []) = true := by decide +kernel
theorem core_19 : checkCore 19 (blocks[19]?.getD []) = true := by decide +kernel
theorem core_20 : checkCore 20 (blocks[20]?.getD []) = true := by decide +kernel
theorem core_21 : checkCore 21 (blocks[21]?.getD []) = true := by decide +kernel
theorem core_22 : checkCore 22 (blocks[22]?.getD []) = true := by decide +kernel
theorem core_23 : checkCore 23 (blocks[23]?.getD []) = true := by decide +kernel
theorem core_24 : checkCore 24 (blocks[24]?.getD []) = true := by decide +kernel
theorem core_25 : checkCore 25 (blocks[25]?.getD []) = true := by decide +kernel
theorem core_26 : checkCore 26 (blocks[26]?.getD []) = true := by decide +kernel
theorem core_27 : checkCore 27 (blocks[27]?.getD []) = true := by decide +kernel
theorem core_28 : checkCore 28 (blocks[28]?.getD []) = true := by decide +kernel
theorem core_29 : checkCore 29 (blocks[29]?.getD []) = true := by decide +kernel
theorem core_30 : checkCore 30 (blocks[30]?.getD []) = true := by decide +kernel
theorem core_31 : checkCore 31 (blocks[31]?.getD []) = true := by decide +kernel
theorem core_32 : checkCore 32 (blocks[32]?.getD []) = true := by decide +kernel
theorem core_33 : checkCore 33 (blocks[33]?.getD []) = true := by decide +kernel
theorem core_34 : checkCore 34 (blocks[34]?.getD []) = true := by decide +kernel
theorem core_35 : checkCore 35 (blocks[35]?.getD []) = true := by decide +kernel
theorem core_36 : checkCore 36 (blocks[36]?.getD []) = true := by decide +kernel
theorem core_37 : checkCore 37 (blocks[37]?.getD []) = true := by decide +kernel
theorem core_38 : checkCore 38 (blocks[38]?.getD []) = true := by decide +kernel
theorem core_39 : checkCore 39 (blocks[39]?.getD []) = true := by decide +kernel
theorem core_40 : checkCore 40 (blocks[40]?.getD []) = true := by decide +kernel
theorem core_41 : checkCore 41 (blocks[41]?.getD []) = true := by decide +kernel
theorem core_42 : checkCore 42 (blocks[42]?.getD []) = true := by decide +kernel
theorem core_43 : checkCore 43 (blocks[43]?.getD []) = true := by decide +kernel
theorem core_44 : checkCore 44 (blocks[44]?.getD []) = true := by decide +kernel
theorem core_45 : checkCore 45 (blocks[45]?.getD []) = true := by decide +kernel
theorem core_46 : checkCore 46 (blocks[46]?.getD []) = true := by decide +kernel
theorem core_47 : checkCore 47 (blocks[47]?.getD []) = true := by decide +kernel
theorem core_48 : checkCore 48 (blocks[48]?.getD []) = true := by decide +kernel
theorem core_49 : checkCore 49 (blocks[49]?.getD []) = true := by decide +kernel
theorem core_50 : checkCore 50 (blocks[50]?.getD []) = true := by decide +kernel
theorem core_51 : checkCore 51 (blocks[51]?.getD []) = true := by decide +kernel
theorem core_52 : checkCore 52 (blocks[52]?.getD []) = true := by decide +kernel
theorem core_53 : checkCore 53 (blocks[53]?.getD []) = true := by decide +kernel
theorem core_54 : checkCore 54 (blocks[54]?.getD []) = true := by decide +kernel
theorem core_55 : checkCore 55 (blocks[55]?.getD []) = true := by decide +kernel
theorem core_56 : checkCore 56 (blocks[56]?.getD []) = true := by decide +kernel
theorem core_57 : checkCore 57 (blocks[57]?.getD []) = true := by decide +kernel
theorem core_58 : checkCore 58 (blocks[58]?.getD []) = true := by decide +kernel
theorem core_59 : checkCore 59 (blocks[59]?.getD []) = true := by decide +kernel
theorem core_60 : checkCore 60 (blocks[60]?.getD []) = true := by decide +kernel
theorem core_61 : checkCore 61 (blocks[61]?.getD []) = true := by decide +kernel
theorem core_62 : checkCore 62 (blocks[62]?.getD []) = true := by decide +kernel
theorem core_63 : checkCore 63 (blocks[63]?.getD []) = true := by decide +kernel

theorem core_checks :
    checkCore 0 (blocks[0]?.getD []) = true ∧
    checkCore 1 (blocks[1]?.getD []) = true ∧
    checkCore 2 (blocks[2]?.getD []) = true ∧
    checkCore 3 (blocks[3]?.getD []) = true ∧
    checkCore 4 (blocks[4]?.getD []) = true ∧
    checkCore 5 (blocks[5]?.getD []) = true ∧
    checkCore 6 (blocks[6]?.getD []) = true ∧
    checkCore 7 (blocks[7]?.getD []) = true ∧
    checkCore 8 (blocks[8]?.getD []) = true ∧
    checkCore 9 (blocks[9]?.getD []) = true ∧
    checkCore 10 (blocks[10]?.getD []) = true ∧
    checkCore 11 (blocks[11]?.getD []) = true ∧
    checkCore 12 (blocks[12]?.getD []) = true ∧
    checkCore 13 (blocks[13]?.getD []) = true ∧
    checkCore 14 (blocks[14]?.getD []) = true ∧
    checkCore 15 (blocks[15]?.getD []) = true ∧
    checkCore 16 (blocks[16]?.getD []) = true ∧
    checkCore 17 (blocks[17]?.getD []) = true ∧
    checkCore 18 (blocks[18]?.getD []) = true ∧
    checkCore 19 (blocks[19]?.getD []) = true ∧
    checkCore 20 (blocks[20]?.getD []) = true ∧
    checkCore 21 (blocks[21]?.getD []) = true ∧
    checkCore 22 (blocks[22]?.getD []) = true ∧
    checkCore 23 (blocks[23]?.getD []) = true ∧
    checkCore 24 (blocks[24]?.getD []) = true ∧
    checkCore 25 (blocks[25]?.getD []) = true ∧
    checkCore 26 (blocks[26]?.getD []) = true ∧
    checkCore 27 (blocks[27]?.getD []) = true ∧
    checkCore 28 (blocks[28]?.getD []) = true ∧
    checkCore 29 (blocks[29]?.getD []) = true ∧
    checkCore 30 (blocks[30]?.getD []) = true ∧
    checkCore 31 (blocks[31]?.getD []) = true ∧
    checkCore 32 (blocks[32]?.getD []) = true ∧
    checkCore 33 (blocks[33]?.getD []) = true ∧
    checkCore 34 (blocks[34]?.getD []) = true ∧
    checkCore 35 (blocks[35]?.getD []) = true ∧
    checkCore 36 (blocks[36]?.getD []) = true ∧
    checkCore 37 (blocks[37]?.getD []) = true ∧
    checkCore 38 (blocks[38]?.getD []) = true ∧
    checkCore 39 (blocks[39]?.getD []) = true ∧
    checkCore 40 (blocks[40]?.getD []) = true ∧
    checkCore 41 (blocks[41]?.getD []) = true ∧
    checkCore 42 (blocks[42]?.getD []) = true ∧
    checkCore 43 (blocks[43]?.getD []) = true ∧
    checkCore 44 (blocks[44]?.getD []) = true ∧
    checkCore 45 (blocks[45]?.getD []) = true ∧
    checkCore 46 (blocks[46]?.getD []) = true ∧
    checkCore 47 (blocks[47]?.getD []) = true ∧
    checkCore 48 (blocks[48]?.getD []) = true ∧
    checkCore 49 (blocks[49]?.getD []) = true ∧
    checkCore 50 (blocks[50]?.getD []) = true ∧
    checkCore 51 (blocks[51]?.getD []) = true ∧
    checkCore 52 (blocks[52]?.getD []) = true ∧
    checkCore 53 (blocks[53]?.getD []) = true ∧
    checkCore 54 (blocks[54]?.getD []) = true ∧
    checkCore 55 (blocks[55]?.getD []) = true ∧
    checkCore 56 (blocks[56]?.getD []) = true ∧
    checkCore 57 (blocks[57]?.getD []) = true ∧
    checkCore 58 (blocks[58]?.getD []) = true ∧
    checkCore 59 (blocks[59]?.getD []) = true ∧
    checkCore 60 (blocks[60]?.getD []) = true ∧
    checkCore 61 (blocks[61]?.getD []) = true ∧
    checkCore 62 (blocks[62]?.getD []) = true ∧
    checkCore 63 (blocks[63]?.getD []) = true :=
  ⟨core_0, core_1, core_2, core_3, core_4, core_5, core_6, core_7, core_8, core_9, core_10, core_11, core_12, core_13, core_14, core_15, core_16, core_17, core_18, core_19, core_20, core_21, core_22, core_23, core_24, core_25, core_26, core_27, core_28, core_29, core_30, core_31, core_32, core_33, core_34, core_35, core_36, core_37, core_38, core_39, core_40, core_41, core_42, core_43, core_44, core_45, core_46, core_47, core_48, core_49, core_50, core_51, core_52, core_53, core_54, core_55, core_56, core_57, core_58, core_59, core_60, core_61, core_62, core_63⟩
#print axioms core_checks
theorem class_0 : checkClass (rows[0]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_1 : checkClass (rows[1]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_2 : checkClass (rows[2]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_3 : checkClass (rows[3]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_4 : checkClass (rows[4]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_5 : checkClass (rows[5]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_6 : checkClass (rows[6]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_7 : checkClass (rows[7]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_8 : checkClass (rows[8]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_9 : checkClass (rows[9]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_10 : checkClass (rows[10]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_11 : checkClass (rows[11]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_12 : checkClass (rows[12]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_13 : checkClass (rows[13]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_14 : checkClass (rows[14]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_15 : checkClass (rows[15]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_16 : checkClass (rows[16]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_17 : checkClass (rows[17]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_18 : checkClass (rows[18]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_19 : checkClass (rows[19]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_20 : checkClass (rows[20]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_21 : checkClass (rows[21]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_22 : checkClass (rows[22]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_23 : checkClass (rows[23]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_24 : checkClass (rows[24]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_25 : checkClass (rows[25]?.getD (0,0,0,0,0)) = true := by decide +kernel
theorem class_26 : checkClass (rows[26]?.getD (0,0,0,0,0)) = true := by decide +kernel

theorem class_checks :
    checkClass (rows[0]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[1]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[2]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[3]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[4]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[5]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[6]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[7]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[8]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[9]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[10]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[11]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[12]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[13]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[14]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[15]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[16]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[17]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[18]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[19]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[20]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[21]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[22]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[23]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[24]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[25]?.getD (0,0,0,0,0)) = true ∧
    checkClass (rows[26]?.getD (0,0,0,0,0)) = true :=
  ⟨class_0, class_1, class_2, class_3, class_4, class_5, class_6, class_7, class_8, class_9, class_10, class_11, class_12, class_13, class_14, class_15, class_16, class_17, class_18, class_19, class_20, class_21, class_22, class_23, class_24, class_25, class_26⟩
#print axioms class_checks
#print axioms distinct_cores
#print axioms totals
#print axioms sample
#print axioms cross_terms
end Tiling.Census
