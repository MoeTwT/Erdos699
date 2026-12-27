module

public import Erdos699.EightCuts237FifthB
public import Erdos699.EightCuts237FifthD
public import Erdos699.EightJointSlots
import all Erdos699.EightEarlyFlip0261Part0
import all Erdos699.EightEarlyFlip1206Part0
import all Erdos699.EightEarlyFlip2104Part1
import all Erdos699.EightFinePairRows
import all Erdos699.EightJoint0134Part0
import all Erdos699.EightJoint0134Part1
import all Erdos699.EightJoint7120Part1
import all Erdos699.EightProduct1012Part0

/-!
# Additional two- and three-prime estimates for 0143
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.Legacy
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut0 : Row := ⟨⟨1,1,0,0⟩, ⟨569605,940419,0,0⟩, 1502135⟩

theorem bound0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut0.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 940419 + min (low 9 1000000 n 2) 569605 < 1502135 :=
    Twins.estimate hn hn14 Flip0261.Part0.r1 Flip0261.Part0.numeric1 Flip0261.Part0.common1
  clear hn hn14
  simp only [cut0, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut1 : Row := ⟨⟨0,1,1,0⟩, ⟨0,677454,756154,0⟩, 1430592⟩

theorem bound1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut1.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 756154 + min (low 9 1000000 n 3) 677454 < 1430592 :=
    Twins.estimate hn hn14 Flip1206.Part0.r8 Flip1206.Part0.numeric8 Flip1206.Part0.common8
  clear hn hn14
  simp only [cut1, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut2 : Row := ⟨⟨0,1,1,0⟩, ⟨0,631305,832762,0⟩, 1459778⟩

theorem bound2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut2.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 832762 + min (low 9 1000000 n 3) 631305 < 1459778 :=
    Twins.estimate hn hn14 Flip2104.Part1.r17 Flip2104.Part1.numeric17 Flip2104.Part1.common17
  clear hn hn14
  simp only [cut2, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut3 : Row := ⟨⟨1,1,0,0⟩, ⟨679365,828283,0,0⟩, 1497244⟩

theorem bound3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut3.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 828283 + min (low 9 1000000 n 2) 679365 < 1497244 :=
    Twins.estimate hn hn14 Joint0134.Part0.r4 Joint0134.Part0.numeric4 Joint0134.Part0.common4
  clear hn hn14
  simp only [cut3, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut4 : Row := ⟨⟨1,1,0,0⟩, ⟨576780,1000000,0,0⟩, 1551273⟩

theorem bound4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut4.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 1000000 + min (low 9 1000000 n 2) 576780 < 1551273 :=
    Twins.estimate hn hn14 Joint0134.Part1.r26 Joint0134.Part1.numeric26 Joint0134.Part1.common26
  clear hn hn14
  simp only [cut4, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut5 : Row := ⟨⟨1,1,0,0⟩, ⟨692620,853826,0,0⟩, 1514664⟩

theorem bound5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut5.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 853826 + min (low 9 1000000 n 2) 692620 < 1514664 :=
    Twins.estimate hn hn14 Joint0134.Part1.r29 Joint0134.Part1.numeric29 Joint0134.Part1.common29
  clear hn hn14
  simp only [cut5, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut6 : Row := ⟨⟨0,1,1,0⟩, ⟨0,929699,427289,0⟩, 1346448⟩

theorem bound6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut6.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 427289 + min (low 9 1000000 n 3) 929699 < 1346448 :=
    Twins.estimate hn hn14 Joint7120.Part1.r24 Joint7120.Part1.numeric24 Joint7120.Part1.common24
  clear hn hn14
  simp only [cut6, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut7 : Row := ⟨⟨1,1,0,0⟩, ⟨630620,888453,0,0⟩, 1517460⟩

theorem bound7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut7.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 888453 + min (low 9 1000000 n 2) 630620 < 1517460 :=
    Twins.estimate hn hn14 Product1012.Part0.r12 Product1012.Part0.numeric12 Product1012.Part0.common12
  clear hn hn14
  simp only [cut7, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut8 : Row := ⟨⟨0,1,1,0⟩, ⟨0,909562,428298,0⟩, 1336116⟩

theorem bound8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut8.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 428298 + min (low 9 1000000 n 3) 909562 < 1336116 :=
    Twins.estimate hn hn14 FineRows.r32 FineRows.numeric32 FineRows.common32
  clear hn hn14
  simp only [cut8, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut9 : Row := ⟨⟨1,1,0,1⟩, ⟨526699,871903,0,969328⟩, 2348577⟩

theorem bound9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut9.holds (levels n) := by
  have h := Grid.StrongerFifthB.cut46 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut9, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut10 : Row := ⟨⟨1,1,0,1⟩, ⟨610286,906482,0,783220⟩, 2283302⟩

theorem bound10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut10.holds (levels n) := by
  have h := Grid.StrongerFifthD.cut77 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut10, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Ord0143.Legacy
