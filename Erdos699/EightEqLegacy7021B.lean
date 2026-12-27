module

public import Erdos699.EightCommonPairs
public import Erdos699.EightCuts237FifthB
public import Erdos699.EightCuts237FifthC
public import Erdos699.EightCuts237SixthA
public import Erdos699.EightCuts237SixthB
public import Erdos699.EightCuts237Third
public import Erdos699.EightEarly37
public import Erdos699.EightJointSlots
public import Erdos699.EightPair37First
public import Erdos699.EightStrongerEast
public import Erdos699.EightStrongerPairs
public import Erdos699.EightStrongerWest
import all Erdos699.EightEarlyRoad2001Part1
import all Erdos699.EightEarlyRoad2120Part2
import all Erdos699.EightFinePairRows
import all Erdos699.EightJoint7120Part1

/-!
# Additional position-independent estimates for 7021, entries 35 through 89
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021.Legacy
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut37 : Row := ⟨⟨1,0,0,1⟩, ⟨555290,0,0,944786⟩, 1498781⟩

theorem bound37 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut37.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 555290 + min (low 9 1000000 n 7) 944786 < 1498781 :=
    Twins.estimate hn hn14 Road2001.Part1.r13 Road2001.Part1.numeric13 Road2001.Part1.common13
  clear hn hn14
  simp only [cut37, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut38 : Row := ⟨⟨0,1,0,1⟩, ⟨0,874678,0,901392⟩, 1775560⟩

theorem bound38 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut38.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 901392 + min (low 9 1000000 n 3) 874678 < 1775560 :=
    Twins.estimate hn hn14 Road2120.Part2.r27 Road2120.Part2.numeric27 Road2120.Part2.common27
  clear hn hn14
  simp only [cut38, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut41 : Row := ⟨⟨0,1,1,0⟩, ⟨0,676689,755300,0⟩, 1430105⟩

theorem bound41 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut41.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 755300 + min (low 9 1000000 n 3) 676689 < 1430105 :=
    Twins.estimate hn hn14 Joint7120.Part1.r22 Joint7120.Part1.numeric22 Joint7120.Part1.common22
  clear hn hn14
  simp only [cut41, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut42 : Row := ⟨⟨0,1,1,0⟩, ⟨0,905616,448681,0⟩, 1348482⟩

theorem bound42 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut42.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 448681 + min (low 9 1000000 n 3) 905616 < 1348482 :=
    Twins.estimate hn hn14 Joint7120.Part1.r23 Joint7120.Part1.numeric23 Joint7120.Part1.common23
  clear hn hn14
  simp only [cut42, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut46 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,370248,956349⟩, 1322672⟩

theorem bound46 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut46.holds (levels n) := by
  have h := Grid.StrongerEast.cut2 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut46, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut47 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,410978,931683⟩, 1341729⟩

theorem bound47 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut47.holds (levels n) := by
  have h := Grid.StrongerEast.cut3 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut47, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut55 : Row := ⟨⟨0,1,1,0⟩, ⟨0,877745,489856,0⟩, 1364924⟩

theorem bound55 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut55.holds (levels n) := by
  have h := Grid.StrongerPairs.cut1 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut55, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut56 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,462149,901237⟩, 1361790⟩

theorem bound56 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut56.holds (levels n) := by
  have h := Grid.StrongerWest.cut7 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut56, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut57 : Row := ⟨⟨0,1,1,0⟩, ⟨0,871878,491261,0⟩, 1362608⟩

theorem bound57 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut57.holds (levels n) := by
  have h := Grid.StrongerWest.cut10 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut57, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut58 : Row := ⟨⟨0,1,0,1⟩, ⟨0,887366,0,971622⟩, 1849642⟩

theorem bound58 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut58.holds (levels n) := by
  exact Pair37.cut1_holds hn hn14

def cut62 : Row := ⟨⟨0,1,1,0⟩, ⟨0,828071,559893,0⟩, 1384637⟩

theorem bound62 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut62.holds (levels n) := by
  exact CommonPairs.bound87 hn hn14

def cut69 : Row := ⟨⟨0,1,1,0⟩, ⟨0,862458,514808,0⟩, 1373938⟩

theorem bound69 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut69.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 514808 + min (low 9 1000000 n 3) 862458 < 1373938 :=
    Twins.estimate hn hn14 FineRows.r35 FineRows.numeric35 FineRows.common35
  clear hn hn14
  simp only [cut69, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut70 : Row := ⟨⟨0,1,1,0⟩, ⟨0,854118,516047,0⟩, 1369573⟩

theorem bound70 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut70.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 516047 + min (low 9 1000000 n 3) 854118 < 1369573 :=
    Twins.estimate hn hn14 FineRows.r36 FineRows.numeric36 FineRows.common36
  clear hn hn14
  simp only [cut70, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut73 : Row := ⟨⟨0,1,1,0⟩, ⟨0,868689,502295,0⟩, 1370060⟩

theorem bound73 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut73.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 502295 + min (low 9 1000000 n 3) 868689 < 1370060 :=
    Twins.estimate hn hn14 FineRows.r40 FineRows.numeric40 FineRows.common40
  clear hn hn14
  simp only [cut73, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut75 : Row := ⟨⟨0,1,0,1⟩, ⟨0,955189,0,798785⟩, 1737646⟩

theorem bound75 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut75.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 798785 + min (low 9 1000000 n 3) 955189 < 1737646 :=
    Twins.estimate hn hn14 FineRows.r54 FineRows.numeric54 FineRows.common54
  clear hn hn14
  simp only [cut75, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut76 : Row := ⟨⟨1,1,0,1⟩, ⟨553934,887209,0,883948⟩, 2294216⟩

theorem bound76 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut76.holds (levels n) := by
  have h := Grid.StrongerFifthB.cut25 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut76, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut77 : Row := ⟨⟨1,1,0,1⟩, ⟨635737,806097,0,810370⟩, 2248914⟩

theorem bound77 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut77.holds (levels n) := by
  have h := Grid.StrongerFifthC.cut65 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut77, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut81 : Row := ⟨⟨1,1,0,1⟩, ⟨537633,856999,0,983221⟩, 2352496⟩

theorem bound81 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut81.holds (levels n) := by
  have h := Grid.StrongerSixthA.cut16 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut81, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut82 : Row := ⟨⟨1,1,0,1⟩, ⟨567822,839980,0,885600⟩, 2274185⟩

theorem bound82 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut82.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut25 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut82, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut87 : Row := ⟨⟨1,1,0,1⟩, ⟨537633,886215,0,905598⟩, 2309672⟩

theorem bound87 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut87.holds (levels n) := by
  have h := Grid.StrongerThird.cut9 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut87, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Ord7021.Legacy
