module

public import Erdos699.EightCommonPairs
public import Erdos699.EightCuts237FifthC
public import Erdos699.EightCuts237Third
public import Erdos699.EightJointSlots
public import Erdos699.EightStrongerWest
import all Erdos699.EightEarlyFlip0261Part1
import all Erdos699.EightEarlyFlip4201Part0
import all Erdos699.EightEarlyFlip4201Part2
import all Erdos699.EightFinePairRows
import all Erdos699.EightJoint0314Part1
import all Erdos699.EightJoint7120Part0
import all Erdos699.EightProduct1002Part0
import all Erdos699.EightProduct2010Part1
import all Erdos699.EightProduct2021Part0

/-!
# Additional two- and three-prime estimates for 0341
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.Legacy
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut0 : Row := ⟨⟨1,1,0,0⟩, ⟨941765,547309,0,0⟩, 1486335⟩

theorem bound0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut0.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 547309 + min (low 9 1000000 n 2) 941765 < 1486335 :=
    Twins.estimate hn hn14 Flip0261.Part1.r18 Flip0261.Part1.numeric18 Flip0261.Part1.common18
  clear hn hn14
  simp only [cut0, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut1 : Row := ⟨⟨0,1,1,0⟩, ⟨0,740326,686149,0⟩, 1419987⟩

theorem bound1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut1.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 686149 + min (low 9 1000000 n 3) 740326 < 1419987 :=
    Twins.estimate hn hn14 Flip4201.Part0.r10 Flip4201.Part0.numeric10 Flip4201.Part0.common10
  clear hn hn14
  simp only [cut1, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut2 : Row := ⟨⟨1,0,0,1⟩, ⟨702738,0,0,866123⟩, 1565568⟩

theorem bound2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut2.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 702738 + min (low 9 1000000 n 7) 866123 < 1565568 :=
    Twins.estimate hn hn14 Flip4201.Part2.r38 Flip4201.Part2.numeric38 Flip4201.Part2.common38
  clear hn hn14
  simp only [cut2, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut3 : Row := ⟨⟨1,1,0,0⟩, ⟨978005,503452,0,0⟩, 1468793⟩

theorem bound3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut3.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 503452 + min (low 9 1000000 n 2) 978005 < 1468793 :=
    Twins.estimate hn hn14 Joint0314.Part1.r28 Joint0314.Part1.numeric28 Joint0314.Part1.common28
  clear hn hn14
  simp only [cut3, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut4 : Row := ⟨⟨1,1,0,0⟩, ⟨687060,837665,0,0⟩, 1502876⟩

theorem bound4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut4.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 837665 + min (low 9 1000000 n 2) 687060 < 1502876 :=
    Twins.estimate hn hn14 Joint7120.Part0.r9 Joint7120.Part0.numeric9 Joint7120.Part0.common9
  clear hn hn14
  simp only [cut4, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut5 : Row := ⟨⟨1,0,0,1⟩, ⟨617467,0,0,905246⟩, 1521756⟩

theorem bound5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut5.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 617467 + min (low 9 1000000 n 7) 905246 < 1521756 :=
    Twins.estimate hn hn14 Product1002.Part0.r13 Product1002.Part0.numeric13 Product1002.Part0.common13
  clear hn hn14
  simp only [cut5, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut6 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,814735,648069⟩, 1461523⟩

theorem bound6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut6.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 814735 + min (low 9 1000000 n 7) 648069 < 1461523 :=
    Twins.estimate hn hn14 Product2010.Part1.r23 Product2010.Part1.numeric23 Product2010.Part1.common23
  clear hn hn14
  simp only [cut6, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut7 : Row := ⟨⟨1,1,0,0⟩, ⟨647374,866454,0,0⟩, 1511652⟩

theorem bound7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut7.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 866454 + min (low 9 1000000 n 2) 647374 < 1511652 :=
    Twins.estimate hn hn14 Product2021.Part0.r6 Product2021.Part0.numeric6 Product2021.Part0.common6
  clear hn hn14
  simp only [cut7, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut8 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,443682,910321⟩, 1353887⟩

theorem bound8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut8.holds (levels n) := by
  have h := Grid.StrongerWest.cut5 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut8, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut9 : Row := ⟨⟨1,1,0,0⟩, ⟨628775,915382,0,0⟩, 1538717⟩

theorem bound9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut9.holds (levels n) := by
  exact CommonPairs.bound37 hn hn14

def cut10 : Row := ⟨⟨0,1,1,0⟩, ⟨0,883670,471485,0⟩, 1353724⟩

theorem bound10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut10.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 471485 + min (low 9 1000000 n 3) 883670 < 1353724 :=
    Twins.estimate hn hn14 FineRows.r20 FineRows.numeric20 FineRows.common20
  clear hn hn14
  simp only [cut10, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut11 : Row := ⟨⟨0,1,1,0⟩, ⟨0,886472,464560,0⟩, 1350889⟩

theorem bound11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut11.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 464560 + min (low 9 1000000 n 3) 886472 < 1350889 :=
    Twins.estimate hn hn14 FineRows.r33 FineRows.numeric33 FineRows.common33
  clear hn hn14
  simp only [cut11, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut12 : Row := ⟨⟨0,1,0,1⟩, ⟨0,912221,0,812499⟩, 1723995⟩

theorem bound12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut12.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 812499 + min (low 9 1000000 n 3) 912221 < 1723995 :=
    Twins.estimate hn hn14 FineRows.r49 FineRows.numeric49 FineRows.common49
  clear hn hn14
  simp only [cut12, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut13 : Row := ⟨⟨1,1,0,1⟩, ⟨591646,750191,0,859793⟩, 2200943⟩

theorem bound13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut13.holds (levels n) := by
  have h := Grid.StrongerFifthC.cut69 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut13, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut14 : Row := ⟨⟨1,1,0,1⟩, ⟨567374,899269,0,902601⟩, 2319399⟩

theorem bound14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut14.holds (levels n) := by
  have h := Grid.StrongerThird.cut15 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut14, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Ord0341.Legacy
