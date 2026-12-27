module

public import Erdos699.EightJointSlots
public import Erdos699.EightStrongerCross
public import Erdos699.EightStrongerEast
public import Erdos699.EightStrongerExtra
public import Erdos699.EightStrongerNext
public import Erdos699.EightStrongerPairs
public import Erdos699.EightStrongerWest
import all Erdos699.EightEarlyFlip4201Part1
import all Erdos699.EightEarlyFlip4201Part2
import all Erdos699.EightEarlyFlip4201Part3
import all Erdos699.EightEarlyFlip4201Part4
import all Erdos699.EightEarlyFlip4201Part5
import all Erdos699.EightEarlyRoad2001Part1
import all Erdos699.EightEarlyRoad2120Part1
import all Erdos699.EightJoint0134Part0
import all Erdos699.EightJoint0134Part3
import all Erdos699.EightJoint0314Part1
import all Erdos699.EightJoint7120Part1
import all Erdos699.EightProduct00121102Part0
import all Erdos699.EightProduct20112100Part1

/-!
# Position-independent estimates for 6210, entries 35 through 68
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.Legacy
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut35 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,736679,705130⟩, 1440038⟩

theorem bound35 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut35.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 736679 + min (low 9 1000000 n 7) 705130 < 1440038 :=
    Twins.estimate hn hn14 Flip4201.Part1.r18 Flip4201.Part1.numeric18 Flip4201.Part1.common18
  clear hn hn14
  simp only [cut35, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut36 : Row := ⟨⟨1,0,0,1⟩, ⟨720582,0,0,836144⟩, 1550151⟩

theorem bound36 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut36.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 720582 + min (low 9 1000000 n 7) 836144 < 1550151 :=
    Twins.estimate hn hn14 Flip4201.Part1.r22 Flip4201.Part1.numeric22 Flip4201.Part1.common22
  clear hn hn14
  simp only [cut36, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut37 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,529792,889655⟩, 1413742⟩

theorem bound37 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut37.holds (levels n) := by
  have h := Grid.StrongerNext.cut3 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut37, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut38 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,532056,877212⟩, 1407962⟩

theorem bound38 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut38.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 532056 + min (low 9 1000000 n 7) 877212 < 1407962 :=
    Twins.estimate hn hn14 Flip4201.Part2.r31 Flip4201.Part2.numeric31 Flip4201.Part2.common31
  clear hn hn14
  simp only [cut38, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut39 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,536751,872047⟩, 1406604⟩

theorem bound39 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut39.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 536751 + min (low 9 1000000 n 7) 872047 < 1406604 :=
    Twins.estimate hn hn14 Flip4201.Part3.r40 Flip4201.Part3.numeric40 Flip4201.Part3.common40
  clear hn hn14
  simp only [cut39, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut40 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,570096,849580⟩, 1413453⟩

theorem bound40 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut40.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 570096 + min (low 9 1000000 n 7) 849580 < 1413453 :=
    Twins.estimate hn hn14 Flip4201.Part3.r41 Flip4201.Part3.numeric41 Flip4201.Part3.common41
  clear hn hn14
  simp only [cut40, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut41 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,551179,856812⟩, 1406145⟩

theorem bound41 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut41.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 551179 + min (low 9 1000000 n 7) 856812 < 1406145 :=
    Twins.estimate hn hn14 Flip4201.Part4.r64 Flip4201.Part4.numeric64 Flip4201.Part4.common64
  clear hn hn14
  simp only [cut41, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut42 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,527726,882016⟩, 1408931⟩

theorem bound42 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut42.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 527726 + min (low 9 1000000 n 7) 882016 < 1408931 :=
    Twins.estimate hn hn14 Flip4201.Part5.r65 Flip4201.Part5.numeric65 Flip4201.Part5.common65
  clear hn hn14
  simp only [cut42, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut43 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,872993,599069⟩, 1471443⟩

theorem bound43 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut43.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 872993 + min (low 9 1000000 n 7) 599069 < 1471443 :=
    Twins.estimate hn hn14 Flip4201.Part5.r67 Flip4201.Part5.numeric67 Flip4201.Part5.common67
  clear hn hn14
  simp only [cut43, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut44 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,532185,881240⟩, 1411208⟩

theorem bound44 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut44.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 532185 + min (low 9 1000000 n 7) 881240 < 1411208 :=
    Twins.estimate hn hn14 Flip4201.Part5.r77 Flip4201.Part5.numeric77 Flip4201.Part5.common77
  clear hn hn14
  simp only [cut44, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut45 : Row := ⟨⟨1,0,0,1⟩, ⟨1000000,0,0,617730⟩, 1589461⟩

theorem bound45 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut45.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 1000000 + min (low 9 1000000 n 7) 617730 < 1589461 :=
    Twins.estimate hn hn14 Road2001.Part1.r12 Road2001.Part1.numeric12 Road2001.Part1.common12
  clear hn hn14
  simp only [cut45, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut46 : Row := ⟨⟨1,0,0,1⟩, ⟨735475,0,0,688246⟩, 1419343⟩

theorem bound46 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut46.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 735475 + min (low 9 1000000 n 7) 688246 < 1419343 :=
    Twins.estimate hn hn14 Road2120.Part1.r16 Road2120.Part1.numeric16 Road2120.Part1.common16
  clear hn hn14
  simp only [cut46, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut47 : Row := ⟨⟨0,1,1,0⟩, ⟨0,706387,725731,0⟩, 1429945⟩

theorem bound47 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut47.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 725731 + min (low 9 1000000 n 3) 706387 < 1429945 :=
    Twins.estimate hn hn14 Joint0134.Part0.r11 Joint0134.Part0.numeric11 Joint0134.Part0.common11
  clear hn hn14
  simp only [cut47, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut48 : Row := ⟨⟨0,1,1,0⟩, ⟨0,657769,775897,0⟩, 1431385⟩

theorem bound48 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut48.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 775897 + min (low 9 1000000 n 3) 657769 < 1431385 :=
    Twins.estimate hn hn14 Joint0134.Part0.r12 Joint0134.Part0.numeric12 Joint0134.Part0.common12
  clear hn hn14
  simp only [cut48, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut49 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,599131,790240⟩, 1385554⟩

theorem bound49 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut49.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 599131 + min (low 9 1000000 n 7) 790240 < 1385554 :=
    Twins.estimate hn hn14 Joint0134.Part3.r53 Joint0134.Part3.numeric53 Joint0134.Part3.common53
  clear hn hn14
  simp only [cut49, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut50 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,944369,570900⟩, 1508490⟩

theorem bound50 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut50.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 944369 + min (low 9 1000000 n 7) 570900 < 1508490 :=
    Twins.estimate hn hn14 Joint0314.Part1.r17 Joint0314.Part1.numeric17 Joint0314.Part1.common17
  clear hn hn14
  simp only [cut50, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut51 : Row := ⟨⟨1,1,0,0⟩, ⟨608503,1000000,0,0⟩, 1581593⟩

theorem bound51 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut51.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 1000000 + min (low 9 1000000 n 2) 608503 < 1581593 :=
    Twins.estimate hn hn14 Joint0314.Part1.r20 Joint0314.Part1.numeric20 Joint0314.Part1.common20
  clear hn hn14
  simp only [cut51, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut52 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,578493,830097⟩, 1406703⟩

theorem bound52 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut52.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 578493 + min (low 9 1000000 n 7) 830097 < 1406703 :=
    Twins.estimate hn hn14 Joint7120.Part1.r27 Joint7120.Part1.numeric27 Joint7120.Part1.common27
  clear hn hn14
  simp only [cut52, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut53 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,722367,724271⟩, 1445846⟩

theorem bound53 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut53.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 722367 + min (low 9 1000000 n 7) 724271 < 1445846 :=
    Twins.estimate hn hn14 Product00121102.Part0.r17 Product00121102.Part0.numeric17 Product00121102.Part0.common17
  clear hn hn14
  simp only [cut53, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut54 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,442207,916553⟩, 1358383⟩

theorem bound54 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut54.holds (levels n) := by
  have h := Grid.StrongerCross.cut5 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut54, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut55 : Row := ⟨⟨0,1,1,0⟩, ⟨0,715344,704511,0⟩, 1418856⟩

theorem bound55 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut55.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 704511 + min (low 9 1000000 n 3) 715344 < 1418856 :=
    Twins.estimate hn hn14 Product20112100.Part1.r27 Product20112100.Part1.numeric27 Product20112100.Part1.common27
  clear hn hn14
  simp only [cut55, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut56 : Row := ⟨⟨0,1,1,0⟩, ⟨0,860789,514707,0⟩, 1373119⟩

theorem bound56 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut56.holds (levels n) := by
  have h := Grid.StrongerCross.cut2 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut56, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut57 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,547440,860456⟩, 1405147⟩

theorem bound57 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut57.holds (levels n) := by
  have h := Grid.StrongerEast.cut0 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut57, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut58 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,458326,904132⟩, 1361470⟩

theorem bound58 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut58.holds (levels n) := by
  have h := Grid.StrongerEast.cut1 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut58, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut59 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,579143,820948⟩, 1399946⟩

theorem bound59 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut59.holds (levels n) := by
  have h := Grid.StrongerEast.cut4 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut59, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut60 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,582684,818745⟩, 1399731⟩

theorem bound60 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut60.holds (levels n) := by
  have h := Grid.StrongerEast.cut5 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut60, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut61 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,389744,942450⟩, 1330245⟩

theorem bound61 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut61.holds (levels n) := by
  have h := Grid.StrongerEast.cut7 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut61, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut62 : Row := ⟨⟨0,1,1,0⟩, ⟨0,800190,588666,0⟩, 1387479⟩

theorem bound62 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut62.holds (levels n) := by
  have h := Grid.StrongerEast.cut10 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut62, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut63 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,555307,859393⟩, 1408905⟩

theorem bound63 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut63.holds (levels n) := by
  have h := Grid.StrongerEast.cut11 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut63, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut64 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,576095,830483⟩, 1404464⟩

theorem bound64 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut64.holds (levels n) := by
  have h := Grid.StrongerEast.cut12 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut64, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut65 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,584461,812647⟩, 1395345⟩

theorem bound65 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut65.holds (levels n) := by
  have h := Grid.StrongerEast.cut13 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut65, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut66 : Row := ⟨⟨0,1,1,0⟩, ⟨0,835426,537968,0⟩, 1371288⟩

theorem bound66 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut66.holds (levels n) := by
  have h := Grid.StrongerExtra.cut1 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut66, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut67 : Row := ⟨⟨0,1,1,0⟩, ⟨0,878297,477910,0⟩, 1354430⟩

theorem bound67 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut67.holds (levels n) := by
  have h := Grid.StrongerPairs.cut0 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut67, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut68 : Row := ⟨⟨0,1,1,0⟩, ⟨0,808468,582040,0⟩, 1389529⟩

theorem bound68 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut68.holds (levels n) := by
  have h := Grid.StrongerWest.cut2 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut68, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Ord6210.Legacy
