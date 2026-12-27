module

public import Erdos699.EightCuts237SixthB
public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightJointSlots
public import Erdos699.EightStrongerCross
public import Erdos699.EightStrongerWest
import all Erdos699.EightEarlyFlip0125Part0
import all Erdos699.EightEarlyFlip0125Part1
import all Erdos699.EightEarlyFlip0261Part1
import all Erdos699.EightEarlyFlip1026Part0
import all Erdos699.EightEarlyFlip1206Part0
import all Erdos699.EightEarlyFlip1206Part1
import all Erdos699.EightEarlyFlip4201Part2
import all Erdos699.EightEarlyRoad2001Part0
import all Erdos699.EightJoint0134Part2
import all Erdos699.EightJoint0314Part1
import all Erdos699.EightProduct1220Part0

/-!
# Additional position-independent estimates for 1340, entries 0 through 102
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.Legacy
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut7 : Row := ⟨⟨1,0,1,0⟩, ⟨827613,0,699957,0⟩, 1527570⟩

theorem bound7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut7.holds (levels n) := by
  have h := Grid.edge hn hn14 (p:=2) (q:=5) (u:=827612) (v:=699956)
    (by decide) (by decide) (by decide +kernel)
  clear hn hn14
  simp only [cut7, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut8 : Row := ⟨⟨1,0,1,0⟩, ⟨805113,0,713066,0⟩, 1518179⟩

theorem bound8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut8.holds (levels n) := by
  have h := Grid.edge hn hn14 (p:=2) (q:=5) (u:=805112) (v:=713065)
    (by decide) (by decide) (by decide +kernel)
  clear hn hn14
  simp only [cut8, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut9 : Row := ⟨⟨1,0,1,0⟩, ⟨923111,0,631460,0⟩, 1554571⟩

theorem bound9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut9.holds (levels n) := by
  have h := Grid.edge hn hn14 (p:=2) (q:=5) (u:=923110) (v:=631459)
    (by decide) (by decide) (by decide +kernel)
  clear hn hn14
  simp only [cut9, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut23 : Row := ⟨⟨1,1,0,1⟩, ⟨592333,751062,0,860791⟩, 2202337⟩

theorem bound23 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut23.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut33 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut23, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut26 : Row := ⟨⟨1,1,0,1⟩, ⟨605295,767497,0,849640⟩, 2219521⟩

theorem bound26 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut26.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut40 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut26, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut35 : Row := ⟨⟨0,1,1,0⟩, ⟨0,873646,487569,0⟩, 1360827⟩

theorem bound35 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut35.holds (levels n) := by
  have h := Grid.StrongerCross.cut0 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut35, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut49 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,579716,837201⟩, 1411521⟩

theorem bound49 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut49.holds (levels n) := by
  have h := Grid.StrongerWest.cut4 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut49, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut50 : Row := ⟨⟨1,0,0,1⟩, ⟨857456,0,0,687766⟩, 1528811⟩

theorem bound50 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut50.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 857456 + min (low 9 1000000 n 7) 687766 < 1528811 :=
    Twins.estimate hn hn14 Flip0125.Part0.r0 Flip0125.Part0.numeric0 Flip0125.Part0.common0
  clear hn hn14
  simp only [cut50, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut53 : Row := ⟨⟨1,1,0,0⟩, ⟨886858,593491,0,0⟩, 1478945⟩

theorem bound53 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut53.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 593491 + min (low 9 1000000 n 2) 886858 < 1478945 :=
    Twins.estimate hn hn14 Flip0125.Part1.r12 Flip0125.Part1.numeric12 Flip0125.Part1.common12
  clear hn hn14
  simp only [cut53, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut55 : Row := ⟨⟨1,0,0,1⟩, ⟨878363,0,0,662870⟩, 1537794⟩

theorem bound55 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut55.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 878363 + min (low 9 1000000 n 7) 662870 < 1537794 :=
    Twins.estimate hn hn14 Flip0125.Part1.r17 Flip0125.Part1.numeric17 Flip0125.Part1.common17
  clear hn hn14
  simp only [cut55, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut56 : Row := ⟨⟨1,0,0,1⟩, ⟨919699,0,0,681340⟩, 1570704⟩

theorem bound56 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut56.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 919699 + min (low 9 1000000 n 7) 681340 < 1570704 :=
    Twins.estimate hn hn14 Flip0125.Part1.r18 Flip0125.Part1.numeric18 Flip0125.Part1.common18
  clear hn hn14
  simp only [cut56, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut57 : Row := ⟨⟨1,0,0,1⟩, ⟨928096,0,0,651373⟩, 1571859⟩

theorem bound57 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut57.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 928096 + min (low 9 1000000 n 7) 651373 < 1571859 :=
    Twins.estimate hn hn14 Flip0125.Part1.r19 Flip0125.Part1.numeric19 Flip0125.Part1.common19
  clear hn hn14
  simp only [cut57, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut62 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,722032,723936⟩, 1445639⟩

theorem bound62 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut62.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 722032 + min (low 9 1000000 n 7) 723936 < 1445639 :=
    Twins.estimate hn hn14 Flip0261.Part1.r11 Flip0261.Part1.numeric11 Flip0261.Part1.common11
  clear hn hn14
  simp only [cut62, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut65 : Row := ⟨⟨1,1,0,0⟩, ⟨842031,684403,0,0⟩, 1518167⟩

theorem bound65 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut65.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 684403 + min (low 9 1000000 n 2) 842031 < 1518167 :=
    Twins.estimate hn hn14 Flip0261.Part1.r16 Flip0261.Part1.numeric16 Flip0261.Part1.common16
  clear hn hn14
  simp only [cut65, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut69 : Row := ⟨⟨0,1,1,0⟩, ⟨0,751192,628844,0⟩, 1377008⟩

theorem bound69 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut69.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 628844 + min (low 9 1000000 n 3) 751192 < 1377008 :=
    Twins.estimate hn hn14 Flip1026.Part0.r2 Flip1026.Part0.numeric2 Flip1026.Part0.common2
  clear hn hn14
  simp only [cut69, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut72 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,818809,651309⟩, 1463831⟩

theorem bound72 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut72.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 818809 + min (low 9 1000000 n 7) 651309 < 1463831 :=
    Twins.estimate hn hn14 Flip1206.Part0.r1 Flip1206.Part0.numeric1 Flip1206.Part0.common1
  clear hn hn14
  simp only [cut72, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut73 : Row := ⟨⟨0,1,1,0⟩, ⟨0,618097,834559,0⟩, 1451912⟩

theorem bound73 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut73.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 834559 + min (low 9 1000000 n 3) 618097 < 1451912 :=
    Twins.estimate hn hn14 Flip1206.Part1.r12 Flip1206.Part1.numeric12 Flip1206.Part1.common12
  clear hn hn14
  simp only [cut73, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut85 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,594769,818300⟩, 1403400⟩

theorem bound85 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut85.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 594769 + min (low 9 1000000 n 7) 818300 < 1403400 :=
    Twins.estimate hn hn14 Flip4201.Part2.r33 Flip4201.Part2.numeric33 Flip4201.Part2.common33
  clear hn hn14
  simp only [cut85, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut92 : Row := ⟨⟨1,0,0,1⟩, ⟨629378,0,0,883443⟩, 1512652⟩

theorem bound92 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut92.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 883443 + min (low 9 1000000 n 2) 629378 < 1512652 :=
    Twins.estimate hn hn14 Road2001.Part0.r3 Road2001.Part0.numeric3 Road2001.Part0.common3
  clear hn hn14
  simp only [cut92, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut96 : Row := ⟨⟨1,1,0,0⟩, ⟨839864,715673,0,0⟩, 1533237⟩

theorem bound96 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut96.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 715673 + min (low 9 1000000 n 2) 839864 < 1533237 :=
    Twins.estimate hn hn14 Joint0134.Part2.r31 Joint0134.Part2.numeric31 Joint0134.Part2.common31
  clear hn hn14
  simp only [cut96, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut97 : Row := ⟨⟨1,1,0,0⟩, ⟨856485,678748,0,0⟩, 1530342⟩

theorem bound97 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut97.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 678748 + min (low 9 1000000 n 2) 856485 < 1530342 :=
    Twins.estimate hn hn14 Joint0134.Part2.r34 Joint0134.Part2.numeric34 Joint0134.Part2.common34
  clear hn hn14
  simp only [cut97, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut99 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,843933,621093⟩, 1459284⟩

theorem bound99 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut99.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 843933 + min (low 9 1000000 n 7) 621093 < 1459284 :=
    Twins.estimate hn hn14 Joint0314.Part1.r18 Joint0314.Part1.numeric18 Joint0314.Part1.common18
  clear hn hn14
  simp only [cut99, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut102 : Row := ⟨⟨1,0,0,1⟩, ⟨1000000,0,0,633174⟩, 1604198⟩

theorem bound102 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut102.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 1000000 + min (low 9 1000000 n 7) 633174 < 1604198 :=
    Twins.estimate hn hn14 Product1220.Part0.r10 Product1220.Part0.numeric10 Product1220.Part0.common10
  clear hn hn14
  simp only [cut102, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Ord1340.Legacy
