module

public import Erdos699.EightCommonPairs
public import Erdos699.EightJointSlots
import all Erdos699.EightEarlyFlip0125Part1
import all Erdos699.EightEarlyFlip0261Part1
import all Erdos699.EightEarlyFlip0261Part2
import all Erdos699.EightEarlyFlip1206Part1
import all Erdos699.EightEarlyFlip2170Part0
import all Erdos699.EightEarlyFlip4201Part1
import all Erdos699.EightEarlyRoad2001Part1
import all Erdos699.EightJoint0134Part1
import all Erdos699.EightJoint0134Part2
import all Erdos699.EightJoint0314Part3
import all Erdos699.EightJoint7120Part0
import all Erdos699.EightProduct1012Part0
import all Erdos699.EightProduct1220Part0

/-!
# Additional two- and three-prime estimates for 0431
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.Legacy
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut0 : Row := ⟨⟨1,1,0,0⟩, ⟨946474,550046,0,0⟩, 1488767⟩

theorem bound0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut0.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 550046 + min (low 9 1000000 n 2) 946474 < 1488767 :=
    Twins.estimate hn hn14 Flip0125.Part1.r13 Flip0125.Part1.numeric13 Flip0125.Part1.common13
  clear hn hn14
  simp only [cut0, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut1 : Row := ⟨⟨1,1,0,0⟩, ⟨968322,498467,0,0⟩, 1464151⟩

theorem bound1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut1.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 498467 + min (low 9 1000000 n 2) 968322 < 1464151 :=
    Twins.estimate hn hn14 Flip0261.Part1.r19 Flip0261.Part1.numeric19 Flip0261.Part1.common19
  clear hn hn14
  simp only [cut1, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut2 : Row := ⟨⟨0,1,1,0⟩, ⟨0,812005,609433,0⟩, 1409159⟩

theorem bound2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut2.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 609433 + min (low 9 1000000 n 3) 812005 < 1409159 :=
    Twins.estimate hn hn14 Flip0261.Part2.r23 Flip0261.Part2.numeric23 Flip0261.Part2.common23
  clear hn hn14
  simp only [cut2, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut3 : Row := ⟨⟨1,1,0,0⟩, ⟨827452,705097,0,0⟩, 1525356⟩

theorem bound3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut3.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 705097 + min (low 9 1000000 n 2) 827452 < 1525356 :=
    Twins.estimate hn hn14 Flip1206.Part1.r18 Flip1206.Part1.numeric18 Flip1206.Part1.common18
  clear hn hn14
  simp only [cut3, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut4 : Row := ⟨⟨0,1,1,0⟩, ⟨0,763177,684510,0⟩, 1429241⟩

theorem bound4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut4.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 684510 + min (low 9 1000000 n 3) 763177 < 1429241 :=
    Twins.estimate hn hn14 Flip2170.Part0.r7 Flip2170.Part0.numeric7 Flip2170.Part0.common7
  clear hn hn14
  simp only [cut4, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut5 : Row := ⟨⟨0,1,1,0⟩, ⟨0,647666,779383,0⟩, 1425950⟩

theorem bound5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut5.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 779383 + min (low 9 1000000 n 3) 647666 < 1425950 :=
    Twins.estimate hn hn14 Flip4201.Part1.r15 Flip4201.Part1.numeric15 Flip4201.Part1.common15
  clear hn hn14
  simp only [cut5, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut6 : Row := ⟨⟨1,0,0,1⟩, ⟨946294,0,0,664145⟩, 1583072⟩

theorem bound6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut6.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 946294 + min (low 9 1000000 n 7) 664145 < 1583072 :=
    Twins.estimate hn hn14 Road2001.Part1.r11 Road2001.Part1.numeric11 Road2001.Part1.common11
  clear hn hn14
  simp only [cut6, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut7 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,736338,704804⟩, 1439834⟩

theorem bound7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut7.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 736338 + min (low 9 1000000 n 7) 704804 < 1439834 :=
    Twins.estimate hn hn14 Joint0134.Part1.r17 Joint0134.Part1.numeric17 Joint0134.Part1.common17
  clear hn hn14
  simp only [cut7, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut8 : Row := ⟨⟨1,1,0,0⟩, ⟨1000000,486569,0,0⟩, 1473120⟩

theorem bound8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut8.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 486569 + min (low 9 1000000 n 2) 1000000 < 1473120 :=
    Twins.estimate hn hn14 Joint0134.Part2.r38 Joint0134.Part2.numeric38 Joint0134.Part2.common38
  clear hn hn14
  simp only [cut8, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut9 : Row := ⟨⟨0,1,1,0⟩, ⟨0,637028,842011,0⟩, 1469934⟩

theorem bound9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut9.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 842011 + min (low 9 1000000 n 3) 637028 < 1469934 :=
    Twins.estimate hn hn14 Joint0314.Part3.r46 Joint0314.Part3.numeric46 Joint0314.Part3.common46
  clear hn hn14
  simp only [cut9, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut10 : Row := ⟨⟨1,1,0,0⟩, ⟨706527,746545,0,0⟩, 1417000⟩

theorem bound10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut10.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 746545 + min (low 9 1000000 n 2) 706527 < 1417000 :=
    Twins.estimate hn hn14 Joint7120.Part0.r6 Joint7120.Part0.numeric6 Joint7120.Part0.common6
  clear hn hn14
  simp only [cut10, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut11 : Row := ⟨⟨0,1,1,0⟩, ⟨0,702265,721496,0⟩, 1422947⟩

theorem bound11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut11.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 721496 + min (low 9 1000000 n 3) 702265 < 1422947 :=
    Twins.estimate hn hn14 Product1012.Part0.r10 Product1012.Part0.numeric10 Product1012.Part0.common10
  clear hn hn14
  simp only [cut11, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut12 : Row := ⟨⟨1,0,0,1⟩, ⟨950955,0,0,667417⟩, 1585944⟩

theorem bound12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut12.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 950955 + min (low 9 1000000 n 7) 667417 < 1585944 :=
    Twins.estimate hn hn14 Product1220.Part0.r9 Product1220.Part0.numeric9 Product1220.Part0.common9
  clear hn hn14
  simp only [cut12, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut13 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,407843,942384⟩, 1346246⟩

theorem bound13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut13.holds (levels n) := by
  exact CommonPairs.bound138 hn hn14

end Erdos699.Peaks.Eight.Ord0431.Legacy
