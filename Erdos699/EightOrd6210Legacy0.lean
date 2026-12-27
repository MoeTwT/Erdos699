module

public import Erdos699.EightJointSlots
public import Erdos699.EightStrongerCross
public import Erdos699.EightStrongerEnd
public import Erdos699.EightStrongerNext
public import Erdos699.EightStrongerWest
import all Erdos699.EightEarlyFlip0125Part1
import all Erdos699.EightEarlyFlip0125Part2
import all Erdos699.EightEarlyFlip0261Part0
import all Erdos699.EightEarlyFlip0261Part1
import all Erdos699.EightEarlyFlip0261Part2
import all Erdos699.EightEarlyFlip0261Part3
import all Erdos699.EightEarlyFlip1026Part0
import all Erdos699.EightEarlyFlip1026Part1
import all Erdos699.EightEarlyFlip1206Part0
import all Erdos699.EightEarlyFlip1206Part2
import all Erdos699.EightEarlyFlip2104Part0
import all Erdos699.EightEarlyFlip2104Part2
import all Erdos699.EightEarlyFlip2104Part4
import all Erdos699.EightEarlyFlip2160Part1
import all Erdos699.EightEarlyFlip2160Part2
import all Erdos699.EightEarlyFlip2170Part0
import all Erdos699.EightEarlyFlip2170Part1
import all Erdos699.EightEarlyFlip4201Part0
import all Erdos699.EightEarlyFlip4201Part1

/-!
# Position-independent estimates for 6210, entries 0 through 34
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.Legacy
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut0 : Row := ⟨⟨1,1,0,0⟩, ⟨707326,747391,0,0⟩, 1417473⟩

theorem bound0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut0.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 747391 + min (low 9 1000000 n 2) 707326 < 1417473 :=
    Twins.estimate hn hn14 Flip0125.Part1.r11 Flip0125.Part1.numeric11 Flip0125.Part1.common11
  clear hn hn14
  simp only [cut0, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut1 : Row := ⟨⟨1,0,0,1⟩, ⟨735149,0,0,884496⟩, 1584931⟩

theorem bound1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut1.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 735149 + min (low 9 1000000 n 7) 884496 < 1584931 :=
    Twins.estimate hn hn14 Flip0125.Part1.r15 Flip0125.Part1.numeric15 Flip0125.Part1.common15
  clear hn hn14
  simp only [cut1, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut2 : Row := ⟨⟨1,0,0,1⟩, ⟨750184,0,0,702011⟩, 1427730⟩

theorem bound2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut2.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 750184 + min (low 9 1000000 n 7) 702011 < 1427730 :=
    Twins.estimate hn hn14 Flip0125.Part1.r16 Flip0125.Part1.numeric16 Flip0125.Part1.common16
  clear hn hn14
  simp only [cut2, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut3 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,632300,764490⟩, 1381665⟩

theorem bound3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut3.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 632300 + min (low 9 1000000 n 7) 764490 < 1381665 :=
    Twins.estimate hn hn14 Flip0125.Part2.r20 Flip0125.Part2.numeric20 Flip0125.Part2.common20
  clear hn hn14
  simp only [cut3, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut4 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,794126,680831⟩, 1468238⟩

theorem bound4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut4.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 794126 + min (low 9 1000000 n 7) 680831 < 1468238 :=
    Twins.estimate hn hn14 Flip0125.Part2.r25 Flip0125.Part2.numeric25 Flip0125.Part2.common25
  clear hn hn14
  simp only [cut4, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut5 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,845624,645734⟩, 1473268⟩

theorem bound5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut5.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 845624 + min (low 9 1000000 n 7) 645734 < 1473268 :=
    Twins.estimate hn hn14 Flip0125.Part2.r26 Flip0125.Part2.numeric26 Flip0125.Part2.common26
  clear hn hn14
  simp only [cut5, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut6 : Row := ⟨⟨0,1,1,0⟩, ⟨0,703212,722469,0⟩, 1423518⟩

theorem bound6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut6.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 722469 + min (low 9 1000000 n 3) 703212 < 1423518 :=
    Twins.estimate hn hn14 Flip0261.Part0.r7 Flip0261.Part0.numeric7 Flip0261.Part0.common7
  clear hn hn14
  simp only [cut6, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut7 : Row := ⟨⟨0,1,1,0⟩, ⟨0,749392,627337,0⟩, 1376104⟩

theorem bound7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut7.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 627337 + min (low 9 1000000 n 3) 749392 < 1376104 :=
    Twins.estimate hn hn14 Flip0261.Part0.r8 Flip0261.Part0.numeric8 Flip0261.Part0.common8
  clear hn hn14
  simp only [cut7, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut8 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,699137,734441⟩, 1432670⟩

theorem bound8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut8.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 699137 + min (low 9 1000000 n 7) 734441 < 1432670 :=
    Twins.estimate hn hn14 Flip0261.Part1.r12 Flip0261.Part1.numeric12 Flip0261.Part1.common12
  clear hn hn14
  simp only [cut8, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut9 : Row := ⟨⟨1,1,0,0⟩, ⟨633805,870616,0,0⟩, 1504172⟩

theorem bound9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut9.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 870616 + min (low 9 1000000 n 2) 633805 < 1504172 :=
    Twins.estimate hn hn14 Flip0261.Part1.r20 Flip0261.Part1.numeric20 Flip0261.Part1.common20
  clear hn hn14
  simp only [cut9, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut10 : Row := ⟨⟨0,1,1,0⟩, ⟨0,820744,560871,0⟩, 1380989⟩

theorem bound10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut10.holds (levels n) := by
  have h := Grid.StrongerEnd.cut0 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut10, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut11 : Row := ⟨⟨0,1,1,0⟩, ⟨0,828470,539416,0⟩, 1366850⟩

theorem bound11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut11.holds (levels n) := by
  have h := Grid.StrongerNext.cut1 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut11, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut12 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,394807,979816⟩, 1351911⟩

theorem bound12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut12.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 394807 + min (low 9 1000000 n 7) 979816 < 1351911 :=
    Twins.estimate hn hn14 Flip0261.Part2.r28 Flip0261.Part2.numeric28 Flip0261.Part2.common28
  clear hn hn14
  simp only [cut12, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut13 : Row := ⟨⟨0,1,1,0⟩, ⟨0,578714,937660,0⟩, 1493621⟩

theorem bound13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut13.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 937660 + min (low 9 1000000 n 3) 578714 < 1493621 :=
    Twins.estimate hn hn14 Flip0261.Part2.r32 Flip0261.Part2.numeric32 Flip0261.Part2.common32
  clear hn hn14
  simp only [cut13, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut14 : Row := ⟨⟨0,1,1,0⟩, ⟨0,812620,578734,0⟩, 1388742⟩

theorem bound14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut14.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 578734 + min (low 9 1000000 n 3) 812620 < 1388742 :=
    Twins.estimate hn hn14 Flip0261.Part3.r33 Flip0261.Part3.numeric33 Flip0261.Part3.common33
  clear hn hn14
  simp only [cut14, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut15 : Row := ⟨⟨0,1,1,0⟩, ⟨0,870789,517328,0⟩, 1382238⟩

theorem bound15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut15.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 517328 + min (low 9 1000000 n 3) 870789 < 1382238 :=
    Twins.estimate hn hn14 Flip1026.Part0.r1 Flip1026.Part0.numeric1 Flip1026.Part0.common1
  clear hn hn14
  simp only [cut15, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut16 : Row := ⟨⟨1,1,0,0⟩, ⟨837841,680998,0,0⟩, 1515589⟩

theorem bound16 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut16.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 680998 + min (low 9 1000000 n 2) 837841 < 1515589 :=
    Twins.estimate hn hn14 Flip1026.Part0.r8 Flip1026.Part0.numeric8 Flip1026.Part0.common8
  clear hn hn14
  simp only [cut16, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut17 : Row := ⟨⟨0,1,1,0⟩, ⟨0,801914,585606,0⟩, 1386747⟩

theorem bound17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut17.holds (levels n) := by
  have h := Grid.StrongerWest.cut6 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut17, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut18 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,794291,693584⟩, 1474433⟩

theorem bound18 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut18.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 794291 + min (low 9 1000000 n 7) 693584 < 1474433 :=
    Twins.estimate hn hn14 Flip1026.Part1.r17 Flip1026.Part1.numeric17 Flip1026.Part1.common17
  clear hn hn14
  simp only [cut18, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut19 : Row := ⟨⟨0,1,1,0⟩, ⟨0,701721,748973,0⟩, 1438082⟩

theorem bound19 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut19.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 748973 + min (low 9 1000000 n 3) 701721 < 1438082 :=
    Twins.estimate hn hn14 Flip1026.Part1.r18 Flip1026.Part1.numeric18 Flip1026.Part1.common18
  clear hn hn14
  simp only [cut19, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut20 : Row := ⟨⟨0,1,1,0⟩, ⟨0,743658,689237,0⟩, 1426378⟩

theorem bound20 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut20.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 689237 + min (low 9 1000000 n 3) 743658 < 1426378 :=
    Twins.estimate hn hn14 Flip1206.Part0.r7 Flip1206.Part0.numeric7 Flip1206.Part0.common7
  clear hn hn14
  simp only [cut20, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut21 : Row := ⟨⟨0,1,1,0⟩, ⟨0,596236,866902,0⟩, 1458009⟩

theorem bound21 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut21.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 866902 + min (low 9 1000000 n 3) 596236 < 1458009 :=
    Twins.estimate hn hn14 Flip1206.Part2.r27 Flip1206.Part2.numeric27 Flip1206.Part2.common27
  clear hn hn14
  simp only [cut21, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut22 : Row := ⟨⟨0,1,1,0⟩, ⟨0,894874,492845,0⟩, 1377002⟩

theorem bound22 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut22.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 492845 + min (low 9 1000000 n 3) 894874 < 1377002 :=
    Twins.estimate hn hn14 Flip2104.Part0.r1 Flip2104.Part0.numeric1 Flip2104.Part0.common1
  clear hn hn14
  simp only [cut22, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut23 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,560437,850943⟩, 1408425⟩

theorem bound23 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut23.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 560437 + min (low 9 1000000 n 7) 850943 < 1408425 :=
    Twins.estimate hn hn14 Flip2104.Part2.r34 Flip2104.Part2.numeric34 Flip2104.Part2.common34
  clear hn hn14
  simp only [cut23, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut24 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,842787,603841⟩, 1446265⟩

theorem bound24 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut24.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 842787 + min (low 9 1000000 n 7) 603841 < 1446265 :=
    Twins.estimate hn hn14 Flip2104.Part4.r56 Flip2104.Part4.numeric56 Flip2104.Part4.common56
  clear hn hn14
  simp only [cut24, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut25 : Row := ⟨⟨0,1,0,1⟩, ⟨0,885284,0,909471⟩, 1789738⟩

theorem bound25 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut25.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 909471 + min (low 9 1000000 n 3) 885284 < 1789738 :=
    Twins.estimate hn hn14 Flip2160.Part1.r17 Flip2160.Part1.numeric17 Flip2160.Part1.common17
  clear hn hn14
  simp only [cut25, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut26 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,626040,756921⟩, 1377885⟩

theorem bound26 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut26.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 626040 + min (low 9 1000000 n 7) 756921 < 1377885 :=
    Twins.estimate hn hn14 Flip2160.Part2.r22 Flip2160.Part2.numeric22 Flip2160.Part2.common22
  clear hn hn14
  simp only [cut26, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut27 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,770066,698293⟩, 1458014⟩

theorem bound27 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut27.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 770066 + min (low 9 1000000 n 7) 698293 < 1458014 :=
    Twins.estimate hn hn14 Flip2160.Part2.r23 Flip2160.Part2.numeric23 Flip2160.Part2.common23
  clear hn hn14
  simp only [cut27, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut28 : Row := ⟨⟨0,1,1,0⟩, ⟨0,662514,779919,0⟩, 1433770⟩

theorem bound28 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut28.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 779919 + min (low 9 1000000 n 3) 662514 < 1433770 :=
    Twins.estimate hn hn14 Flip2160.Part2.r29 Flip2160.Part2.numeric29 Flip2160.Part2.common29
  clear hn hn14
  simp only [cut28, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut29 : Row := ⟨⟨1,1,0,0⟩, ⟨674406,712606,0,0⟩, 1384828⟩

theorem bound29 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut29.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 712606 + min (low 9 1000000 n 2) 674406 < 1384828 :=
    Twins.estimate hn hn14 Flip2170.Part0.r2 Flip2170.Part0.numeric2 Flip2170.Part0.common2
  clear hn hn14
  simp only [cut29, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut30 : Row := ⟨⟨1,0,0,1⟩, ⟨965220,0,0,677428⟩, 1594734⟩

theorem bound30 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut30.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 965220 + min (low 9 1000000 n 7) 677428 < 1594734 :=
    Twins.estimate hn hn14 Flip2170.Part0.r6 Flip2170.Part0.numeric6 Flip2170.Part0.common6
  clear hn hn14
  simp only [cut30, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut31 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,419963,934282⟩, 1351123⟩

theorem bound31 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut31.holds (levels n) := by
  have h := Grid.StrongerCross.cut6 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn hn14
  simp only [cut31, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut32 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,556116,871602⟩, 1416278⟩

theorem bound32 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut32.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 556116 + min (low 9 1000000 n 7) 871602 < 1416278 :=
    Twins.estimate hn hn14 Flip2170.Part1.r14 Flip2170.Part1.numeric14 Flip2170.Part1.common14
  clear hn hn14
  simp only [cut32, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut33 : Row := ⟨⟨0,1,1,0⟩, ⟨0,851542,534637,0⟩, 1377506⟩

theorem bound33 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut33.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 534637 + min (low 9 1000000 n 3) 851542 < 1377506 :=
    Twins.estimate hn hn14 Flip4201.Part0.r2 Flip4201.Part0.numeric2 Flip4201.Part0.common2
  clear hn hn14
  simp only [cut33, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut34 : Row := ⟨⟨0,1,1,0⟩, ⟨0,598881,852278,0⟩, 1451119⟩

theorem bound34 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut34.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 852278 + min (low 9 1000000 n 3) 598881 < 1451119 :=
    Twins.estimate hn hn14 Flip4201.Part1.r13 Flip4201.Part1.numeric13 Flip4201.Part1.common13
  clear hn hn14
  simp only [cut34, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Ord6210.Legacy
