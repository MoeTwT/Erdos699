module

public import Erdos699.EightJointSlots
import all Erdos699.EightEarlyFlip0125Part0
import all Erdos699.EightEarlyFlip0261Part0
import all Erdos699.EightEarlyFlip0261Part1
import all Erdos699.EightEarlyFlip1026Part1
import all Erdos699.EightEarlyFlip1206Part1
import all Erdos699.EightEarlyFlip1206Part2
import all Erdos699.EightEarlyFlip2104Part2
import all Erdos699.EightEarlyFlip2160Part0

/-!
# Additional position-independent estimates for 7021, entries 0 through 34
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021.Legacy
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut0 : Row := ⟨⟨1,0,0,1⟩, ⟨630422,0,0,884909⟩, 1513502⟩

theorem bound0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut0.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 884909 + min (low 9 1000000 n 2) 630422 < 1513502 :=
    Twins.estimate hn hn14 Flip0125.Part0.r1 Flip0125.Part0.numeric1 Flip0125.Part0.common1
  clear hn hn14
  simp only [cut0, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut6 : Row := ⟨⟨1,1,0,0⟩, ⟨673417,711560,0,0⟩, 1384263⟩

theorem bound6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut6.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 711560 + min (low 9 1000000 n 2) 673417 < 1384263 :=
    Twins.estimate hn hn14 Flip0261.Part0.r0 Flip0261.Part0.numeric0 Flip0261.Part0.common0
  clear hn hn14
  simp only [cut6, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut8 : Row := ⟨⟨0,1,1,0⟩, ⟨0,678375,757182,0⟩, 1431177⟩

theorem bound8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut8.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 757182 + min (low 9 1000000 n 3) 678375 < 1431177 :=
    Twins.estimate hn hn14 Flip0261.Part0.r9 Flip0261.Part0.numeric9 Flip0261.Part0.common9
  clear hn hn14
  simp only [cut8, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut9 : Row := ⟨⟨1,1,0,0⟩, ⟨667753,874914,0,0⟩, 1523197⟩

theorem bound9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut9.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 874914 + min (low 9 1000000 n 2) 667753 < 1523197 :=
    Twins.estimate hn hn14 Flip0261.Part1.r14 Flip0261.Part1.numeric14 Flip0261.Part1.common14
  clear hn hn14
  simp only [cut9, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut14 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,593338,827749⟩, 1409777⟩

theorem bound14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut14.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 593338 + min (low 9 1000000 n 7) 827749 < 1409777 :=
    Twins.estimate hn hn14 Flip1026.Part1.r15 Flip1026.Part1.numeric15 Flip1026.Part1.common15
  clear hn hn14
  simp only [cut14, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut17 : Row := ⟨⟨1,1,0,0⟩, ⟨836633,697911,0,0⟩, 1524740⟩

theorem bound17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut17.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 697911 + min (low 9 1000000 n 2) 836633 < 1524740 :=
    Twins.estimate hn hn14 Flip1206.Part1.r19 Flip1206.Part1.numeric19 Flip1206.Part1.common19
  clear hn hn14
  simp only [cut17, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut18 : Row := ⟨⟨1,0,0,1⟩, ⟨632061,0,0,999386⟩, 1589138⟩

theorem bound18 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut18.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 632061 + min (low 9 1000000 n 7) 999386 < 1589138 :=
    Twins.estimate hn hn14 Flip1206.Part2.r25 Flip1206.Part2.numeric25 Flip1206.Part2.common25
  clear hn hn14
  simp only [cut18, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut20 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,541731,873315⟩, 1410639⟩

theorem bound20 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut20.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 541731 + min (low 9 1000000 n 7) 873315 < 1410639 :=
    Twins.estimate hn hn14 Flip2104.Part2.r26 Flip2104.Part2.numeric26 Flip2104.Part2.common26
  clear hn hn14
  simp only [cut20, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut23 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,412755,948189⟩, 1352553⟩

theorem bound23 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut23.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 412755 + min (low 9 1000000 n 7) 948189 < 1352553 :=
    Twins.estimate hn hn14 Flip2160.Part0.r2 Flip2160.Part0.numeric2 Flip2160.Part0.common2
  clear hn hn14
  simp only [cut23, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Ord7021.Legacy
