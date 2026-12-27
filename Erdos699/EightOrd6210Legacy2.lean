module

public import Erdos699.EightCommonPairs
public import Erdos699.EightCuts237FifthA
public import Erdos699.EightCuts237FifthB
public import Erdos699.EightCuts237FifthC
public import Erdos699.EightEarly37
public import Erdos699.EightJointSlots
public import Erdos699.EightPair37First
import all Erdos699.EightFinePairRows

/-!
# Position-independent estimates for 6210, entries 69 through 96
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.Legacy
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut69 : Row := ⟨⟨0,1,0,1⟩, ⟨0,1000000,0,711571⟩, 1683970⟩

theorem bound69 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut69.holds (levels n) := by
  exact Pair37.cut3_holds hn hn14

def cut70 : Row := ⟨⟨0,1,0,1⟩, ⟨0,924835,0,837255⟩, 1747966⟩

theorem bound70 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut70.holds (levels n) := by
  exact Pair37.cut9914_holds hn hn14

def cut71 : Row := ⟨⟨0,1,1,0⟩, ⟨0,915017,441274,0⟩, 1347715⟩

theorem bound71 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut71.holds (levels n) := by
  exact CommonPairs.bound0 hn hn14

def cut72 : Row := ⟨⟨0,1,1,0⟩, ⟨0,826268,558674,0⟩, 1381623⟩

theorem bound72 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut72.holds (levels n) := by
  exact CommonPairs.bound65 hn hn14

def cut73 : Row := ⟨⟨0,1,1,0⟩, ⟨0,825999,558492,0⟩, 1381497⟩

theorem bound73 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut73.holds (levels n) := by
  exact CommonPairs.bound69 hn hn14

def cut74 : Row := ⟨⟨0,1,1,0⟩, ⟨0,827259,559344,0⟩, 1383279⟩

theorem bound74 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut74.holds (levels n) := by
  exact CommonPairs.bound85 hn hn14

def cut75 : Row := ⟨⟨1,1,0,0⟩, ⟨662836,844294,0,0⟩, 1504453⟩

theorem bound75 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut75.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 844294 + min (low 9 1000000 n 2) 662836 < 1504453 :=
    Twins.estimate hn hn14 FineRows.r3 FineRows.numeric3 FineRows.common3
  clear hn hn14
  simp only [cut75, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut76 : Row := ⟨⟨0,1,1,0⟩, ⟨0,864581,506635,0⟩, 1369982⟩

theorem bound76 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut76.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 506635 + min (low 9 1000000 n 3) 864581 < 1369982 :=
    Twins.estimate hn hn14 FineRows.r10 FineRows.numeric10 FineRows.common10
  clear hn hn14
  simp only [cut76, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut77 : Row := ⟨⟨0,1,1,0⟩, ⟨0,819745,575944,0⟩, 1390863⟩

theorem bound77 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut77.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 575944 + min (low 9 1000000 n 3) 819745 < 1390863 :=
    Twins.estimate hn hn14 FineRows.r12 FineRows.numeric12 FineRows.common12
  clear hn hn14
  simp only [cut77, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut78 : Row := ⟨⟨0,1,1,0⟩, ⟨0,852871,518198,0⟩, 1369504⟩

theorem bound78 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut78.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 518198 + min (low 9 1000000 n 3) 852871 < 1369504 :=
    Twins.estimate hn hn14 FineRows.r13 FineRows.numeric13 FineRows.common13
  clear hn hn14
  simp only [cut78, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut79 : Row := ⟨⟨0,1,1,0⟩, ⟨0,838104,531982,0⟩, 1369375⟩

theorem bound79 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut79.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 531982 + min (low 9 1000000 n 3) 838104 < 1369375 :=
    Twins.estimate hn hn14 FineRows.r23 FineRows.numeric23 FineRows.common23
  clear hn hn14
  simp only [cut79, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut80 : Row := ⟨⟨0,1,1,0⟩, ⟨0,843706,526114,0⟩, 1369253⟩

theorem bound80 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut80.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 526114 + min (low 9 1000000 n 3) 843706 < 1369253 :=
    Twins.estimate hn hn14 FineRows.r24 FineRows.numeric24 FineRows.common24
  clear hn hn14
  simp only [cut80, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut81 : Row := ⟨⟨0,1,1,0⟩, ⟨0,855246,514372,0⟩, 1368821⟩

theorem bound81 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut81.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 514372 + min (low 9 1000000 n 3) 855246 < 1368821 :=
    Twins.estimate hn hn14 FineRows.r26 FineRows.numeric26 FineRows.common26
  clear hn hn14
  simp only [cut81, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut82 : Row := ⟨⟨0,1,1,0⟩, ⟨0,924382,389696,0⟩, 1312944⟩

theorem bound82 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut82.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 389696 + min (low 9 1000000 n 3) 924382 < 1312944 :=
    Twins.estimate hn hn14 FineRows.r28 FineRows.numeric28 FineRows.common28
  clear hn hn14
  simp only [cut82, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut83 : Row := ⟨⟨0,1,1,0⟩, ⟨0,850238,520637,0⟩, 1369967⟩

theorem bound83 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut83.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 520637 + min (low 9 1000000 n 3) 850238 < 1369967 :=
    Twins.estimate hn hn14 FineRows.r30 FineRows.numeric30 FineRows.common30
  clear hn hn14
  simp only [cut83, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut84 : Row := ⟨⟨0,1,1,0⟩, ⟨0,917702,405164,0⟩, 1322341⟩

theorem bound84 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut84.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 405164 + min (low 9 1000000 n 3) 917702 < 1322341 :=
    Twins.estimate hn hn14 FineRows.r37 FineRows.numeric37 FineRows.common37
  clear hn hn14
  simp only [cut84, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut85 : Row := ⟨⟨0,1,1,0⟩, ⟨0,848936,522371,0⟩, 1370064⟩

theorem bound85 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut85.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 522371 + min (low 9 1000000 n 3) 848936 < 1370064 :=
    Twins.estimate hn hn14 FineRows.r38 FineRows.numeric38 FineRows.common38
  clear hn hn14
  simp only [cut85, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut86 : Row := ⟨⟨0,1,0,1⟩, ⟨0,915019,0,814992⟩, 1726217⟩

theorem bound86 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut86.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 814992 + min (low 9 1000000 n 3) 915019 < 1726217 :=
    Twins.estimate hn hn14 FineRows.r50 FineRows.numeric50 FineRows.common50
  clear hn hn14
  simp only [cut86, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut87 : Row := ⟨⟨0,1,0,1⟩, ⟨0,888901,0,835149⟩, 1722453⟩

theorem bound87 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut87.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 835149 + min (low 9 1000000 n 3) 888901 < 1722453 :=
    Twins.estimate hn hn14 FineRows.r51 FineRows.numeric51 FineRows.common51
  clear hn hn14
  simp only [cut87, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut88 : Row := ⟨⟨1,1,0,1⟩, ⟨627061,878791,0,815337⟩, 2297012⟩

theorem bound88 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut88.holds (levels n) := by
  have h := Grid.StrongerFifthA.cut0 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut88, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut89 : Row := ⟨⟨1,1,0,1⟩, ⟨604795,819751,0,843084⟩, 2263183⟩

theorem bound89 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut89.holds (levels n) := by
  have h := Grid.StrongerFifthB.cut38 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut89, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut90 : Row := ⟨⟨1,1,0,1⟩, ⟨602909,817194,0,840455⟩, 2259244⟩

theorem bound90 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut90.holds (levels n) := by
  have h := Grid.StrongerFifthB.cut39 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut90, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut91 : Row := ⟨⟨1,1,0,1⟩, ⟨586318,867341,0,841292⟩, 2278163⟩

theorem bound91 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut91.holds (levels n) := by
  have h := Grid.StrongerFifthB.cut40 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut91, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut92 : Row := ⟨⟨1,1,0,1⟩, ⟨579398,857104,0,831362⟩, 2263078⟩

theorem bound92 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut92.holds (levels n) := by
  have h := Grid.StrongerFifthB.cut44 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut92, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut93 : Row := ⟨⟨1,1,0,1⟩, ⟨634103,804025,0,808287⟩, 2245704⟩

theorem bound93 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut93.holds (levels n) := by
  have h := Grid.StrongerFifthC.cut66 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut93, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut94 : Row := ⟨⟨1,1,0,1⟩, ⟨624234,791511,0,824681⟩, 2239208⟩

theorem bound94 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut94.holds (levels n) := by
  have h := Grid.StrongerFifthC.cut67 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut94, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut95 : Row := ⟨⟨1,1,0,1⟩, ⟨597888,758106,0,868864⟩, 2213613⟩

theorem bound95 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut95.holds (levels n) := by
  have h := Grid.StrongerFifthC.cut68 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut95, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut96 : Row := ⟨⟨1,1,0,1⟩, ⟨653060,828062,0,794462⟩, 2266110⟩

theorem bound96 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut96.holds (levels n) := by
  have h := Grid.StrongerFifthC.cut70 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut96, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Ord6210.Legacy
