module

public import Erdos699.EightAPEven

/-!
# Joint bounds from the middle seed 8
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP
open Slots Nine
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 150000
set_option maxRecDepth 12000

def row8_0 : CostRow :=
  ⟨2,3,7,142,90,45,609442,612217,542193,
   13803492693581127574869511724554050904902217944340773110325048447598592,
   4689956631435200587476186697144337808235842901947981932994687395537060259927409125097791776383833540933926978450861588480000,
   429184,1051,1763210⟩

theorem row8_0_valid : row8_0.valid := by decide +kernel

theorem row8_0_ready : row8_0.ready :=
  ready8 (A:=57) (D:=12) (m:=16) (k:=29) row8_0_valid (by decide +kernel)

theorem row8_0_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 609442 + min (L 3) 612217 + min (L 7) 542193 < 1763210 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) row8_0_valid row8_0_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,row8_0] at ht
    exact ht

def row8_1 : CostRow :=
  ⟨2,3,7,26,16,8,666666,650241,575867,
   549755813888,
   5522224590970693428003,
   2564102,44,1851944⟩

theorem row8_1_valid : row8_1.valid := by decide +kernel

theorem row8_1_ready : row8_1.ready :=
  ready8 (A:=10) (D:=2) (m:=3) (k:=5) row8_1_valid (by decide +kernel)

theorem row8_1_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 666666 + min (L 3) 650241 + min (L 7) 575867 < 1851944 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) row8_1_valid row8_1_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,row8_1] at ht
    exact ht

def row8_2 : CostRow :=
  ⟨2,3,7,122,78,39,616161,624379,552963,
   401734511064747568885490523085290650630550748445698208825344,
   20574744423574244698490482619895893774834287718709994901709693865662155377393923562734826277874863964160000,
   505050,779,1783667⟩

theorem row8_2_valid : row8_2.valid := by decide +kernel

theorem row8_2_ready : row8_2.ready :=
  ready8 (A:=49) (D:=10) (m:=14) (k:=25) row8_2_valid (by decide +kernel)

theorem row8_2_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 616161 + min (L 3) 624379 + min (L 7) 552963 < 1783667 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) row8_2_valid row8_2_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,row8_2] at ht
    exact ht

def row8_3 : CostRow :=
  ⟨2,3,7,46,32,16,647887,714349,632643,
   2361183241434822606848,
   142945145780256760949437824642561606967292,
   1408450,126,1925559⟩

theorem row8_3_valid : row8_3.valid := by decide +kernel

theorem row8_3_ready : row8_3.ready :=
  ready8 (A:=19) (D:=3) (m:=6) (k:=10) row8_3_valid (by decide +kernel)

theorem row8_3_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 647887 + min (L 3) 714349 + min (L 7) 632643 < 1925559 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) row8_3_valid row8_3_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,row8_3] at ht
    exact ht

def row8_4 : CostRow :=
  ⟨2,3,7,22,10,5,785714,566058,501313,
   268435456,
   2463259034661484,
   3571428,26,1826055⟩

theorem row8_4_valid : row8_4.valid := by decide +kernel

theorem row8_4_ready : row8_4.ready :=
  ready8 (A:=7) (D:=2) (m:=2) (k:=3) row8_4_valid (by decide +kernel)

theorem row8_4_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 785714 + min (L 3) 566058 + min (L 7) 501313 < 1826055 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) row8_4_valid row8_4_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,row8_4] at ht
    exact ht

end Erdos699.Peaks.Eight.AP
