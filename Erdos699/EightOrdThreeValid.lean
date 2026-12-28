module

public import Erdos699.EightOrdThreeTable
public import Erdos699.EightOrdTwoValid
import all Erdos699.EightFinePairRows

/-!
# Validity of the upper estimates for 2015, 5102 and 1025

The earlier estimates hold for every placement. Each additional
determinant comparison is checked at its specified lower corner.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OrdThree
open Slots Nine Nine.Combine Fourteen ProductBound ProductTree Hk

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

set_option exponentiation.threshold 1000000000

private theorem earlier1_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Valid earlier1 (levels n) := by
  unfold Valid earlier1
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨valid_fetch (Ord0143.valid hin) 11,
    valid_fetch (Ord0143.valid hin) 23,
    valid_fetch (Ord0143.valid hin) 35,
    valid_fetch (Ord0143.valid hin) 36,
    valid_fetch (Ord0143.valid hin) 41,
    valid_fetch (Ord0143.valid hin) 49,
    valid_fetch (Ord0143.valid hin) 55,
    valid_fetch (Ord0341.valid hin) 47,
    valid_fetch (Ord0341.valid hin) 50,
    valid_fetch (Ord0341.valid hin) 55,
    valid_fetch (Ord0341.valid hin) 57,
    valid_fetch (Ord0341.valid hin) 61,
    valid_fetch (Ord0341.valid hin) 62,
    valid_fetch (Ord0341.valid hin) 69,
    valid_fetch (Ord0431.valid hin) 47,
    valid_fetch (Ord0431.valid hin) 48,
    valid_fetch (Ord0431.valid hin) 49,
    valid_fetch (Ord0431.valid hin) 58,
    valid_fetch (Ord0431.valid hin) 172,
    valid_fetch (Ord0431.valid hin) 179,
    valid_fetch (Ord0431.valid hin) 210,
    valid_fetch (Ord1340.valid hin) 23,
    valid_fetch (Ord1340.valid hin) 35,
    valid_fetch (Ord1340.valid hin) 49,
    valid_fetch (Ord1340.valid hin) 85,
    valid_fetch (Ord1340.valid hin) 92,
    valid_fetch (Ord1340.valid hin) 97,
    valid_fetch (Ord1340.valid hin) 105,
    valid_fetch (Ord1340.valid hin) 108,
    valid_fetch (Ord1340.valid hin) 109,
    valid_fetch (Ord1340.valid hin) 111,
    valid_fetch (Ord1340.valid hin) 117,
    valid_fetch (Ord1340.valid hin) 127,
    valid_fetch (Ord1340.valid hin) 128,
    valid_fetch (Ord1340.valid hin) 129,
    valid_fetch (Ord1340.valid hin) 136,
    valid_fetch (Ord1340.valid hin) 137,
    valid_fetch (Ord1340.valid hin) 138,
    valid_fetch (Ord1340.valid hin) 139,
    valid_fetch (Ord1340.valid hin) 142,
    valid_fetch (Ord1340.valid hin) 143,
    valid_fetch (Ord1340.valid hin) 148,
    valid_fetch (Ord1340.valid hin) 150,
    valid_fetch (Ord1340.valid hin) 153,
    valid_fetch (Ord1340.valid hin) 155,
    valid_fetch (Ord1340.valid hin) 167,
    valid_fetch (Ord1340.valid hin) 168,
    valid_fetch (Ord1340.valid hin) 170,
    valid_fetch (Ord1340.valid hin) 179,
    valid_fetch (Ord1340.valid hin) 180,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 8,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 9,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 10,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 14,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 15,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 20,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 22,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 23,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 25,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 26,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 33,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 36,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 39,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 40,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 41,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 42,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 44,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 47,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 48,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 49,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 52,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 53,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 54,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 57,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 58,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 62,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 63,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 64,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 66,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 67, fun _ => trivial⟩

private theorem earlier2_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Valid earlier2 (levels n) := by
  unfold Valid earlier2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨valid_fetch (Ord6210.valid hin.large hin.hn14) 68,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 69,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 70,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 71,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 72,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 74,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 75,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 76,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 77,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 78,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 79,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 80,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 81,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 82,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 84,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 85,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 86,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 87,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 88,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 89,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 90,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 93,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 94,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 96,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 97,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 98,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 99,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 100,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 101,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 102,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 103,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 104,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 105,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 108,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 109,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 110,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 111,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 115,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 116,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 117,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 118,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 119,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 120,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 121,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 123,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 124,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 125,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 127,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 128,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 132,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 133,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 134,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 136,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 137,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 139,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 140,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 144,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 145,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 146,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 147,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 149,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 150,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 151,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 152,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 155,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 157,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 160,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 161,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 162,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 163,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 164,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 165,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 166,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 167,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 169,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 170,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 171,
    valid_fetch (Ord7021.valid hin) 17,
    valid_fetch (Ord7021.valid hin) 20,
    valid_fetch (Ord7021.valid hin) 37, fun _ => trivial⟩

private theorem fine14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut14.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 377841 + min (low 9 1000000 n 3) 937429 < 1314427 :=
    Twins.estimate hn hn14 FineRows.r14 FineRows.numeric14 FineRows.common14
  clear hn hn14
  simp only [FineRows.cut14, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem fine15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut15.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 424368 + min (low 9 1000000 n 3) 912482 < 1334217 :=
    Twins.estimate hn hn14 FineRows.r15 FineRows.numeric15 FineRows.common15
  clear hn hn14
  simp only [FineRows.cut15, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem fine17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut17.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 514412 + min (low 9 1000000 n 3) 855906 < 1369228 :=
    Twins.estimate hn hn14 FineRows.r17 FineRows.numeric17 FineRows.common17
  clear hn hn14
  simp only [FineRows.cut17, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem fine2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut2.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 862747 + min (low 9 1000000 n 2) 655348 < 1514519 :=
    Twins.estimate hn hn14 FineRows.r2 FineRows.numeric2 FineRows.common2
  clear hn hn14
  simp only [FineRows.cut2, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem fine21 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut21.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 363401 + min (low 9 1000000 n 3) 953329 < 1314315 :=
    Twins.estimate hn hn14 FineRows.r21 FineRows.numeric21 FineRows.common21
  clear hn hn14
  simp only [FineRows.cut21, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem fine22 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut22.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 387444 + min (low 9 1000000 n 3) 934067 < 1318441 :=
    Twins.estimate hn hn14 FineRows.r22 FineRows.numeric22 FineRows.common22
  clear hn hn14
  simp only [FineRows.cut22, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem fine25 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut25.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 525743 + min (low 9 1000000 n 3) 845750 < 1370314 :=
    Twins.estimate hn hn14 FineRows.r25 FineRows.numeric25 FineRows.common25
  clear hn hn14
  simp only [FineRows.cut25, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem earlier3_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Valid earlier3 (levels n) := by
  unfold Valid earlier3
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨valid_fetch (Ord7021.valid hin) 38,
    valid_fetch (Ord7021.valid hin) 42,
    valid_fetch (Ord7021.valid hin) 47,
    valid_fetch (Ord7021.valid hin) 55,
    valid_fetch (Ord7021.valid hin) 56,
    valid_fetch (Ord7021.valid hin) 62,
    valid_fetch (Ord7021.valid hin) 69,
    valid_fetch (Ord7021.valid hin) 70,
    valid_fetch (Ord7021.valid hin) 73,
    valid_fetch (Ord7021.valid hin) 76,
    valid_fetch (Ord7021.valid hin) 77,
    valid_fetch (Ord7021.valid hin) 81,
    valid_fetch (Ord7021.valid hin) 82,
    valid_fetch (Ord7021.valid hin) 105,
    valid_fetch (Ord7021.valid hin) 106,
    valid_fetch (Ord7021.valid hin) 107,
    valid_fetch (Ord7021.valid hin) 112,
    valid_fetch (Ord7021.valid hin) 113,
    valid_fetch (Ord7021.valid hin) 114,
    valid_fetch (Ord7021.valid hin) 116,
    valid_fetch (Ord7021.valid hin) 117,
    valid_fetch (Ord7021.valid hin) 118,
    valid_fetch (Ord7021.valid hin) 119,
    valid_fetch (Ord7021.valid hin) 120,
    valid_fetch (Ord7021.valid hin) 122,
    valid_fetch (Ord7021.valid hin) 124,
    valid_fetch (Ord7021.valid hin) 125,
    valid_fetch (Ord7021.valid hin) 128,
    valid_fetch (Ord7021.valid hin) 129,
    valid_fetch (Ord7021.valid hin) 132,
    valid_fetch (Ord7021.valid hin) 133,
    valid_fetch (Ord7021.valid hin) 134,
    valid_fetch (Ord7021.valid hin) 135,
    valid_fetch (Ord7021.valid hin) 136,
    valid_fetch (Ord7021.valid hin) 137,
    valid_fetch (Ord7021.valid hin) 138,
    valid_fetch (ProfileSpeed.extra_valid hin) 0,
    valid_fetch (ProfileSpeed.extra_valid hin) 1,
    valid_fetch (ProfileSpeed.extra_valid hin) 17,
    fine14 hin.large hin.hn14,
    fine15 hin.large hin.hn14,
    fine17 hin.large hin.hn14,
    fine2 hin.large hin.hn14,
    fine21 hin.large hin.hn14,
    fine22 hin.large hin.hn14,
    fine25 hin.large hin.hn14, fun _ => trivial⟩

private theorem pole1_valid {x : Quad} (pole : PolePrices x) :
    Valid pole1 x := by
  unfold Valid pole1
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.cut23 (a:=668000) (b:=739152) (by decide) pole.h23b (by decide +kernel),
    Hk.cut23 (a:=666000) (b:=749996) (by decide) pole.h23b (by decide +kernel),
    Hk.cut23 (a:=672000) (b:=731184) (by decide) pole.h23b (by decide +kernel),
    Hk.cut23 (a:=770000) (b:=706233) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=772000) (b:=704722) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=774000) (b:=703282) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=780000) (b:=699360) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=782000) (b:=698176) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=768000) (b:=707820) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=776000) (b:=701910) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=784000) (b:=697050) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=766000) (b:=709487) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=778000) (b:=700604) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=766001) (b:=709486) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=767000) (b:=708643) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=767999) (b:=707821) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=765617) (b:=709815) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=765426) (b:=709980) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=765616) (b:=709816) (by decide) pole.h23e (by decide +kernel),
    Hk.cut27 (a:=692000) (d:=857613) (by decide) pole.h27a (by decide +kernel),
    Hk.cut27 (a:=680000) (d:=870478) (by decide) pole.h27a (by decide +kernel),
    Hk.cut27 (a:=688000) (d:=861156) (by decide) pole.h27a (by decide +kernel),
    Hk.cut27 (a:=720000) (d:=789426) (by decide) pole.h27b (by decide +kernel),
    Hk.cut27 (a:=706000) (d:=834214) (by decide) pole.h27c (by decide +kernel), fun _ => trivial⟩

private theorem pair1_valid {x : Quad} (pair : Ord0413.OtherPrices x) :
    Valid pair1 x := by
  unfold Valid pair1
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.cut23 (a:=846000) (b:=660378) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=850000) (b:=658000) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=852000) (b:=656951) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=851002) (b:=657463) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=851500) (b:=657205) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=851999) (b:=656952) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=851004) (b:=657462) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=851251) (b:=657334) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=840000) (b:=664746) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=844000) (b:=661719) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=839149) (b:=665455) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=839574) (b:=665098) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=839999) (b:=664747) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=841000) (b:=663943) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=840002) (b:=664744) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=840500) (b:=664341) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=842001) (b:=663171) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=843000) (b:=662431) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=843999) (b:=661720) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=846001) (b:=660377) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=847000) (b:=659747) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=847999) (b:=659141) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=848002) (b:=659139) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=849000) (b:=658558) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=849999) (b:=658000) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=848501) (b:=658846) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=822000) (b:=677956) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=816000) (b:=684011) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=820000) (b:=679755) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=826000) (b:=674875) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=815838) (b:=684205) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=815816) (b:=684231) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=815826) (b:=684219) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=815918) (b:=684109) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=815998) (b:=684013) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=815840) (b:=684202) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=815878) (b:=684157) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=815917) (b:=684110) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=816250) (b:=683715) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=816499) (b:=683424) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=816125) (b:=683862) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=816249) (b:=683716) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=816839) (b:=683035) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=817419) (b:=682388) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=817999) (b:=681763) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=818750) (b:=680983) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=819499) (b:=680237) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=821500) (b:=678388) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=821999) (b:=677957) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=822501) (b:=677534) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=823033) (b:=677098) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=823566) (b:=676673) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=822767) (b:=677315) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=823034) (b:=677097) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=823219) (b:=676948) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=823405) (b:=676800) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=823567) (b:=676672) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=823783) (b:=676504) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=823999) (b:=676337) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=818002) (b:=681759) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=823032) (b:=677099) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut27 (a:=844000) (d:=661157) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=850000) (d:=660126) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=851009) (d:=659988) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=838000) (d:=662564) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=858000) (d:=659314) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=868000) (d:=659118) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=840000) (d:=662052) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=854000) (d:=659641) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=863030) (d:=659126) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=863514) (d:=659121) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=864082) (d:=659118) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=865040) (d:=659118) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=836001) (d:=663118) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=842001) (d:=661583) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=846001) (d:=660772) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=843999) (d:=661157) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=856000) (d:=659458) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=851999) (d:=659863) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=848009) (d:=660427) (by decide) pair.h27_1 (by decide +kernel), fun _ => trivial⟩

private theorem pair2_valid {x : Quad} (pair : Ord0413.OtherPrices x) :
    Valid pair2 x := by
  unfold Valid pair2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.cut27 (a:=859005) (d:=659257) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=782000) (d:=676255) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=810000) (d:=667817) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=792000) (d:=671804) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=798000) (d:=669942) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=772000) (d:=682767) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=794000) (d:=671120) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=790001) (d:=672552) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=780000) (d:=677374) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=788000) (d:=673369) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=796000) (d:=670501) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=800000) (d:=669444) (by decide) pair.h27_3 (by decide +kernel),
    Hk.cut27 (a:=826000) (d:=664527) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=830000) (d:=664081) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=832000) (d:=663929) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=814000) (d:=667035) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=812000) (d:=667632) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=816000) (d:=666490) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=820000) (d:=665556) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=824000) (d:=664821) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=818000) (d:=665998) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=814500) (d:=666894) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=815839) (d:=666532) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=813000) (d:=667327) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=817249) (d:=666177) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=818002) (d:=665997) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=822784) (d:=665024) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=827007) (d:=664396) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=828014) (d:=664278) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=814999) (d:=666756) (by decide) pair.h27_5 (by decide +kernel),
    Hk.cut27 (a:=821000) (d:=665354) (by decide) pair.h27_5 (by decide +kernel), fun _ => trivial⟩

private theorem five1_valid {x : Quad} (p25 : Next25.Rounded.Prices x) :
    Valid five1 x := by
  unfold Valid five1
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Next25.cut25 (a:=844000) (c:=683133) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=840000) (c:=686187) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=846000) (c:=681972) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=839512) (c:=686641) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=841000) (c:=685318) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=841999) (c:=684524) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=840500) (c:=685742) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=840999) (c:=685318) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=842001) (c:=684523) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=843000) (c:=683798) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=843999) (c:=683134) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=846001) (c:=681971) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=847000) (c:=681467) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=847999) (c:=681010) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=824000) (c:=696616) (by decide) p25.h2 (by decide +kernel),
    Next25.cut25 (a:=823406) (c:=697025) (by decide) p25.h2 (by decide +kernel),
    Next25.cut25 (a:=823305) (c:=697097) (by decide) p25.h2 (by decide +kernel),
    Next25.cut25 (a:=823355) (c:=697061) (by decide) p25.h2 (by decide +kernel),
    Next25.cut25 (a:=823568) (c:=696911) (by decide) p25.h2 (by decide +kernel),
    Next25.cut25 (a:=823783) (c:=696763) (by decide) p25.h2 (by decide +kernel),
    Next25.cut25 (a:=823999) (c:=696616) (by decide) p25.h2 (by decide +kernel),
    Next25.cut25 (a:=760000) (c:=735034) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=766000) (c:=731706) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=768000) (c:=730916) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=770000) (c:=730263) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=772000) (c:=729742) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=772001) (c:=729741) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=772872) (c:=729553) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=773743) (c:=729389) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=762000) (c:=733749) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=756000) (c:=738267) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=745091) (c:=763241) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=838000) (c:=687034) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=832000) (c:=690547) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=834000) (c:=689128) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=836000) (c:=687969) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=829240) (c:=693051) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=829001) (c:=693305) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=830001) (c:=692286) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=830750) (c:=691591) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=831499) (c:=690949) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=834001) (c:=689127) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=835000) (c:=688519) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=837000) (c:=687476) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=837999) (c:=687034) (by decide) p25.h5 (by decide +kernel), fun _ => trivial⟩

private theorem recent1_valid {x : Quad} (h : Ord0162.Prices x) :
    Valid recent1 x := by
  unfold Valid recent1
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.cut23 (a:=654000) (b:=807514) (by decide) h.h2 (by decide +kernel),
    Hk.cut23 (a:=656000) (b:=796406) (by decide) h.h2 (by decide +kernel),
    Hk.cut23 (a:=654188) (b:=805988) (by decide) h.h2 (by decide +kernel),
    Hk.cut23 (a:=655093) (b:=800488) (by decide) h.h2 (by decide +kernel),
    Hk.cut23 (a:=658000) (b:=789539) (by decide) h.h2 (by decide +kernel),
    Hk.cut23 (a:=655999) (b:=796410) (by decide) h.h2 (by decide +kernel),
    Hk.cut23 (a:=655441) (b:=798811) (by decide) h.h2 (by decide +kernel),
    Hk.cut23 (a:=655719) (b:=797577) (by decide) h.h2 (by decide +kernel),
    Hk.cut23 (a:=655998) (b:=796415) (by decide) h.h2 (by decide +kernel),
    Hk.cut23 (a:=653430) (b:=817355) (by decide) h.h2 (by decide +kernel),
    Hk.cut23 (a:=664000) (b:=754465) (by decide) h.h42 (by decide +kernel),
    Hk.cut23 (a:=662000) (b:=759645) (by decide) h.h42 (by decide +kernel),
    Hk.cut23 (a:=660000) (b:=767167) (by decide) h.h42 (by decide +kernel),
    Hk.cut23 (a:=786000) (b:=695940) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=804000) (b:=687531) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=798000) (b:=689849) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=802000) (b:=688254) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=790000) (b:=693678) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=814000) (b:=684628) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=794000) (b:=691653) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=796000) (b:=690724) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=808000) (b:=686231) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=790002) (b:=693677) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=790500) (b:=693412) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=790999) (b:=693151) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=791238) (b:=693027) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=791475) (b:=692905) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=786001) (b:=695939) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=787000) (b:=695351) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=788002) (b:=694777) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=788789) (b:=694337) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=789577) (b:=693906) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=790502) (b:=693411) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=790750) (b:=693281) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=790998) (b:=693151) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=791120) (b:=693088) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=791239) (b:=693026) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=791356) (b:=692966) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=791357) (b:=692965) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=791415) (b:=692935) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=792000) (b:=692637) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=806000) (b:=686857) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=810000) (b:=685651) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=791004) (b:=693148) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=813000) (b:=684867) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=813999) (b:=684628) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=814003) (b:=684627) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=814501) (b:=684513) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=814999) (b:=684401) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=815005) (b:=684399) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=815252) (b:=684345) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=815499) (b:=684291) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=815501) (b:=684290) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=815634) (b:=684262) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=815767) (b:=684233) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=787999) (b:=694779) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=812002) (b:=685116) (by decide) h.h46 (by decide +kernel),
    Next25.cut25 (a:=810000) (c:=701058) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=808000) (c:=702487) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=802000) (c:=709375) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=804000) (c:=706471) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=814000) (c:=698972) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=816000) (c:=698247) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=820000) (c:=697341) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=812002) (c:=699899) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=813000) (c:=699409) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=814002) (c:=698971) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=814500) (c:=698773) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=814999) (c:=698586) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815501) (c:=698410) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815253) (c:=698496) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815499) (c:=698411) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815504) (c:=698409) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815837) (c:=698299) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815672) (c:=698353) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815719) (c:=698338) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815802) (c:=698311) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815840) (c:=698298) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815919) (c:=698273) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815843) (c:=698297) (by decide) h.h48 (by decide +kernel), fun _ => trivial⟩

private theorem recent2_valid {x : Quad} (h : Ord0162.Prices x) :
    Valid recent2 x := by
  unfold Valid recent2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Next25.cut25 (a:=816251) (c:=698170) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=816007) (c:=698245) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=816501) (c:=698095) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=818006) (c:=697706) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=818752) (c:=697550) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=822000) (c:=697139) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=817250) (c:=697889) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=819499) (c:=697417) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=821001) (c:=697219) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=821500) (c:=697174) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=822520) (c:=697113) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=823032) (c:=697098) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=813999) (c:=698973) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815670) (c:=698354) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=816249) (c:=698170) (by decide) h.h48 (by decide +kernel),
    Hk.cut23 (a:=870000) (b:=629540) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=868000) (b:=633811) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=874000) (b:=622836) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=876000) (b:=620082) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=864000) (b:=647240) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=872000) (b:=625950) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=880000) (b:=615386) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=863410) (b:=651216) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=863704) (b:=649021) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=863557) (b:=650047) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=863703) (b:=649028) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=864001) (b:=647235) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=865000) (b:=642675) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=865999) (b:=639211) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=874001) (b:=622835) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=875000) (b:=621419) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=875999) (b:=620083) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=877000) (b:=618816) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=877999) (b:=617616) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=838000) (b:=666002) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=834000) (b:=668494) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=832000) (b:=669943) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=828000) (b:=673322) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=827086) (b:=674197) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=827542) (b:=673755) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=827999) (b:=673323) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=829271) (b:=672172) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=829999) (b:=671547) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=828544) (b:=672820) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=828772) (b:=672614) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=829001) (b:=672410) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=830750) (b:=670926) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=831499) (b:=670329) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=835000) (b:=667823) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=836002) (b:=667183) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=837000) (b:=666578) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=837999) (b:=666003) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=830002) (b:=671544) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=834001) (b:=668493) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=862000) (b:=651223) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=856000) (b:=654638) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=858000) (b:=653407) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=854001) (b:=655967) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=855000) (b:=655290) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=855999) (b:=654638) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=858002) (b:=653406) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=859000) (b:=652828) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=860001) (b:=652270) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=860977) (b:=651748) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=862002) (b:=651222) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=862705) (b:=650874) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=863409) (b:=650536) (by decide) h.h52 (by decide +kernel),
    Next25.cut25 (a:=860000) (c:=662509) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=856000) (c:=668665) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=858000) (c:=664981) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=864000) (c:=659248) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=863999) (c:=659249) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=863604) (c:=659501) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=863703) (c:=659436) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=855466) (c:=670104) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=855999) (c:=668667) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=858001) (c:=664980) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=859000) (c:=663646) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=859999) (c:=662510) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=860977) (c:=661547) (by decide) h.h53 (by decide +kernel), fun _ => trivial⟩

private theorem recent3_valid {x : Quad} (h : Ord0162.Prices x) :
    Valid recent3 x := by
  unfold Valid recent3
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Next25.cut25 (a:=850000) (c:=677585) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=852000) (c:=674334) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=851250) (c:=675399) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=851499) (c:=675029) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=851999) (c:=674335) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=851001) (c:=675787) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=854000) (c:=672054) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=851500) (c:=675028) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=848684) (c:=681008) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=849341) (c:=679071) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=849999) (c:=677587) (by decide) h.h55 (by decide +kernel),
    Next25.cut25 (a:=848999) (c:=679999) (by decide) h.h55 (by decide +kernel), fun _ => trivial⟩

theorem valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    ProductTree.Valid table (levels n) :=
  Ord0162.append_valid (earlier1_valid hin)
  (Ord0162.append_valid (earlier2_valid hin)
  (Ord0162.append_valid (earlier3_valid hin)
  (Ord0162.append_valid (pole1_valid (Hk.pole_prices hin))
  (Ord0162.append_valid (pair1_valid (Next25.Rounded.remainingPrices hin))
  (Ord0162.append_valid (pair2_valid (Next25.Rounded.remainingPrices hin))
  (Ord0162.append_valid (five1_valid (Next25.Rounded.prices_of_ranks Next25.Rounded.ranks0413 hin))
  (Ord0162.append_valid (recent1_valid (Ord0162.proved_prices hin))
  (Ord0162.append_valid (recent2_valid (Ord0162.proved_prices hin))
  (Ord0162.append_valid (recent3_valid (Ord0162.proved_prices hin))
  (OrdTwo.valid hin))))))))))

end Erdos699.Peaks.Eight.OrdThree
