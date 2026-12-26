module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry11_13_13
public import Erdos699.EightCarry11_21_33
public import Erdos699.EightCarry12_18_29
public import Erdos699.EightCarry12_24_35
public import Erdos699.EightCarry13_16_16
public import Erdos699.EightCarry13_19_31
public import Erdos699.EightCarry32_42_42
public import Erdos699.EightCarry6_11_11
public import Erdos699.EightCarry7_10_10

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerFifthC
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a48 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1370 72991 46266 2345624 525546 869994 967205

private theorem a48_ok : a48.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a48_common : a48.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a48.t by decide +kernel).trans hk) hs _ _ _

theorem cut48 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 525546 869994 967205 2345624).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a48 rfl rfl rfl (by decide +kernel) a48_ok a48_common

private def a49 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1375 72726 46495 2340731 523635 866830 963688

private theorem a49_ok : a49.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a49_common : a49.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a49.t by decide +kernel).trans hk) hs _ _ _

theorem cut49 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 523635 866830 963688 2340731).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a49 rfl rfl rfl (by decide +kernel) a49_ok a49_common

private def a50 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1385 72201 46955 2331051 519854 860571 956730

private theorem a50_ok : a50.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a50_common : a50.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a50.t by decide +kernel).trans hk) hs _ _ _

theorem cut50 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 519854 860571 956730 2331051).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a50 rfl rfl rfl (by decide +kernel) a50_ok a50_common

private def a51 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1388 72045 47093 2328174 518730 858711 954662

private theorem a51_ok : a51.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a51_common : a51.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a51.t by decide +kernel).trans hk) hs _ _ _

theorem cut51 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 518730 858711 954662 2328174).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a51 rfl rfl rfl (by decide +kernel) a51_ok a51_common

private def a52 : Three.Data :=
  Gain.make 52 64 64 209185 192963 637287867604606 899 111233 19627 2257979 645160 818045 799424

private theorem a52_ok : a52.gained 637287867604606 1000000 100000000 := by decide +kernel

private theorem a52_common : a52.commonGain 637287867604606 := by
  intro k s hk hs
  exact NewCarry.f13_16_16 ((show 99201 ≤ a52.t by decide +kernel).trans hk) hs _ _ _

theorem cut52 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 645160 818045 799424 2257979).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a52 rfl rfl rfl (by decide +kernel) a52_ok a52_common

private def a53 : Three.Data :=
  Gain.make 52 64 64 209185 192963 637287867604606 902 110863 19715 2253795 643014 815324 796765

private theorem a53_ok : a53.gained 637287867604606 1000000 100000000 := by decide +kernel

private theorem a53_common : a53.commonGain 637287867604606 := by
  intro k s hk hs
  exact NewCarry.f13_16_16 ((show 99201 ≤ a53.t by decide +kernel).trans hk) hs _ _ _

theorem cut53 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 643014 815324 796765 2253795).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a53 rfl rfl rfl (by decide +kernel) a53_ok a53_common

private def a54 : Three.Data :=
  Gain.make 52 64 64 209185 192963 637287867604606 903 110740 19744 2252406 642302 814421 795883

private theorem a54_ok : a54.gained 637287867604606 1000000 100000000 := by decide +kernel

private theorem a54_common : a54.commonGain 637287867604606 := by
  intro k s hk hs
  exact NewCarry.f13_16_16 ((show 99201 ≤ a54.t by decide +kernel).trans hk) hs _ _ _

theorem cut54 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 642302 814421 795883 2252406).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a54 rfl rfl rfl (by decide +kernel) a54_ok a54_common

private def a55 : Three.Data :=
  Gain.make 48 72 116 263462 144777 1777371 1167 85688 33267 2307330 514137 890947 904511

private theorem a55_ok : a55.gained 1777371 1000000 100000000 := by decide +kernel

private theorem a55_common : a55.commonGain 1777371 := by
  intro k s hk hs
  exact NewCarry.f12_18_29 ((show 75660 ≤ a55.t by decide +kernel).trans hk) hs _ _ _

theorem cut55 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 514137 890947 904511 2307330).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a55 rfl rfl rfl (by decide +kernel) a55_ok a55_common

private def a56 : Three.Data :=
  Gain.make 48 72 116 263462 144777 1777371 1168 85615 33306 2306210 513697 890184 903737

private theorem a56_ok : a56.gained 1777371 1000000 100000000 := by decide +kernel

private theorem a56_common : a56.commonGain 1777371 := by
  intro k s hk hs
  exact NewCarry.f12_18_29 ((show 75660 ≤ a56.t by decide +kernel).trans hk) hs _ _ _

theorem cut56 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 513697 890184 903737 2306210).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a56 rfl rfl rfl (by decide +kernel) a56_ok a56_common

private def a57 : Three.Data :=
  Gain.make 48 72 116 263462 144777 1777371 1169 85542 33344 2305093 513258 889422 902964

private theorem a57_ok : a57.gained 1777371 1000000 100000000 := by decide +kernel

private theorem a57_common : a57.commonGain 1777371 := by
  intro k s hk hs
  exact NewCarry.f12_18_29 ((show 75660 ≤ a57.t by decide +kernel).trans hk) hs _ _ _

theorem cut57 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 513258 889422 902964 2305093).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a57 rfl rfl rfl (by decide +kernel) a57_ok a57_common

private def a58 : Three.Data :=
  Gain.make 52 76 124 259238 144293 4228751 1244 80384 37707 2309439 514468 896956 902686

private theorem a58_ok : a58.gained 4228751 1000000 100000000 := by decide +kernel

private theorem a58_common : a58.commonGain 4228751 := by
  intro k s hk hs
  exact NewCarry.f13_19_31 ((show 70856 ≤ a58.t by decide +kernel).trans hk) hs _ _ _

theorem cut58 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 514468 896956 902686 2309439).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a58 rfl rfl rfl (by decide +kernel) a58_ok a58_common

private def a59 : Three.Data :=
  Gain.make 52 76 124 259238 144293 4228751 1245 80320 37748 2308387 514055 896235 901961

private theorem a59_ok : a59.gained 4228751 1000000 100000000 := by decide +kernel

private theorem a59_common : a59.commonGain 4228751 := by
  intro k s hk hs
  exact NewCarry.f13_19_31 ((show 70856 ≤ a59.t by decide +kernel).trans hk) hs _ _ _

theorem cut59 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 514055 896235 901961 2308387).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a59 rfl rfl rfl (by decide +kernel) a59_ok a59_common

private def a60 : Three.Data :=
  Gain.make 52 76 124 259238 144293 4228751 1246 80255 37789 2307337 513642 895516 901237

private theorem a60_ok : a60.gained 4228751 1000000 100000000 := by decide +kernel

private theorem a60_common : a60.commonGain 4228751 := by
  intro k s hk hs
  exact NewCarry.f13_19_31 ((show 70856 ≤ a60.t by decide +kernel).trans hk) hs _ _ _

theorem cut60 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 513642 895516 901237 2307337).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a60 rfl rfl rfl (by decide +kernel) a60_ok a60_common

private def a61 : Three.Data :=
  Gain.make 52 76 124 259238 144293 4228751 1247 80191 37830 2306289 513230 894798 900514

private theorem a61_ok : a61.gained 4228751 1000000 100000000 := by decide +kernel

private theorem a61_common : a61.commonGain 4228751 := by
  intro k s hk hs
  exact NewCarry.f13_19_31 ((show 70856 ≤ a61.t by decide +kernel).trans hk) hs _ _ _

theorem cut61 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 513230 894798 900514 2306289).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a61 rfl rfl rfl (by decide +kernel) a61_ok a61_common

private def a62 : Three.Data :=
  Gain.make 52 76 124 259238 144293 4228751 1248 80127 37872 2305242 512819 894081 899793

private theorem a62_ok : a62.gained 4228751 1000000 100000000 := by decide +kernel

private theorem a62_common : a62.commonGain 4228751 := by
  intro k s hk hs
  exact NewCarry.f13_19_31 ((show 70856 ≤ a62.t by decide +kernel).trans hk) hs _ _ _

theorem cut62 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 512819 894081 899793 2305242).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a62 rfl rfl rfl (by decide +kernel) a62_ok a62_common

private def a63 : Three.Data :=
  Gain.make 52 76 124 259238 144293 4228751 1249 80063 37913 2304197 512408 893365 899072

private theorem a63_ok : a63.gained 4228751 1000000 100000000 := by decide +kernel

private theorem a63_common : a63.commonGain 4228751 := by
  intro k s hk hs
  exact NewCarry.f13_19_31 ((show 70856 ≤ a63.t by decide +kernel).trans hk) hs _ _ _

theorem cut63 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 512408 893365 899072 2304197).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a63 rfl rfl rfl (by decide +kernel) a63_ok a63_common

private def a64 : Three.Data :=
  Gain.make 44 84 132 315015 143338 1904776 1275 78430 39884 2327209 501959 875147 951197

private theorem a64_ok : a64.gained 1904776 1000000 100000000 := by decide +kernel

private theorem a64_common : a64.commonGain 1904776 := by
  intro k s hk hs
  exact NewCarry.f11_21_33 ((show 68676 ≤ a64.t by decide +kernel).trans hk) hs _ _ _

theorem cut64 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 501959 875147 951197 2327209).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a64 rfl rfl rfl (by decide +kernel) a64_ok a64_common

private def a65 : Three.Data :=
  Gain.make 64 84 84 218264 190915 5535766877872212992 1164 85909 32250 2248914 635737 806097 810370

private theorem a65_ok : a65.gained 5535766877872212992 1000000 100000000 := by decide +kernel

private theorem a65_common : a65.commonGain 5535766877872212992 := by
  intro k s hk hs
  exact NewCarry.f32_42_42 ((show 76965 ≤ a65.t by decide +kernel).trans hk) hs _ _ _

theorem cut65 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 635737 806097 810370 2248914).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a65 rfl rfl rfl (by decide +kernel) a65_ok a65_common

private def a66 : Three.Data :=
  Gain.make 64 84 84 218264 190915 5535766877872212992 1167 85688 32363 2245704 634103 804025 808287

private theorem a66_ok : a66.gained 5535766877872212992 1000000 100000000 := by decide +kernel

private theorem a66_common : a66.commonGain 5535766877872212992 := by
  intro k s hk hs
  exact NewCarry.f32_42_42 ((show 76965 ≤ a66.t by decide +kernel).trans hk) hs _ _ _

theorem cut66 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 634103 804025 808287 2245704).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a66 rfl rfl rfl (by decide +kernel) a66_ok a66_common

private def a67 : Three.Data :=
  Gain.make 42 60 60 231183 188428 2914790543746 817 122398 16192 2239208 624234 791511 824681

private theorem a67_ok : a67.gained 2914790543746 1000000 100000000 := by decide +kernel

private theorem a67_common : a67.commonGain 2914790543746 := by
  intro k s hk hs
  exact NewCarry.f7_10_10 ((show 110224 ≤ a67.t by decide +kernel).trans hk) hs _ _ _

theorem cut67 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 624234 791511 824681 2239208).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a67 rfl rfl rfl (by decide +kernel) a67_ok a67_common

private def a68 : Three.Data :=
  Gain.make 36 66 66 276405 182312 7063451095379 853 117232 17410 2213613 597888 758106 868864

private theorem a68_ok : a68.gained 7063451095379 1000000 100000000 := by decide +kernel

private theorem a68_common : a68.commonGain 7063451095379 := by
  intro k s hk hs
  exact NewCarry.f6_11_11 ((show 106287 ≤ a68.t by decide +kernel).trans hk) hs _ _ _

theorem cut68 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 597888 758106 868864 2213613).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a68 rfl rfl rfl (by decide +kernel) a68_ok a68_common

private def a69 : Three.Data :=
  Gain.make 36 66 66 276405 182312 7063451095379 862 116008 17658 2200943 591646 750191 859793

private theorem a69_ok : a69.gained 7063451095379 1000000 100000000 := by decide +kernel

private theorem a69_common : a69.commonGain 7063451095379 := by
  intro k s hk hs
  exact NewCarry.f6_11_11 ((show 106287 ≤ a69.t by decide +kernel).trans hk) hs _ _ _

theorem cut69 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 591646 750191 859793 2200943).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a69 rfl rfl rfl (by decide +kernel) a69_ok a69_common

private def a70 : Three.Data :=
  Gain.make 44 52 52 203756 194332 3562786503193 735 136053 13374 2266110 653060 828062 794462

private theorem a70_ok : a70.gained 3562786503193 1000000 100000000 := by decide +kernel

private theorem a70_common : a70.commonGain 3562786503193 := by
  intro k s hk hs
  exact NewCarry.f11_13_13 ((show 120651 ≤ a70.t by decide +kernel).trans hk) hs _ _ _

theorem cut70 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 653060 828062 794462 2266110).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a70 rfl rfl rfl (by decide +kernel) a70_ok a70_common

private def a71 : Three.Data :=
  Gain.make 44 52 52 203756 194332 3562786503193 736 135868 13398 2264389 652172 826936 793382

private theorem a71_ok : a71.gained 3562786503193 1000000 100000000 := by decide +kernel

private theorem a71_common : a71.commonGain 3562786503193 := by
  intro k s hk hs
  exact NewCarry.f11_13_13 ((show 120651 ≤ a71.t by decide +kernel).trans hk) hs _ _ _

theorem cut71 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 652172 826936 793382 2264389).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a71 rfl rfl rfl (by decide +kernel) a71_ok a71_common

def rows : List Cut := [
  ⟨525546,869994,967205,2345624⟩,
  ⟨523635,866830,963688,2340731⟩,
  ⟨519854,860571,956730,2331051⟩,
  ⟨518730,858711,954662,2328174⟩,
  ⟨645160,818045,799424,2257979⟩,
  ⟨643014,815324,796765,2253795⟩,
  ⟨642302,814421,795883,2252406⟩,
  ⟨514137,890947,904511,2307330⟩,
  ⟨513697,890184,903737,2306210⟩,
  ⟨513258,889422,902964,2305093⟩,
  ⟨514468,896956,902686,2309439⟩,
  ⟨514055,896235,901961,2308387⟩,
  ⟨513642,895516,901237,2307337⟩,
  ⟨513230,894798,900514,2306289⟩,
  ⟨512819,894081,899793,2305242⟩,
  ⟨512408,893365,899072,2304197⟩,
  ⟨501959,875147,951197,2327209⟩,
  ⟨635737,806097,810370,2248914⟩,
  ⟨634103,804025,808287,2245704⟩,
  ⟨624234,791511,824681,2239208⟩,
  ⟨597888,758106,868864,2213613⟩,
  ⟨591646,750191,859793,2200943⟩,
  ⟨653060,828062,794462,2266110⟩,
  ⟨652172,826936,793382,2264389⟩]

theorem valid {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    Valid rows (levels n).a (levels n).b (levels n).d := by
  unfold Valid rows
  exact List.forall_mem_cons.mpr ⟨cut48 hn hn9,
    List.forall_mem_cons.mpr ⟨cut49 hn hn9,
    List.forall_mem_cons.mpr ⟨cut50 hn hn9,
    List.forall_mem_cons.mpr ⟨cut51 hn hn9,
    List.forall_mem_cons.mpr ⟨cut52 hn hn9,
    List.forall_mem_cons.mpr ⟨cut53 hn hn9,
    List.forall_mem_cons.mpr ⟨cut54 hn hn9,
    List.forall_mem_cons.mpr ⟨cut55 hn hn9,
    List.forall_mem_cons.mpr ⟨cut56 hn hn9,
    List.forall_mem_cons.mpr ⟨cut57 hn hn9,
    List.forall_mem_cons.mpr ⟨cut58 hn hn9,
    List.forall_mem_cons.mpr ⟨cut59 hn hn9,
    List.forall_mem_cons.mpr ⟨cut60 hn hn9,
    List.forall_mem_cons.mpr ⟨cut61 hn hn9,
    List.forall_mem_cons.mpr ⟨cut62 hn hn9,
    List.forall_mem_cons.mpr ⟨cut63 hn hn9,
    List.forall_mem_cons.mpr ⟨cut64 hn hn9,
    List.forall_mem_cons.mpr ⟨cut65 hn hn9,
    List.forall_mem_cons.mpr ⟨cut66 hn hn9,
    List.forall_mem_cons.mpr ⟨cut67 hn hn9,
    List.forall_mem_cons.mpr ⟨cut68 hn hn9,
    List.forall_mem_cons.mpr ⟨cut69 hn hn9,
    List.forall_mem_cons.mpr ⟨cut70 hn hn9,
    List.forall_mem_cons.mpr ⟨cut71 hn hn9,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Grid.StrongerFifthC
