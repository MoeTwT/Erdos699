module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry12_17_19
public import Erdos699.EightCarry12_24_35
public import Erdos699.EightCarry15_23_23
public import Erdos699.EightCarry4_5_5
public import Erdos699.EightCarry8_10_13
public import Erdos699.EightCarry8_11_16

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerFifthB
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a24 : Three.Data :=
  Gain.make 32 44 64 241399 153699 5244816 685 145984 11860 2296105 554743 888504 885238

private theorem a24_ok : a24.gained 5244816 1000000 100000000 := by decide +kernel

private theorem a24_common : a24.commonGain 5244816 := by
  intro k s hk hs
  exact NewCarry.f8_11_16 ((show 128695 ≤ a24.t by decide +kernel).trans hk) hs _ _ _

theorem cut24 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 554743 888504 885238 2296105).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a24 rfl rfl rfl (by decide +kernel) a24_ok a24_common

private def a25 : Three.Data :=
  Gain.make 32 44 64 241399 153699 5244816 686 145771 11883 2294216 553934 887209 883948

private theorem a25_ok : a25.gained 5244816 1000000 100000000 := by decide +kernel

private theorem a25_common : a25.commonGain 5244816 := by
  intro k s hk hs
  exact NewCarry.f8_11_16 ((show 128695 ≤ a25.t by decide +kernel).trans hk) hs _ _ _

theorem cut25 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 553934 887209 883948 2294216).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a25 rfl rfl rfl (by decide +kernel) a25_ok a25_common

private def a26 : Three.Data :=
  Gain.make 32 44 64 241399 153699 5244816 690 144926 11974 2286713 550723 882066 878824

private theorem a26_ok : a26.gained 5244816 1000000 100000000 := by decide +kernel

private theorem a26_common : a26.commonGain 5244816 := by
  intro k s hk hs
  exact NewCarry.f8_11_16 ((show 128695 ≤ a26.t by decide +kernel).trans hk) hs _ _ _

theorem cut26 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 550723 882066 878824 2286713).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a26 rfl rfl rfl (by decide +kernel) a26_ok a26_common

private def a27 : Three.Data :=
  Gain.make 32 44 64 241399 153699 5244816 692 144507 12019 2282995 549131 879516 876284

private theorem a27_ok : a27.gained 5244816 1000000 100000000 := by decide +kernel

private theorem a27_common : a27.commonGain 5244816 := by
  intro k s hk hs
  exact NewCarry.f8_11_16 ((show 128695 ≤ a27.t by decide +kernel).trans hk) hs _ _ _

theorem cut27 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 549131 879516 876284 2282995).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a27 rfl rfl rfl (by decide +kernel) a27_ok a27_common

private def a28 : Three.Data :=
  Gain.make 32 44 64 241399 153699 5244816 698 143265 12156 2271966 544411 871956 868751

private theorem a28_ok : a28.gained 5244816 1000000 100000000 := by decide +kernel

private theorem a28_common : a28.commonGain 5244816 := by
  intro k s hk hs
  exact NewCarry.f8_11_16 ((show 128695 ≤ a28.t by decide +kernel).trans hk) hs _ _ _

theorem cut28 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 544411 871956 868751 2271966).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a28 rfl rfl rfl (by decide +kernel) a28_ok a28_common

private def a29 : Three.Data :=
  Gain.make 32 44 64 241399 153699 5244816 700 142856 12201 2268332 542856 869465 866269

private theorem a29_ok : a29.gained 5244816 1000000 100000000 := by decide +kernel

private theorem a29_common : a29.commonGain 5244816 := by
  intro k s hk hs
  exact NewCarry.f8_11_16 ((show 128695 ≤ a29.t by decide +kernel).trans hk) hs _ _ _

theorem cut29 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 542856 869465 866269 2268332).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a29 rfl rfl rfl (by decide +kernel) a29_ok a29_common

private def a30 : Three.Data :=
  Gain.make 32 44 64 241399 153699 5244816 705 141842 12316 2259337 539006 863298 860125

private theorem a30_ok : a30.gained 5244816 1000000 100000000 := by decide +kernel

private theorem a30_common : a30.commonGain 5244816 := by
  intro k s hk hs
  exact NewCarry.f8_11_16 ((show 128695 ≤ a30.t by decide +kernel).trans hk) hs _ _ _

theorem cut30 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 539006 863298 860125 2259337).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a30 rfl rfl rfl (by decide +kernel) a30_ok a30_common

private def a31 : Three.Data :=
  Gain.make 32 44 64 241399 153699 5244816 706 141642 12339 2257553 538242 862075 858907

private theorem a31_ok : a31.gained 5244816 1000000 100000000 := by decide +kernel

private theorem a31_common : a31.commonGain 5244816 := by
  intro k s hk hs
  exact NewCarry.f8_11_16 ((show 128695 ≤ a31.t by decide +kernel).trans hk) hs _ _ _

theorem cut31 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 538242 862075 858907 2257553).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a31 rfl rfl rfl (by decide +kernel) a31_ok a31_common

private def a32 : Three.Data :=
  Gain.make 40 50 50 211320 192456 187809737929 701 142652 12153 2254891 641939 813960 800957

private theorem a32_ok : a32.gained 187809737929 1000000 100000000 := by decide +kernel

private theorem a32_common : a32.commonGain 187809737929 := by
  intro k s hk hs
  exact NewCarry.f4_5_5 ((show 128695 ≤ a32.t by decide +kernel).trans hk) hs _ _ _

theorem cut32 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 641939 813960 800957 2254891).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a32 rfl rfl rfl (by decide +kernel) a32_ok a32_common

private def a33 : Three.Data :=
  Gain.make 40 50 50 211320 192456 187809737929 702 142449 12176 2253103 641024 812801 799816

private theorem a33_ok : a33.gained 187809737929 1000000 100000000 := by decide +kernel

private theorem a33_common : a33.commonGain 187809737929 := by
  intro k s hk hs
  exact NewCarry.f4_5_5 ((show 128695 ≤ a33.t by decide +kernel).trans hk) hs _ _ _

theorem cut33 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 641024 812801 799816 2253103).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a33 rfl rfl rfl (by decide +kernel) a33_ok a33_common

private def a34 : Three.Data :=
  Gain.make 48 68 76 234134 176664 7137337028 942 106156 21765 2285979 615710 834545 858299

private theorem a34_ok : a34.gained 7137337028 1000000 100000000 := by decide +kernel

private theorem a34_common : a34.commonGain 7137337028 := by
  intro k s hk hs
  exact NewCarry.f12_17_19 ((show 93838 ≤ a34.t by decide +kernel).trans hk) hs _ _ _

theorem cut34 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 615710 834545 858299 2285979).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a34 rfl rfl rfl (by decide +kernel) a34_ok a34_common

private def a35 : Three.Data :=
  Gain.make 48 68 76 234134 176664 7137337028 943 106043 21796 2284615 615057 833660 857389

private theorem a35_ok : a35.gained 7137337028 1000000 100000000 := by decide +kernel

private theorem a35_common : a35.commonGain 7137337028 := by
  intro k s hk hs
  exact NewCarry.f12_17_19 ((show 93838 ≤ a35.t by decide +kernel).trans hk) hs _ _ _

theorem cut35 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 615057 833660 857389 2284615).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a35 rfl rfl rfl (by decide +kernel) a35_ok a35_common

private def a36 : Three.Data :=
  Gain.make 48 68 76 234134 176664 7137337028 951 105151 22044 2273809 609883 826647 850176

private theorem a36_ok : a36.gained 7137337028 1000000 100000000 := by decide +kernel

private theorem a36_common : a36.commonGain 7137337028 := by
  intro k s hk hs
  exact NewCarry.f12_17_19 ((show 93838 ≤ a36.t by decide +kernel).trans hk) hs _ _ _

theorem cut36 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 609883 826647 850176 2273809).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a36 rfl rfl rfl (by decide +kernel) a36_ok a36_common

private def a37 : Three.Data :=
  Gain.make 48 68 76 234134 176664 7137337028 953 104930 22107 2271136 608603 824912 848392

private theorem a37_ok : a37.gained 7137337028 1000000 100000000 := by decide +kernel

private theorem a37_common : a37.commonGain 7137337028 := by
  intro k s hk hs
  exact NewCarry.f12_17_19 ((show 93838 ≤ a37.t by decide +kernel).trans hk) hs _ _ _

theorem cut37 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 608603 824912 848392 2271136).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a37 rfl rfl rfl (by decide +kernel) a37_ok a37_common

private def a38 : Three.Data :=
  Gain.make 48 68 76 234134 176664 7137337028 959 104274 22294 2263183 604795 819751 843084

private theorem a38_ok : a38.gained 7137337028 1000000 100000000 := by decide +kernel

private theorem a38_common : a38.commonGain 7137337028 := by
  intro k s hk hs
  exact NewCarry.f12_17_19 ((show 93838 ≤ a38.t by decide +kernel).trans hk) hs _ _ _

theorem cut38 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 604795 819751 843084 2263183).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a38 rfl rfl rfl (by decide +kernel) a38_ok a38_common

private def a39 : Three.Data :=
  Gain.make 48 68 76 234134 176664 7137337028 962 103949 22388 2259244 602909 817194 840455

private theorem a39_ok : a39.gained 7137337028 1000000 100000000 := by decide +kernel

private theorem a39_common : a39.commonGain 7137337028 := by
  intro k s hk hs
  exact NewCarry.f12_17_19 ((show 93838 ≤ a39.t by decide +kernel).trans hk) hs _ _ _

theorem cut39 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 602909 817194 840455 2259244).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a39 rfl rfl rfl (by decide +kernel) a39_ok a39_common

private def a40 : Three.Data :=
  Gain.make 48 60 78 220751 165154 407317936 921 108576 20757 2278163 586318 867341 841292

private theorem a40_ok : a40.gained 407317936 1000000 100000000 := by decide +kernel

private theorem a40_common : a40.commonGain 407317936 := by
  intro k s hk hs
  exact NewCarry.f8_10_13 ((show 96866 ≤ a40.t by decide +kernel).trans hk) hs _ _ _

theorem cut40 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 586318 867341 841292 2278163).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a40 rfl rfl rfl (by decide +kernel) a40_ok a40_common

private def a41 : Three.Data :=
  Gain.make 48 60 78 220751 165154 407317936 923 108341 20818 2275394 585047 865461 839469

private theorem a41_ok : a41.gained 407317936 1000000 100000000 := by decide +kernel

private theorem a41_common : a41.commonGain 407317936 := by
  intro k s hk hs
  exact NewCarry.f8_10_13 ((show 96866 ≤ a41.t by decide +kernel).trans hk) hs _ _ _

theorem cut41 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 585047 865461 839469 2275394).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a41 rfl rfl rfl (by decide +kernel) a41_ok a41_common

private def a42 : Three.Data :=
  Gain.make 48 60 78 220751 165154 407317936 925 108107 20878 2272636 583782 863590 837654

private theorem a42_ok : a42.gained 407317936 1000000 100000000 := by decide +kernel

private theorem a42_common : a42.commonGain 407317936 := by
  intro k s hk hs
  exact NewCarry.f8_10_13 ((show 96866 ≤ a42.t by decide +kernel).trans hk) hs _ _ _

theorem cut42 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 583782 863590 837654 2272636).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a42 rfl rfl rfl (by decide +kernel) a42_ok a42_common

private def a43 : Three.Data :=
  Gain.make 48 60 78 220751 165154 407317936 928 107757 20969 2268522 581895 860798 834946

private theorem a43_ok : a43.gained 407317936 1000000 100000000 := by decide +kernel

private theorem a43_common : a43.commonGain 407317936 := by
  intro k s hk hs
  exact NewCarry.f8_10_13 ((show 96866 ≤ a43.t by decide +kernel).trans hk) hs _ _ _

theorem cut43 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 581895 860798 834946 2268522).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a43 rfl rfl rfl (by decide +kernel) a43_ok a43_common

private def a44 : Three.Data :=
  Gain.make 48 60 78 220751 165154 407317936 932 107295 21091 2263078 579398 857104 831362

private theorem a44_ok : a44.gained 407317936 1000000 100000000 := by decide +kernel

private theorem a44_common : a44.commonGain 407317936 := by
  intro k s hk hs
  exact NewCarry.f8_10_13 ((show 96866 ≤ a44.t by decide +kernel).trans hk) hs _ _ _

theorem cut44 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 579398 857104 831362 2263078).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a44 rfl rfl rfl (by decide +kernel) a44_ok a44_common

private def a45 : Three.Data :=
  Gain.make 60 92 92 242865 186520 1713614586884136704 1235 80970 35913 2231271 615383 780289 836523

private theorem a45_ok : a45.gained 1713614586884136704 1000000 100000000 := by decide +kernel

private theorem a45_common : a45.commonGain 1713614586884136704 := by
  intro k s hk hs
  exact NewCarry.f15_23_23 ((show 73180 ≤ a45.t by decide +kernel).trans hk) hs _ _ _

theorem cut45 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 615383 780289 836523 2231271).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a45 rfl rfl rfl (by decide +kernel) a45_ok a45_common

private def a46 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1367 73151 46128 2348577 526699 871903 969328

private theorem a46_ok : a46.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a46_common : a46.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a46.t by decide +kernel).trans hk) hs _ _ _

theorem cut46 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 526699 871903 969328 2348577).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a46 rfl rfl rfl (by decide +kernel) a46_ok a46_common

private def a47 : Three.Data :=
  Gain.make 48 96 140 320480 147907 11651433 1368 73098 46174 2347592 526314 871265 968619

private theorem a47_ok : a47.gained 11651433 1000000 100000000 := by decide +kernel

private theorem a47_common : a47.commonGain 11651433 := by
  intro k s hk hs
  exact NewCarry.f12_24_35 ((show 62872 ≤ a47.t by decide +kernel).trans hk) hs _ _ _

theorem cut47 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 526314 871265 968619 2347592).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a47 rfl rfl rfl (by decide +kernel) a47_ok a47_common

def rows : List Cut := [
  ⟨554743,888504,885238,2296105⟩,
  ⟨553934,887209,883948,2294216⟩,
  ⟨550723,882066,878824,2286713⟩,
  ⟨549131,879516,876284,2282995⟩,
  ⟨544411,871956,868751,2271966⟩,
  ⟨542856,869465,866269,2268332⟩,
  ⟨539006,863298,860125,2259337⟩,
  ⟨538242,862075,858907,2257553⟩,
  ⟨641939,813960,800957,2254891⟩,
  ⟨641024,812801,799816,2253103⟩,
  ⟨615710,834545,858299,2285979⟩,
  ⟨615057,833660,857389,2284615⟩,
  ⟨609883,826647,850176,2273809⟩,
  ⟨608603,824912,848392,2271136⟩,
  ⟨604795,819751,843084,2263183⟩,
  ⟨602909,817194,840455,2259244⟩,
  ⟨586318,867341,841292,2278163⟩,
  ⟨585047,865461,839469,2275394⟩,
  ⟨583782,863590,837654,2272636⟩,
  ⟨581895,860798,834946,2268522⟩,
  ⟨579398,857104,831362,2263078⟩,
  ⟨615383,780289,836523,2231271⟩,
  ⟨526699,871903,969328,2348577⟩,
  ⟨526314,871265,968619,2347592⟩]

theorem valid {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    Valid rows (levels n).a (levels n).b (levels n).d := by
  unfold Valid rows
  exact List.forall_mem_cons.mpr ⟨cut24 hn hn9,
    List.forall_mem_cons.mpr ⟨cut25 hn hn9,
    List.forall_mem_cons.mpr ⟨cut26 hn hn9,
    List.forall_mem_cons.mpr ⟨cut27 hn hn9,
    List.forall_mem_cons.mpr ⟨cut28 hn hn9,
    List.forall_mem_cons.mpr ⟨cut29 hn hn9,
    List.forall_mem_cons.mpr ⟨cut30 hn hn9,
    List.forall_mem_cons.mpr ⟨cut31 hn hn9,
    List.forall_mem_cons.mpr ⟨cut32 hn hn9,
    List.forall_mem_cons.mpr ⟨cut33 hn hn9,
    List.forall_mem_cons.mpr ⟨cut34 hn hn9,
    List.forall_mem_cons.mpr ⟨cut35 hn hn9,
    List.forall_mem_cons.mpr ⟨cut36 hn hn9,
    List.forall_mem_cons.mpr ⟨cut37 hn hn9,
    List.forall_mem_cons.mpr ⟨cut38 hn hn9,
    List.forall_mem_cons.mpr ⟨cut39 hn hn9,
    List.forall_mem_cons.mpr ⟨cut40 hn hn9,
    List.forall_mem_cons.mpr ⟨cut41 hn hn9,
    List.forall_mem_cons.mpr ⟨cut42 hn hn9,
    List.forall_mem_cons.mpr ⟨cut43 hn hn9,
    List.forall_mem_cons.mpr ⟨cut44 hn hn9,
    List.forall_mem_cons.mpr ⟨cut45 hn hn9,
    List.forall_mem_cons.mpr ⟨cut46 hn hn9,
    List.forall_mem_cons.mpr ⟨cut47 hn hn9,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Grid.StrongerFifthB
