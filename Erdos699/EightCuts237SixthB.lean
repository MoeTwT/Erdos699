module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry11_16_16
public import Erdos699.EightCarry12_17_17
public import Erdos699.EightCarry12_21_32
public import Erdos699.EightCarry14_22_28
public import Erdos699.EightCarry17_27_27
public import Erdos699.EightCarry3_5_5
public import Erdos699.EightCarry6_11_11
public import Erdos699.EightCarry8_13_13
public import Erdos699.EightCarry9_14_14

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerSixthB
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a24 : Three.Data :=
  Gain.make 28 44 56 258436 162218 3551277 633 157976 10115 2276198 568719 841307 886999

private theorem a24_ok : a24.gained 3551277 1000000 100000000 := by decide +kernel

private theorem a24_common : a24.commonGain 3551277 := by
  intro k s hk hs
  exact NewCarry.f14_22_28 ((show 139503 ≤ a24.t by decide +kernel).trans hk) hs _ _ _

theorem cut24 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 568719 841307 886999 2276198).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a24 rfl rfl rfl (by decide +kernel) a24_ok a24_common

private def a25 : Three.Data :=
  Gain.make 28 44 56 258436 162218 3551277 634 157727 10136 2274185 567822 839980 885600

private theorem a25_ok : a25.gained 3551277 1000000 100000000 := by decide +kernel

private theorem a25_common : a25.commonGain 3551277 := by
  intro k s hk hs
  exact NewCarry.f14_22_28 ((show 139503 ≤ a25.t by decide +kernel).trans hk) hs _ _ _

theorem cut25 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 567822 839980 885600 2274185).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a25 rfl rfl rfl (by decide +kernel) a25_ok a25_common

private def a26 : Three.Data :=
  Gain.make 28 44 56 258436 162218 3551277 640 156249 10261 2262240 562499 832105 877298

private theorem a26_ok : a26.gained 3551277 1000000 100000000 := by decide +kernel

private theorem a26_common : a26.commonGain 3551277 := by
  intro k s hk hs
  exact NewCarry.f14_22_28 ((show 139503 ≤ a26.t by decide +kernel).trans hk) hs _ _ _

theorem cut26 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 562499 832105 877298 2262240).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a26 rfl rfl rfl (by decide +kernel) a26_ok a26_common

private def a27 : Three.Data :=
  Gain.make 28 44 56 258436 162218 3551277 645 155037 10366 2252455 558138 825654 870497

private theorem a27_ok : a27.gained 3551277 1000000 100000000 := by decide +kernel

private theorem a27_common : a27.commonGain 3551277 := by
  intro k s hk hs
  exact NewCarry.f14_22_28 ((show 139503 ≤ a27.t by decide +kernel).trans hk) hs _ _ _

theorem cut27 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 558138 825654 870497 2252455).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a27 rfl rfl rfl (by decide +kernel) a27_ok a27_common

private def a28 : Three.Data :=
  Gain.make 28 44 56 258436 162218 3551277 646 154797 10387 2250517 557274 824376 869150

private theorem a28_ok : a28.gained 3551277 1000000 100000000 := by decide +kernel

private theorem a28_common : a28.commonGain 3551277 := by
  intro k s hk hs
  exact NewCarry.f14_22_28 ((show 139503 ≤ a28.t by decide +kernel).trans hk) hs _ _ _

theorem cut28 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 557274 824376 869150 2250517).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a28 rfl rfl rfl (by decide +kernel) a28_ok a28_common

private def a29 : Three.Data :=
  Gain.make 48 68 68 229856 188663 164912773234868 927 107873 20671 2240846 625673 793336 823733

private theorem a29_ok : a29.gained 164912773234868 1000000 100000000 := by decide +kernel

private theorem a29_common : a29.commonGain 164912773234868 := by
  intro k s hk hs
  exact NewCarry.f12_17_17 ((show 97044 ≤ a29.t by decide +kernel).trans hk) hs _ _ _

theorem cut29 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 625673 793336 823733 2240846).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a29 rfl rfl rfl (by decide +kernel) a29_ok a29_common

private def a30 : Three.Data :=
  Gain.make 48 68 68 229856 188663 164912773234868 928 107757 20701 2239509 624999 792481 822845

private theorem a30_ok : a30.gained 164912773234868 1000000 100000000 := by decide +kernel

private theorem a30_common : a30.commonGain 164912773234868 := by
  intro k s hk hs
  exact NewCarry.f12_17_17 ((show 97044 ≤ a30.t by decide +kernel).trans hk) hs _ _ _

theorem cut30 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 624999 792481 822845 2239509).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a30 rfl rfl rfl (by decide +kernel) a30_ok a30_common

private def a31 : Three.Data :=
  Gain.make 36 66 66 276405 182312 7063451095379 848 117923 17274 2220769 601414 762576 873987

private theorem a31_ok : a31.gained 7063451095379 1000000 100000000 := by decide +kernel

private theorem a31_common : a31.commonGain 7063451095379 := by
  intro k s hk hs
  exact NewCarry.f6_11_11 ((show 106287 ≤ a31.t by decide +kernel).trans hk) hs _ _ _

theorem cut31 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 601414 762576 873987 2220769).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a31 rfl rfl rfl (by decide +kernel) a31_ok a31_common

private def a32 : Three.Data :=
  Gain.make 36 66 66 276405 182312 7063451095379 850 117646 17328 2217897 599999 760782 871931

private theorem a32_ok : a32.gained 7063451095379 1000000 100000000 := by decide +kernel

private theorem a32_common : a32.commonGain 7063451095379 := by
  intro k s hk hs
  exact NewCarry.f6_11_11 ((show 106287 ≤ a32.t by decide +kernel).trans hk) hs _ _ _

theorem cut32 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 599999 760782 871931 2217897).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a32 rfl rfl rfl (by decide +kernel) a32_ok a32_common

private def a33 : Three.Data :=
  Gain.make 36 66 66 276405 182312 7063451095379 861 116143 17630 2202337 592333 751062 860791

private theorem a33_ok : a33.gained 7063451095379 1000000 100000000 := by decide +kernel

private theorem a33_common : a33.commonGain 7063451095379 := by
  intro k s hk hs
  exact NewCarry.f6_11_11 ((show 106287 ≤ a33.t by decide +kernel).trans hk) hs _ _ _

theorem cut33 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 592333 751062 860791 2202337).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a33 rfl rfl rfl (by decide +kernel) a33_ok a33_common

private def a34 : Three.Data :=
  Gain.make 44 64 64 234077 187928 12720883285668 868 115206 18183 2237643 622118 788829 827975

private theorem a34_ok : a34.gained 12720883285668 1000000 100000000 := by decide +kernel

private theorem a34_common : a34.commonGain 12720883285668 := by
  intro k s hk hs
  exact NewCarry.f11_16_16 ((show 103815 ≤ a34.t by decide +kernel).trans hk) hs _ _ _

theorem cut34 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 622118 788829 827975 2237643).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a34 rfl rfl rfl (by decide +kernel) a34_ok a34_common

private def a35 : Three.Data :=
  Gain.make 44 64 64 234077 187928 12720883285668 869 115073 18211 2236219 621402 787921 827022

private theorem a35_ok : a35.gained 12720883285668 1000000 100000000 := by decide +kernel

private theorem a35_common : a35.commonGain 12720883285668 := by
  intro k s hk hs
  exact NewCarry.f11_16_16 ((show 103815 ≤ a35.t by decide +kernel).trans hk) hs _ _ _

theorem cut35 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 621402 787921 827022 2236219).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a35 rfl rfl rfl (by decide +kernel) a35_ok a35_common

private def a36 : Three.Data :=
  Gain.make 36 56 56 245345 186150 127079637019 749 133510 13653 2230215 614151 778726 839582

private theorem a36_ok : a36.gained 127079637019 1000000 100000000 := by decide +kernel

private theorem a36_common : a36.commonGain 127079637019 := by
  intro k s hk hs
  exact NewCarry.f9_14_14 ((show 120651 ≤ a36.t by decide +kernel).trans hk) hs _ _ _

theorem cut36 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 614151 778726 839582 2230215).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a36 rfl rfl rfl (by decide +kernel) a36_ok a36_common

private def a37 : Three.Data :=
  Gain.make 36 56 56 245345 186150 127079637019 750 133332 13677 2228575 613332 777688 838463

private theorem a37_ok : a37.gained 127079637019 1000000 100000000 := by decide +kernel

private theorem a37_common : a37.commonGain 127079637019 := by
  intro k s hk hs
  exact NewCarry.f9_14_14 ((show 120651 ≤ a37.t by decide +kernel).trans hk) hs _ _ _

theorem cut37 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 613332 777688 838463 2228575).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a37 rfl rfl rfl (by decide +kernel) a37_ok a37_common

private def a38 : Three.Data :=
  Gain.make 32 52 52 253101 185062 17131234366 690 144926 11639 2223909 608694 771807 846275

private theorem a38_ok : a38.gained 17131234366 1000000 100000000 := by decide +kernel

private theorem a38_common : a38.commonGain 17131234366 := by
  intro k s hk hs
  exact NewCarry.f8_13_13 ((show 131297 ≤ a38.t by decide +kernel).trans hk) hs _ _ _

theorem cut38 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 608694 771807 846275 2223909).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a38 rfl rfl rfl (by decide +kernel) a38_ok a38_common

private def a39 : Three.Data :=
  Gain.make 32 52 52 253101 185062 17131234366 691 144716 11661 2222138 607813 770690 845050

private theorem a39_ok : a39.gained 17131234366 1000000 100000000 := by decide +kernel

private theorem a39_common : a39.commonGain 17131234366 := by
  intro k s hk hs
  exact NewCarry.f8_13_13 ((show 131297 ≤ a39.t by decide +kernel).trans hk) hs _ _ _

theorem cut39 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 607813 770690 845050 2222138).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a39 rfl rfl rfl (by decide +kernel) a39_ok a39_common

private def a40 : Three.Data :=
  Gain.make 36 60 60 257757 184454 625182895468 793 126102 15164 2219521 605295 767497 849640

private theorem a40_ok : a40.gained 625182895468 1000000 100000000 := by decide +kernel

private theorem a40_common : a40.commonGain 625182895468 := by
  intro k s hk hs
  exact NewCarry.f3_5_5 ((show 114463 ≤ a40.t by decide +kernel).trans hk) hs _ _ _

theorem cut40 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 605295 767497 849640 2219521).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a40 rfl rfl rfl (by decide +kernel) a40_ok a40_common

private def a41 : Three.Data :=
  Gain.make 36 60 60 257757 184454 625182895468 795 125785 15215 2216453 603772 765566 847503

private theorem a41_ok : a41.gained 625182895468 1000000 100000000 := by decide +kernel

private theorem a41_common : a41.commonGain 625182895468 := by
  intro k s hk hs
  exact NewCarry.f3_5_5 ((show 114463 ≤ a41.t by decide +kernel).trans hk) hs _ _ _

theorem cut41 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 603772 765566 847503 2216453).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a41 rfl rfl rfl (by decide +kernel) a41_ok a41_common

private def a42 : Three.Data :=
  Gain.make 48 84 128 292001 146501 912057 1268 78863 39510 2330379 520503 879979 938736

private theorem a42_ok : a42.gained 912057 1000000 100000000 := by decide +kernel

private theorem a42_common : a42.commonGain 912057 := by
  intro k s hk hs
  exact NewCarry.f12_21_32 ((show 68676 ≤ a42.t by decide +kernel).trans hk) hs _ _ _

theorem cut42 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 520503 879979 938736 2330379).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a42 rfl rfl rfl (by decide +kernel) a42_ok a42_common

private def a43 : Three.Data :=
  Gain.make 48 84 128 292001 146501 912057 1269 78801 39552 2329330 520093 879285 937997

private theorem a43_ok : a43.gained 912057 1000000 100000000 := by decide +kernel

private theorem a43_common : a43.commonGain 912057 := by
  intro k s hk hs
  exact NewCarry.f12_21_32 ((show 68676 ≤ a43.t by decide +kernel).trans hk) hs _ _ _

theorem cut43 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 520093 879285 937997 2329330).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a43 rfl rfl rfl (by decide +kernel) a43_ok a43_common

private def a44 : Three.Data :=
  Gain.make 48 84 128 292001 146501 912057 1270 78739 39594 2328284 519684 878593 937258

private theorem a44_ok : a44.gained 912057 1000000 100000000 := by decide +kernel

private theorem a44_common : a44.commonGain 912057 := by
  intro k s hk hs
  exact NewCarry.f12_21_32 ((show 68676 ≤ a44.t by decide +kernel).trans hk) hs _ _ _

theorem cut44 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 519684 878593 937258 2328284).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a44 rfl rfl rfl (by decide +kernel) a44_ok a44_common

private def a45 : Three.Data :=
  Gain.make 48 84 128 292001 146501 912057 1275 78430 39806 2323075 517646 875147 933583

private theorem a45_ok : a45.gained 912057 1000000 100000000 := by decide +kernel

private theorem a45_common : a45.commonGain 912057 := by
  intro k s hk hs
  exact NewCarry.f12_21_32 ((show 68676 ≤ a45.t by decide +kernel).trans hk) hs _ _ _

theorem cut45 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 517646 875147 933583 2323075).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a45 rfl rfl rfl (by decide +kernel) a45_ok a45_common

private def a46 : Three.Data :=
  Gain.make 68 108 108 248994 185626 2438631495565480296448 1440 69443 48355 2226253 611110 774870 842206

private theorem a46_ok : a46.gained 2438631495565480296448 1000000 100000000 := by decide +kernel

private theorem a46_common : a46.commonGain 2438631495565480296448 := by
  intro k s hk hs
  exact NewCarry.f17_27_27 ((show 62872 ≤ a46.t by decide +kernel).trans hk) hs _ _ _

theorem cut46 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 611110 774870 842206 2226253).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a46 rfl rfl rfl (by decide +kernel) a46_ok a46_common

private def a47 : Three.Data :=
  Gain.make 68 108 108 248994 185626 2438631495565480296448 1442 69347 48448 2224552 610262 773795 841038

private theorem a47_ok : a47.gained 2438631495565480296448 1000000 100000000 := by decide +kernel

private theorem a47_common : a47.commonGain 2438631495565480296448 := by
  intro k s hk hs
  exact NewCarry.f17_27_27 ((show 62872 ≤ a47.t by decide +kernel).trans hk) hs _ _ _

theorem cut47 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 610262 773795 841038 2224552).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a47 rfl rfl rfl (by decide +kernel) a47_ok a47_common

def rows : List Cut := [
  ⟨568719,841307,886999,2276198⟩,
  ⟨567822,839980,885600,2274185⟩,
  ⟨562499,832105,877298,2262240⟩,
  ⟨558138,825654,870497,2252455⟩,
  ⟨557274,824376,869150,2250517⟩,
  ⟨625673,793336,823733,2240846⟩,
  ⟨624999,792481,822845,2239509⟩,
  ⟨601414,762576,873987,2220769⟩,
  ⟨599999,760782,871931,2217897⟩,
  ⟨592333,751062,860791,2202337⟩,
  ⟨622118,788829,827975,2237643⟩,
  ⟨621402,787921,827022,2236219⟩,
  ⟨614151,778726,839582,2230215⟩,
  ⟨613332,777688,838463,2228575⟩,
  ⟨608694,771807,846275,2223909⟩,
  ⟨607813,770690,845050,2222138⟩,
  ⟨605295,767497,849640,2219521⟩,
  ⟨603772,765566,847503,2216453⟩,
  ⟨520503,879979,938736,2330379⟩,
  ⟨520093,879285,937997,2329330⟩,
  ⟨519684,878593,937258,2328284⟩,
  ⟨517646,875147,933583,2323075⟩,
  ⟨611110,774870,842206,2226253⟩,
  ⟨610262,773795,841038,2224552⟩]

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

end Erdos699.Peaks.Eight.Grid.StrongerSixthB
