module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry4_6_9
public import Erdos699.EightCarry5_7_10
public import Erdos699.EightCarry9_14_18

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerThird
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a0 : Three.Data :=
  Gain.make 36 56 72 257066 161533 71865111 787 127063 15630 2317782 584497 870017 913192

private theorem a0_ok : a0.gained 71865111 1000000 100000000 := by decide +kernel

private theorem a0_common : a0.commonGain 71865111 := by
  intro k s hk hs
  exact NewCarry.f9_14_18 ((show 109860 ≤ a0.t by decide +kernel).trans hk) hs _ _ _

theorem cut0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 584497 870017 913192 2317782).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a0 rfl rfl rfl (by decide +kernel) a0_ok a0_common

private def a1 : Three.Data :=
  Gain.make 36 56 72 257066 161533 71865111 796 125627 15865 2302883 577888 860180 902867

private theorem a1_ok : a1.gained 71865111 1000000 100000000 := by decide +kernel

private theorem a1_common : a1.commonGain 71865111 := by
  intro k s hk hs
  exact NewCarry.f9_14_18 ((show 109860 ≤ a1.t by decide +kernel).trans hk) hs _ _ _

theorem cut1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 577888 860180 902867 2302883).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a1 rfl rfl rfl (by decide +kernel) a1_ok a1_common

private def a2 : Three.Data :=
  Gain.make 36 56 72 257066 161533 71865111 799 125155 15944 2297991 575718 856950 899477

private theorem a2_ok : a2.gained 71865111 1000000 100000000 := by decide +kernel

private theorem a2_common : a2.commonGain 71865111 := by
  intro k s hk hs
  exact NewCarry.f9_14_18 ((show 109860 ≤ a2.t by decide +kernel).trans hk) hs _ _ _

theorem cut2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 575718 856950 899477 2297991).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a2 rfl rfl rfl (by decide +kernel) a2_ok a2_common

private def a3 : Three.Data :=
  Gain.make 36 56 72 257066 161533 71865111 803 124532 16050 2291526 572850 852682 894997

private theorem a3_ok : a3.gained 71865111 1000000 100000000 := by decide +kernel

private theorem a3_common : a3.commonGain 71865111 := by
  intro k s hk hs
  exact NewCarry.f9_14_18 ((show 109860 ≤ a3.t by decide +kernel).trans hk) hs _ _ _

theorem cut3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 572850 852682 894997 2291526).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a3 rfl rfl rfl (by decide +kernel) a3_ok a3_common

private def a4 : Three.Data :=
  Gain.make 36 56 72 257066 161533 71865111 806 124068 16129 2286718 570718 849508 891666

private theorem a4_ok : a4.gained 71865111 1000000 100000000 := by decide +kernel

private theorem a4_common : a4.commonGain 71865111 := by
  intro k s hk hs
  exact NewCarry.f9_14_18 ((show 109860 ≤ a4.t by decide +kernel).trans hk) hs _ _ _

theorem cut4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 570718 849508 891666 2286718).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a4 rfl rfl rfl (by decide +kernel) a4_ok a4_common

private def a5 : Three.Data :=
  Gain.make 36 56 72 257066 161533 71865111 809 123608 16209 2281947 568602 846358 888359

private theorem a5_ok : a5.gained 71865111 1000000 100000000 := by decide +kernel

private theorem a5_common : a5.commonGain 71865111 := by
  intro k s hk hs
  exact NewCarry.f9_14_18 ((show 109860 ≤ a5.t by decide +kernel).trans hk) hs _ _ _

theorem cut5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 568602 846358 888359 2281947).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a5 rfl rfl rfl (by decide +kernel) a5_ok a5_common

private def a6 : Three.Data :=
  Gain.make 36 56 72 257066 161533 71865111 812 123151 16289 2277211 566501 843231 885077

private theorem a6_ok : a6.gained 71865111 1000000 100000000 := by decide +kernel

private theorem a6_common : a6.commonGain 71865111 := by
  intro k s hk hs
  exact NewCarry.f9_14_18 ((show 109860 ≤ a6.t by decide +kernel).trans hk) hs _ _ _

theorem cut6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 566501 843231 885077 2277211).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a6 rfl rfl rfl (by decide +kernel) a6_ok a6_common

private def a7 : Three.Data :=
  Gain.make 36 56 72 257066 161533 71865111 815 122698 16369 2272510 564416 840127 881819

private theorem a7_ok : a7.gained 71865111 1000000 100000000 := by decide +kernel

private theorem a7_common : a7.commonGain 71865111 := by
  intro k s hk hs
  exact NewCarry.f9_14_18 ((show 109860 ≤ a7.t by decide +kernel).trans hk) hs _ _ _

theorem cut7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 564416 840127 881819 2272510).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a7 rfl rfl rfl (by decide +kernel) a7_ok a7_common

private def a8 : Three.Data :=
  Gain.make 36 56 72 257066 161533 71865111 822 121653 16556 2261673 559609 832972 874310

private theorem a8_ok : a8.gained 71865111 1000000 100000000 := by decide +kernel

private theorem a8_common : a8.commonGain 71865111 := by
  intro k s hk hs
  exact NewCarry.f9_14_18 ((show 109860 ≤ a8.t by decide +kernel).trans hk) hs _ _ _

theorem cut8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 559609 832972 874310 2261673).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a8 rfl rfl rfl (by decide +kernel) a8_ok a8_common

private def a9 : Three.Data :=
  Gain.make 16 24 36 258955 149869 534 372 268816 3789 2309672 537633 886215 905598

private theorem a9_ok : a9.gained 534 1000000 100000000 := by decide +kernel

private theorem a9_common : a9.commonGain 534 := by
  intro k s hk hs
  exact NewCarry.f4_6_9 ((show 237074 ≤ a9.t by decide +kernel).trans hk) hs _ _ _

theorem cut9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 537633 886215 905598 2309672).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a9 rfl rfl rfl (by decide +kernel) a9_ok a9_common

private def a10 : Three.Data :=
  Gain.make 16 24 36 258955 149869 534 373 268095 3802 2306161 536192 883839 903170

private theorem a10_ok : a10.gained 534 1000000 100000000 := by decide +kernel

private theorem a10_common : a10.commonGain 534 := by
  intro k s hk hs
  exact NewCarry.f4_6_9 ((show 237074 ≤ a10.t by decide +kernel).trans hk) hs _ _ _

theorem cut10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 536192 883839 903170 2306161).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a10 rfl rfl rfl (by decide +kernel) a10_ok a10_common

private def a11 : Three.Data :=
  Gain.make 16 24 36 258955 149869 534 375 266665 3827 2299194 533332 879125 898353

private theorem a11_ok : a11.gained 534 1000000 100000000 := by decide +kernel

private theorem a11_common : a11.commonGain 534 := by
  intro k s hk hs
  exact NewCarry.f4_6_9 ((show 237074 ≤ a11.t by decide +kernel).trans hk) hs _ _ _

theorem cut11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 533332 879125 898353 2299194).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a11 rfl rfl rfl (by decide +kernel) a11_ok a11_common

private def a12 : Three.Data :=
  Gain.make 16 24 36 258955 149869 534 376 265956 3839 2295739 531913 876787 895964

private theorem a12_ok : a12.gained 534 1000000 100000000 := by decide +kernel

private theorem a12_common : a12.commonGain 534 := by
  intro k s hk hs
  exact NewCarry.f4_6_9 ((show 237074 ≤ a12.t by decide +kernel).trans hk) hs _ _ _

theorem cut12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 531913 876787 895964 2295739).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a12 rfl rfl rfl (by decide +kernel) a12_ok a12_common

private def a13 : Three.Data :=
  Gain.make 16 24 36 258955 149869 534 377 265250 3851 2292302 530502 874462 893587

private theorem a13_ok : a13.gained 534 1000000 100000000 := by decide +kernel

private theorem a13_common : a13.commonGain 534 := by
  intro k s hk hs
  exact NewCarry.f4_6_9 ((show 237074 ≤ a13.t by decide +kernel).trans hk) hs _ _ _

theorem cut13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 530502 874462 893587 2292302).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a13 rfl rfl rfl (by decide +kernel) a13_ok a13_common

private def a14 : Three.Data :=
  Gain.make 16 24 36 258955 149869 534 378 264549 3864 2288883 529099 872148 891223

private theorem a14_ok : a14.gained 534 1000000 100000000 := by decide +kernel

private theorem a14_common : a14.commonGain 534 := by
  intro k s hk hs
  exact NewCarry.f4_6_9 ((show 237074 ≤ a14.t by decide +kernel).trans hk) hs _ _ _

theorem cut14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 529099 872148 891223 2288883).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a14 rfl rfl rfl (by decide +kernel) a14_ok a14_common

private def a15 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 423 236405 4834 2319399 567374 899269 902601

private theorem a15_ok : a15.gained 14022 1000000 100000000 := by decide +kernel

private theorem a15_common : a15.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a15.t by decide +kernel).trans hk) hs _ _ _

theorem cut15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 567374 899269 902601 2319399).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a15 rfl rfl rfl (by decide +kernel) a15_ok a15_common

private def a16 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 425 235293 4862 2313190 564704 895037 898353

private theorem a16_ok : a16.gained 14022 1000000 100000000 := by decide +kernel

private theorem a16_common : a16.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a16.t by decide +kernel).trans hk) hs _ _ _

theorem cut16 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 564704 895037 898353 2313190).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a16 rfl rfl rfl (by decide +kernel) a16_ok a16_common

private def a17 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 428 233643 4904 2303986 560746 888764 892056

private theorem a17_ok : a17.gained 14022 1000000 100000000 := by decide +kernel

private theorem a17_common : a17.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a17.t by decide +kernel).trans hk) hs _ _ _

theorem cut17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 560746 888764 892056 2303986).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a17 rfl rfl rfl (by decide +kernel) a17_ok a17_common

private def a18 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 430 232557 4932 2297921 558138 884630 887907

private theorem a18_ok : a18.gained 14022 1000000 100000000 := by decide +kernel

private theorem a18_common : a18.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a18.t by decide +kernel).trans hk) hs _ _ _

theorem cut18 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 558138 884630 887907 2297921).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a18 rfl rfl rfl (by decide +kernel) a18_ok a18_common

private def a19 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 433 230945 4975 2288928 554271 878501 881755

private theorem a19_ok : a19.gained 14022 1000000 100000000 := by decide +kernel

private theorem a19_common : a19.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a19.t by decide +kernel).trans hk) hs _ _ _

theorem cut19 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 554271 878501 881755 2288928).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a19 rfl rfl rfl (by decide +kernel) a19_ok a19_common

private def a20 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 435 229884 5004 2283002 551723 874462 877701

private theorem a20_ok : a20.gained 14022 1000000 100000000 := by decide +kernel

private theorem a20_common : a20.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a20.t by decide +kernel).trans hk) hs _ _ _

theorem cut20 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 551723 874462 877701 2283002).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a20 rfl rfl rfl (by decide +kernel) a20_ok a20_common

private def a21 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 437 228831 5032 2277130 549198 870459 873684

private theorem a21_ok : a21.gained 14022 1000000 100000000 := by decide +kernel

private theorem a21_common : a21.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a21.t by decide +kernel).trans hk) hs _ _ _

theorem cut21 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 549198 870459 873684 2277130).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a21 rfl rfl rfl (by decide +kernel) a21_ok a21_common

private def a22 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 439 227789 5061 2271312 546696 866494 869704

private theorem a22_ok : a22.gained 14022 1000000 100000000 := by decide +kernel

private theorem a22_common : a22.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a22.t by decide +kernel).trans hk) hs _ _ _

theorem cut22 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 546696 866494 869704 2271312).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a22 rfl rfl rfl (by decide +kernel) a22_ok a22_common

private def a23 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 440 227271 5075 2268423 545453 864525 867727

private theorem a23_ok : a23.gained 14022 1000000 100000000 := by decide +kernel

private theorem a23_common : a23.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a23.t by decide +kernel).trans hk) hs _ _ _

theorem cut23 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 545453 864525 867727 2268423).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a23 rfl rfl rfl (by decide +kernel) a23_ok a23_common

private def a24 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 441 226756 5090 2265547 544216 862564 865760

private theorem a24_ok : a24.gained 14022 1000000 100000000 := by decide +kernel

private theorem a24_common : a24.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a24.t by decide +kernel).trans hk) hs _ _ _

theorem cut24 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 544216 862564 865760 2265547).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a24 rfl rfl rfl (by decide +kernel) a24_ok a24_common

private def a25 : Three.Data :=
  Gain.make 20 28 40 243578 154789 14022 442 226243 5104 2262683 542985 860613 863801

private theorem a25_ok : a25.gained 14022 1000000 100000000 := by decide +kernel

private theorem a25_common : a25.commonGain 14022 := by
  intro k s hk hs
  exact NewCarry.f5_7_10 ((show 204745 ≤ a25.t by decide +kernel).trans hk) hs _ _ _

theorem cut25 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 542985 860613 863801 2262683).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a25 rfl rfl rfl (by decide +kernel) a25_ok a25_common

def rows : List Cut := [
  ⟨584497,870017,913192,2317782⟩,
  ⟨577888,860180,902867,2302883⟩,
  ⟨575718,856950,899477,2297991⟩,
  ⟨572850,852682,894997,2291526⟩,
  ⟨570718,849508,891666,2286718⟩,
  ⟨568602,846358,888359,2281947⟩,
  ⟨566501,843231,885077,2277211⟩,
  ⟨564416,840127,881819,2272510⟩,
  ⟨559609,832972,874310,2261673⟩,
  ⟨537633,886215,905598,2309672⟩,
  ⟨536192,883839,903170,2306161⟩,
  ⟨533332,879125,898353,2299194⟩,
  ⟨531913,876787,895964,2295739⟩,
  ⟨530502,874462,893587,2292302⟩,
  ⟨529099,872148,891223,2288883⟩,
  ⟨567374,899269,902601,2319399⟩,
  ⟨564704,895037,898353,2313190⟩,
  ⟨560746,888764,892056,2303986⟩,
  ⟨558138,884630,887907,2297921⟩,
  ⟨554271,878501,881755,2288928⟩,
  ⟨551723,874462,877701,2283002⟩,
  ⟨549198,870459,873684,2277130⟩,
  ⟨546696,866494,869704,2271312⟩,
  ⟨545453,864525,867727,2268423⟩,
  ⟨544216,862564,865760,2265547⟩,
  ⟨542985,860613,863801,2262683⟩]

theorem valid {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    Valid rows (levels n).a (levels n).b (levels n).d := by
  unfold Valid rows
  exact List.forall_mem_cons.mpr ⟨cut0 hn hn9,
    List.forall_mem_cons.mpr ⟨cut1 hn hn9,
    List.forall_mem_cons.mpr ⟨cut2 hn hn9,
    List.forall_mem_cons.mpr ⟨cut3 hn hn9,
    List.forall_mem_cons.mpr ⟨cut4 hn hn9,
    List.forall_mem_cons.mpr ⟨cut5 hn hn9,
    List.forall_mem_cons.mpr ⟨cut6 hn hn9,
    List.forall_mem_cons.mpr ⟨cut7 hn hn9,
    List.forall_mem_cons.mpr ⟨cut8 hn hn9,
    List.forall_mem_cons.mpr ⟨cut9 hn hn9,
    List.forall_mem_cons.mpr ⟨cut10 hn hn9,
    List.forall_mem_cons.mpr ⟨cut11 hn hn9,
    List.forall_mem_cons.mpr ⟨cut12 hn hn9,
    List.forall_mem_cons.mpr ⟨cut13 hn hn9,
    List.forall_mem_cons.mpr ⟨cut14 hn hn9,
    List.forall_mem_cons.mpr ⟨cut15 hn hn9,
    List.forall_mem_cons.mpr ⟨cut16 hn hn9,
    List.forall_mem_cons.mpr ⟨cut17 hn hn9,
    List.forall_mem_cons.mpr ⟨cut18 hn hn9,
    List.forall_mem_cons.mpr ⟨cut19 hn hn9,
    List.forall_mem_cons.mpr ⟨cut20 hn hn9,
    List.forall_mem_cons.mpr ⟨cut21 hn hn9,
    List.forall_mem_cons.mpr ⟨cut22 hn hn9,
    List.forall_mem_cons.mpr ⟨cut23 hn hn9,
    List.forall_mem_cons.mpr ⟨cut24 hn hn9,
    List.forall_mem_cons.mpr ⟨cut25 hn hn9,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Grid.StrongerThird
