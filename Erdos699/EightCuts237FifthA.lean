module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry10_15_22
public import Erdos699.EightCarry6_9_14
public import Erdos699.EightCarry8_13_20
public import Erdos699.EightCarry9_10_12
public import Erdos699.EightCarry9_13_21

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerFifthA
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a0 : Three.Data :=
  Gain.make 36 40 48 201319 175989 42115593 606 165015 9386 2297012 627061 878791 815337

private theorem a0_ok : a0.gained 42115593 1000000 100000000 := by decide +kernel

private theorem a0_common : a0.commonGain 42115593 := by
  intro k s hk hs
  exact NewCarry.f9_10_12 ((show 145301 ≤ a0.t by decide +kernel).trans hk) hs _ _ _

theorem cut0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 627061 878791 815337 2297012).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a0 rfl rfl rfl (by decide +kernel) a0_ok a0_common

private def a1 : Three.Data :=
  Gain.make 36 40 48 201319 175989 42115593 609 164202 9446 2290623 623972 874462 811320

private theorem a1_ok : a1.gained 42115593 1000000 100000000 := by decide +kernel

private theorem a1_common : a1.commonGain 42115593 := by
  intro k s hk hs
  exact NewCarry.f9_10_12 ((show 145301 ≤ a1.t by decide +kernel).trans hk) hs _ _ _

theorem cut1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 623972 874462 811320 2290623).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a1 rfl rfl rfl (by decide +kernel) a1_ok a1_common

private def a2 : Three.Data :=
  Gain.make 36 40 48 201319 175989 42115593 615 162600 9566 2278032 617885 865930 803405

private theorem a2_ok : a2.gained 42115593 1000000 100000000 := by decide +kernel

private theorem a2_common : a2.commonGain 42115593 := by
  intro k s hk hs
  exact NewCarry.f9_10_12 ((show 145301 ≤ a2.t by decide +kernel).trans hk) hs _ _ _

theorem cut2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 617885 865930 803405 2278032).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a2 rfl rfl rfl (by decide +kernel) a2_ok a2_common

private def a3 : Three.Data :=
  Gain.make 36 40 48 201319 175989 42115593 616 162336 9587 2275957 616882 864525 802101

private theorem a3_ok : a3.gained 42115593 1000000 100000000 := by decide +kernel

private theorem a3_common : a3.commonGain 42115593 := by
  intro k s hk hs
  exact NewCarry.f9_10_12 ((show 145301 ≤ a3.t by decide +kernel).trans hk) hs _ _ _

theorem cut3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 616882 864525 802101 2275957).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a3 rfl rfl rfl (by decide +kernel) a3_ok a3_common

private def a4 : Three.Data :=
  Gain.make 36 40 48 201319 175989 42115593 619 161549 9647 2269773 613892 860335 798214

private theorem a4_ok : a4.gained 42115593 1000000 100000000 := by decide +kernel

private theorem a4_common : a4.commonGain 42115593 := by
  intro k s hk hs
  exact NewCarry.f9_10_12 ((show 145301 ≤ a4.t by decide +kernel).trans hk) hs _ _ _

theorem cut4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 613892 860335 798214 2269773).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a4 rfl rfl rfl (by decide +kernel) a4_ok a4_common

private def a5 : Three.Data :=
  Gain.make 36 52 84 256360 145154 51840 849 117784 17976 2307707 518255 896091 899411

private theorem a5_ok : a5.gained 51840 1000000 100000000 := by decide +kernel

private theorem a5_common : a5.commonGain 51840 := by
  intro k s hk hs
  exact NewCarry.f9_13_21 ((show 104750 ≤ a5.t by decide +kernel).trans hk) hs _ _ _

theorem cut5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 518255 896091 899411 2307707).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a5 rfl rfl rfl (by decide +kernel) a5_ok a5_common

private def a6 : Three.Data :=
  Gain.make 36 52 84 256360 145154 51840 850 117646 18004 2306168 517646 895037 898353

private theorem a6_ok : a6.gained 51840 1000000 100000000 := by decide +kernel

private theorem a6_common : a6.commonGain 51840 := by
  intro k s hk hs
  exact NewCarry.f9_13_21 ((show 104750 ≤ a6.t by decide +kernel).trans hk) hs _ _ _

theorem cut6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 517646 895037 898353 2306168).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a6 rfl rfl rfl (by decide +kernel) a6_ok a6_common

private def a7 : Three.Data :=
  Gain.make 36 52 84 256360 145154 51840 851 117507 18032 2304633 517037 893985 897297

private theorem a7_ok : a7.gained 51840 1000000 100000000 := by decide +kernel

private theorem a7_common : a7.commonGain 51840 := by
  intro k s hk hs
  exact NewCarry.f9_13_21 ((show 104750 ≤ a7.t by decide +kernel).trans hk) hs _ _ _

theorem cut7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 517037 893985 897297 2304633).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a7 rfl rfl rfl (by decide +kernel) a7_ok a7_common

private def a8 : Three.Data :=
  Gain.make 36 52 84 256360 145154 51840 852 117369 18060 2303102 516430 892936 896244

private theorem a8_ok : a8.gained 51840 1000000 100000000 := by decide +kernel

private theorem a8_common : a8.commonGain 51840 := by
  intro k s hk hs
  exact NewCarry.f9_13_21 ((show 104750 ≤ a8.t by decide +kernel).trans hk) hs _ _ _

theorem cut8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 516430 892936 896244 2303102).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a8 rfl rfl rfl (by decide +kernel) a8_ok a8_common

private def a9 : Three.Data :=
  Gain.make 36 52 84 256360 145154 51840 853 117232 18089 2301575 515825 891889 895194

private theorem a9_ok : a9.gained 51840 1000000 100000000 := by decide +kernel

private theorem a9_common : a9.commonGain 51840 := by
  intro k s hk hs
  exact NewCarry.f9_13_21 ((show 104750 ≤ a9.t by decide +kernel).trans hk) hs _ _ _

theorem cut9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 515825 891889 895194 2301575).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a9 rfl rfl rfl (by decide +kernel) a9_ok a9_common

private def a10 : Three.Data :=
  Gain.make 36 52 84 256360 145154 51840 854 117095 18117 2300051 515221 890845 894145

private theorem a10_ok : a10.gained 51840 1000000 100000000 := by decide +kernel

private theorem a10_common : a10.commonGain 51840 := by
  intro k s hk hs
  exact NewCarry.f9_13_21 ((show 104750 ≤ a10.t by decide +kernel).trans hk) hs _ _ _

theorem cut10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 515221 890845 894145 2300051).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a10 rfl rfl rfl (by decide +kernel) a10_ok a10_common

private def a11 : Three.Data :=
  Gain.make 32 52 80 276599 146840 10156 808 123761 16390 2313706 519800 878791 917254

private theorem a11_ok : a11.gained 10156 1000000 100000000 := by decide +kernel

private theorem a11_common : a11.commonGain 10156 := by
  intro k s hk hs
  exact NewCarry.f8_13_20 ((show 109860 ≤ a11.t by decide +kernel).trans hk) hs _ _ _

theorem cut11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 519800 878791 917254 2313706).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a11 rfl rfl rfl (by decide +kernel) a11_ok a11_common

private def a12 : Three.Data :=
  Gain.make 32 52 80 276599 146840 10156 809 123608 16416 2312082 519158 877704 916120

private theorem a12_ok : a12.gained 10156 1000000 100000000 := by decide +kernel

private theorem a12_common : a12.commonGain 10156 := by
  intro k s hk hs
  exact NewCarry.f8_13_20 ((show 109860 ≤ a12.t by decide +kernel).trans hk) hs _ _ _

theorem cut12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 519158 877704 916120 2312082).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a12 rfl rfl rfl (by decide +kernel) a12_ok a12_common

private def a13 : Three.Data :=
  Gain.make 24 36 56 261204 147230 2932 571 175130 8433 2308760 525393 888245 904646

private theorem a13_ok : a13.gained 2932 1000000 100000000 := by decide +kernel

private theorem a13_common : a13.commonGain 2932 := by
  intro k s hk hs
  exact NewCarry.f6_9_14 ((show 155322 ≤ a13.t by decide +kernel).trans hk) hs _ _ _

theorem cut13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 525393 888245 904646 2308760).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a13 rfl rfl rfl (by decide +kernel) a13_ok a13_common

private def a14 : Three.Data :=
  Gain.make 24 36 56 261204 147230 2932 572 174824 8452 2306472 524474 886692 903065

private theorem a14_ok : a14.gained 2932 1000000 100000000 := by decide +kernel

private theorem a14_common : a14.commonGain 2932 := by
  intro k s hk hs
  exact NewCarry.f6_9_14 ((show 155322 ≤ a14.t by decide +kernel).trans hk) hs _ _ _

theorem cut14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 524474 886692 903065 2306472).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a14 rfl rfl rfl (by decide +kernel) a14_ok a14_common

private def a15 : Three.Data :=
  Gain.make 24 36 56 261204 147230 2932 573 174519 8471 2304192 523559 885144 901489

private theorem a15_ok : a15.gained 2932 1000000 100000000 := by decide +kernel

private theorem a15_common : a15.commonGain 2932 := by
  intro k s hk hs
  exact NewCarry.f6_9_14 ((show 155322 ≤ a15.t by decide +kernel).trans hk) hs _ _ _

theorem cut15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 523559 885144 901489 2304192).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a15 rfl rfl rfl (by decide +kernel) a15_ok a15_common

private def a16 : Three.Data :=
  Gain.make 24 36 56 261204 147230 2932 574 174215 8490 2301920 522647 883602 899918

private theorem a16_ok : a16.gained 2932 1000000 100000000 := by decide +kernel

private theorem a16_common : a16.commonGain 2932 := by
  intro k s hk hs
  exact NewCarry.f6_9_14 ((show 155322 ≤ a16.t by decide +kernel).trans hk) hs _ _ _

theorem cut16 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 522647 883602 899918 2301920).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a16 rfl rfl rfl (by decide +kernel) a16_ok a16_common

private def a17 : Three.Data :=
  Gain.make 24 36 56 261204 147230 2932 575 173912 8509 2299656 521738 882066 898353

private theorem a17_ok : a17.gained 2932 1000000 100000000 := by decide +kernel

private theorem a17_common : a17.commonGain 2932 := by
  intro k s hk hs
  exact NewCarry.f6_9_14 ((show 155322 ≤ a17.t by decide +kernel).trans hk) hs _ _ _

theorem cut17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 521738 882066 898353 2299656).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a17 rfl rfl rfl (by decide +kernel) a17_ok a17_common

private def a18 : Three.Data :=
  Gain.make 24 36 56 261204 147230 2932 576 173610 8528 2297400 520832 880534 896793

private theorem a18_ok : a18.gained 2932 1000000 100000000 := by decide +kernel

private theorem a18_common : a18.commonGain 2932 := by
  intro k s hk hs
  exact NewCarry.f6_9_14 ((show 155322 ≤ a18.t by decide +kernel).trans hk) hs _ _ _

theorem cut18 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 520832 880534 896793 2297400).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a18 rfl rfl rfl (by decide +kernel) a18_ok a18_common

private def a19 : Three.Data :=
  Gain.make 40 60 88 257610 151550 7515677 934 107065 21427 2288379 535330 868844 889697

private theorem a19_ok : a19.gained 7515677 1000000 100000000 := by decide +kernel

private theorem a19_common : a19.commonGain 7515677 := by
  intro k s hk hs
  exact NewCarry.f10_15_22 ((show 95835 ≤ a19.t by decide +kernel).trans hk) hs _ _ _

theorem cut19 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 535330 868844 889697 2288379).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a19 rfl rfl rfl (by decide +kernel) a19_ok a19_common

private def a20 : Three.Data :=
  Gain.make 40 60 88 257610 151550 7515677 935 106950 21458 2287001 534758 867915 888745

private theorem a20_ok : a20.gained 7515677 1000000 100000000 := by decide +kernel

private theorem a20_common : a20.commonGain 7515677 := by
  intro k s hk hs
  exact NewCarry.f10_15_22 ((show 95835 ≤ a20.t by decide +kernel).trans hk) hs _ _ _

theorem cut20 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 534758 867915 888745 2287001).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a20 rfl rfl rfl (by decide +kernel) a20_ok a20_common

private def a21 : Three.Data :=
  Gain.make 40 60 88 257610 151550 7515677 936 106836 21489 2285626 534187 866988 887796

private theorem a21_ok : a21.gained 7515677 1000000 100000000 := by decide +kernel

private theorem a21_common : a21.commonGain 7515677 := by
  intro k s hk hs
  exact NewCarry.f10_15_22 ((show 95835 ≤ a21.t by decide +kernel).trans hk) hs _ _ _

theorem cut21 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 534187 866988 887796 2285626).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a21 rfl rfl rfl (by decide +kernel) a21_ok a21_common

private def a22 : Three.Data :=
  Gain.make 40 60 88 257610 151550 7515677 937 106722 21519 2284254 533616 866062 886848

private theorem a22_ok : a22.gained 7515677 1000000 100000000 := by decide +kernel

private theorem a22_common : a22.commonGain 7515677 := by
  intro k s hk hs
  exact NewCarry.f10_15_22 ((show 95835 ≤ a22.t by decide +kernel).trans hk) hs _ _ _

theorem cut22 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 533616 866062 886848 2284254).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a22 rfl rfl rfl (by decide +kernel) a22_ok a22_common

private def a23 : Three.Data :=
  Gain.make 40 60 88 257610 151550 7515677 938 106608 21550 2282885 533048 865139 885903

private theorem a23_ok : a23.gained 7515677 1000000 100000000 := by decide +kernel

private theorem a23_common : a23.commonGain 7515677 := by
  intro k s hk hs
  exact NewCarry.f10_15_22 ((show 95835 ≤ a23.t by decide +kernel).trans hk) hs _ _ _

theorem cut23 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 533048 865139 885903 2282885).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a23 rfl rfl rfl (by decide +kernel) a23_ok a23_common

def rows : List Cut := [
  ⟨627061,878791,815337,2297012⟩,
  ⟨623972,874462,811320,2290623⟩,
  ⟨617885,865930,803405,2278032⟩,
  ⟨616882,864525,802101,2275957⟩,
  ⟨613892,860335,798214,2269773⟩,
  ⟨518255,896091,899411,2307707⟩,
  ⟨517646,895037,898353,2306168⟩,
  ⟨517037,893985,897297,2304633⟩,
  ⟨516430,892936,896244,2303102⟩,
  ⟨515825,891889,895194,2301575⟩,
  ⟨515221,890845,894145,2300051⟩,
  ⟨519800,878791,917254,2313706⟩,
  ⟨519158,877704,916120,2312082⟩,
  ⟨525393,888245,904646,2308760⟩,
  ⟨524474,886692,903065,2306472⟩,
  ⟨523559,885144,901489,2304192⟩,
  ⟨522647,883602,899918,2301920⟩,
  ⟨521738,882066,898353,2299656⟩,
  ⟨520832,880534,896793,2297400⟩,
  ⟨535330,868844,889697,2288379⟩,
  ⟨534758,867915,888745,2287001⟩,
  ⟨534187,866988,887796,2285626⟩,
  ⟨533616,866062,886848,2284254⟩,
  ⟨533048,865139,885903,2282885⟩]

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
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Grid.StrongerFifthA
