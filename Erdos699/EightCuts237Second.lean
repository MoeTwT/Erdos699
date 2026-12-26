module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry3_7_11
public import Erdos699.EightCarry7_12_18
public import Erdos699.EightCarry7_8_12
public import Erdos699.EightCarry7_9_9

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerSecond
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a0 : Three.Data :=
  Gain.make 42 48 72 213629 154950 71252218 815 122698 16225 2254723 552146 886801 826705

private theorem a0_ok : a0.gained 71252218 1000000 100000000 := by decide +kernel

private theorem a0_common : a0.commonGain 71252218 := by
  intro k s hk hs
  exact NewCarry.f7_8_12 ((show 111217 ≤ a0.t by decide +kernel).trans hk) hs _ _ _

theorem cut0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 552146 886801 826705 2254723).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a0 rfl rfl rfl (by decide +kernel) a0_ok a0_common

private def a1 : Three.Data :=
  Gain.make 42 48 72 213629 154950 71252218 818 122248 16305 2250121 550121 883548 823673

private theorem a1_ok : a1.gained 71252218 1000000 100000000 := by decide +kernel

private theorem a1_common : a1.commonGain 71252218 := by
  intro k s hk hs
  exact NewCarry.f7_8_12 ((show 111217 ≤ a1.t by decide +kernel).trans hk) hs _ _ _

theorem cut1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 550121 883548 823673 2250121).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a1 rfl rfl rfl (by decide +kernel) a1_ok a1_common

private def a2 : Three.Data :=
  Gain.make 42 48 72 213629 154950 71252218 820 121950 16358 2247072 548779 881393 821664

private theorem a2_ok : a2.gained 71252218 1000000 100000000 := by decide +kernel

private theorem a2_common : a2.commonGain 71252218 := by
  intro k s hk hs
  exact NewCarry.f7_8_12 ((show 111217 ≤ a2.t by decide +kernel).trans hk) hs _ _ _

theorem cut2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 548779 881393 821664 2247072).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a2 rfl rfl rfl (by decide +kernel) a2_ok a2_common

private def a3 : Three.Data :=
  Gain.make 42 48 72 213629 154950 71252218 821 121801 16385 2245553 548111 880320 820664

private theorem a3_ok : a3.gained 71252218 1000000 100000000 := by decide +kernel

private theorem a3_common : a3.commonGain 71252218 := by
  intro k s hk hs
  exact NewCarry.f7_8_12 ((show 111217 ≤ a3.t by decide +kernel).trans hk) hs _ _ _

theorem cut3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 548111 880320 820664 2245553).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a3 rfl rfl rfl (by decide +kernel) a3_ok a3_common

private def a4 : Three.Data :=
  Gain.make 42 48 72 213629 154950 71252218 822 121653 16412 2244038 547444 879249 819665

private theorem a4_ok : a4.gained 71252218 1000000 100000000 := by decide +kernel

private theorem a4_common : a4.commonGain 71252218 := by
  intro k s hk hs
  exact NewCarry.f7_8_12 ((show 111217 ≤ a4.t by decide +kernel).trans hk) hs _ _ _

theorem cut4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 547444 879249 819665 2244038).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a4 rfl rfl rfl (by decide +kernel) a4_ok a4_common

private def a5 : Three.Data :=
  Gain.make 42 72 108 286287 147889 267676 1075 93022 28748 2337030 530231 884630 940137

private theorem a5_ok : a5.gained 267676 1000000 100000000 := by decide +kernel

private theorem a5_common : a5.commonGain 267676 := by
  intro k s hk hs
  exact NewCarry.f7_12_18 ((show 81157 ≤ a5.t by decide +kernel).trans hk) hs _ _ _

theorem cut5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 530231 884630 940137 2337030).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a5 rfl rfl rfl (by decide +kernel) a5_ok a5_common

private def a6 : Three.Data :=
  Gain.make 42 72 108 286287 147889 267676 1077 92849 28820 2334547 529246 882987 938391

private theorem a6_ok : a6.gained 267676 1000000 100000000 := by decide +kernel

private theorem a6_common : a6.commonGain 267676 := by
  intro k s hk hs
  exact NewCarry.f7_12_18 ((show 81157 ≤ a6.t by decide +kernel).trans hk) hs _ _ _

theorem cut6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 529246 882987 938391 2334547).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a6 rfl rfl rfl (by decide +kernel) a6_ok a6_common

private def a7 : Three.Data :=
  Gain.make 42 72 108 286287 147889 267676 1081 92505 28964 2329609 527288 879720 934919

private theorem a7_ok : a7.gained 267676 1000000 100000000 := by decide +kernel

private theorem a7_common : a7.commonGain 267676 := by
  intro k s hk hs
  exact NewCarry.f7_12_18 ((show 81157 ≤ a7.t by decide +kernel).trans hk) hs _ _ _

theorem cut7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 527288 879720 934919 2329609).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a7 rfl rfl rfl (by decide +kernel) a7_ok a7_common

private def a8 : Three.Data :=
  Gain.make 42 72 108 286287 147889 267676 1084 92249 29072 2325930 525829 877285 932331

private theorem a8_ok : a8.gained 267676 1000000 100000000 := by decide +kernel

private theorem a8_common : a8.commonGain 267676 := by
  intro k s hk hs
  exact NewCarry.f7_12_18 ((show 81157 ≤ a8.t by decide +kernel).trans hk) hs _ _ _

theorem cut8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 525829 877285 932331 2325930).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a8 rfl rfl rfl (by decide +kernel) a8_ok a8_common

private def a9 : Three.Data :=
  Gain.make 42 72 108 286287 147889 267676 1086 92080 29144 2323488 524860 875669 930614

private theorem a9_ok : a9.gained 267676 1000000 100000000 := by decide +kernel

private theorem a9_common : a9.commonGain 267676 := by
  intro k s hk hs
  exact NewCarry.f7_12_18 ((show 81157 ≤ a9.t by decide +kernel).trans hk) hs _ _ _

theorem cut9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 524860 875669 930614 2323488).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a9 rfl rfl rfl (by decide +kernel) a9_ok a9_common

private def a10 : Three.Data :=
  Gain.make 42 72 108 286287 147889 267676 1089 91826 29252 2319842 523414 873257 928051

private theorem a10_ok : a10.gained 267676 1000000 100000000 := by decide +kernel

private theorem a10_common : a10.commonGain 267676 := by
  intro k s hk hs
  exact NewCarry.f7_12_18 ((show 81157 ≤ a10.t by decide +kernel).trans hk) hs _ _ _

theorem cut10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 523414 873257 928051 2319842).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a10 rfl rfl rfl (by decide +kernel) a10_ok a10_common

private def a11 : Three.Data :=
  Gain.make 42 72 108 286287 147889 267676 1091 91658 29324 2317423 522455 871656 926349

private theorem a11_ok : a11.gained 267676 1000000 100000000 := by decide +kernel

private theorem a11_common : a11.commonGain 267676 := by
  intro k s hk hs
  exact NewCarry.f7_12_18 ((show 81157 ≤ a11.t by decide +kernel).trans hk) hs _ _ _

theorem cut11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 522455 871656 926349 2317423).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a11 rfl rfl rfl (by decide +kernel) a11_ok a11_common

private def a12 : Three.Data :=
  Gain.make 42 72 108 286287 147889 267676 1094 91406 29433 2313810 521022 869266 923809

private theorem a12_ok : a12.gained 267676 1000000 100000000 := by decide +kernel

private theorem a12_common : a12.commonGain 267676 := by
  intro k s hk hs
  exact NewCarry.f7_12_18 ((show 81157 ≤ a12.t by decide +kernel).trans hk) hs _ _ _

theorem cut12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 521022 869266 923809 2313810).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a12 rfl rfl rfl (by decide +kernel) a12_ok a12_common

private def a13 : Three.Data :=
  Gain.make 18 42 66 370341 141275 29 606 165015 9702 2368353 495048 878791 1000000

private theorem a13_ok : a13.gained 29 1000000 100000000 := by decide +kernel

private theorem a13_common : a13.commonGain 29 := by
  intro k s hk hs
  exact NewCarry.f3_7_11 ((show 142995 ≤ a13.t by decide +kernel).trans hk) hs _ _ _

theorem cut13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 495048 878791 1000000 2368353).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a13 rfl rfl rfl (by decide +kernel) a13_ok a13_common

private def a14 : Three.Data :=
  Gain.make 18 42 66 370341 141275 29 607 164743 9723 2366099 494232 877343 998992

private theorem a14_ok : a14.gained 29 1000000 100000000 := by decide +kernel

private theorem a14_common : a14.commonGain 29 := by
  intro k s hk hs
  exact NewCarry.f3_7_11 ((show 142995 ≤ a14.t by decide +kernel).trans hk) hs _ _ _

theorem cut14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 494232 877343 998992 2366099).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a14 rfl rfl rfl (by decide +kernel) a14_ok a14_common

private def a15 : Three.Data :=
  Gain.make 18 42 66 370341 141275 29 608 164472 9744 2363852 493420 875900 997349

private theorem a15_ok : a15.gained 29 1000000 100000000 := by decide +kernel

private theorem a15_common : a15.commonGain 29 := by
  intro k s hk hs
  exact NewCarry.f3_7_11 ((show 142995 ≤ a15.t by decide +kernel).trans hk) hs _ _ _

theorem cut15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 493420 875900 997349 2363852).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a15 rfl rfl rfl (by decide +kernel) a15_ok a15_common

private def a16 : Three.Data :=
  Gain.make 18 42 66 370341 141275 29 609 164202 9764 2361613 492609 874462 995712

private theorem a16_ok : a16.gained 29 1000000 100000000 := by decide +kernel

private theorem a16_common : a16.commonGain 29 := by
  intro k s hk hs
  exact NewCarry.f3_7_11 ((show 142995 ≤ a16.t by decide +kernel).trans hk) hs _ _ _

theorem cut16 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 492609 874462 995712 2361613).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a16 rfl rfl rfl (by decide +kernel) a16_ok a16_common

private def a17 : Three.Data :=
  Gain.make 42 54 54 215287 191556 510362738788 746 134047 13745 2263168 643430 815852 812853

private theorem a17_ok : a17.gained 510362738788 1000000 100000000 := by decide +kernel

private theorem a17_common : a17.commonGain 510362738788 := by
  intro k s hk hs
  exact NewCarry.f7_9_9 ((show 120115 ≤ a17.t by decide +kernel).trans hk) hs _ _ _

theorem cut17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 643430 815852 812853 2263168).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a17 rfl rfl rfl (by decide +kernel) a17_ok a17_common

private def a18 : Three.Data :=
  Gain.make 42 54 54 215287 191556 510362738788 749 133510 13818 2258108 640853 812584 809597

private theorem a18_ok : a18.gained 510362738788 1000000 100000000 := by decide +kernel

private theorem a18_common : a18.commonGain 510362738788 := by
  intro k s hk hs
  exact NewCarry.f7_9_9 ((show 120115 ≤ a18.t by decide +kernel).trans hk) hs _ _ _

theorem cut18 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 640853 812584 809597 2258108).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a18 rfl rfl rfl (by decide +kernel) a18_ok a18_common

private def a19 : Three.Data :=
  Gain.make 42 54 54 215287 191556 510362738788 751 133154 13867 2254758 639146 810420 807441

private theorem a19_ok : a19.gained 510362738788 1000000 100000000 := by decide +kernel

private theorem a19_common : a19.commonGain 510362738788 := by
  intro k s hk hs
  exact NewCarry.f7_9_9 ((show 120115 ≤ a19.t by decide +kernel).trans hk) hs _ _ _

theorem cut19 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 639146 810420 807441 2254758).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a19 rfl rfl rfl (by decide +kernel) a19_ok a19_common

private def a20 : Three.Data :=
  Gain.make 42 54 54 215287 191556 510362738788 752 132977 13891 2253089 638296 809342 806367

private theorem a20_ok : a20.gained 510362738788 1000000 100000000 := by decide +kernel

private theorem a20_common : a20.commonGain 510362738788 := by
  intro k s hk hs
  exact NewCarry.f7_9_9 ((show 120115 ≤ a20.t by decide +kernel).trans hk) hs _ _ _

theorem cut20 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 638296 809342 806367 2253089).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a20 rfl rfl rfl (by decide +kernel) a20_ok a20_common

def rows : List Cut := [
  ⟨552146,886801,826705,2254723⟩,
  ⟨550121,883548,823673,2250121⟩,
  ⟨548779,881393,821664,2247072⟩,
  ⟨548111,880320,820664,2245553⟩,
  ⟨547444,879249,819665,2244038⟩,
  ⟨530231,884630,940137,2337030⟩,
  ⟨529246,882987,938391,2334547⟩,
  ⟨527288,879720,934919,2329609⟩,
  ⟨525829,877285,932331,2325930⟩,
  ⟨524860,875669,930614,2323488⟩,
  ⟨523414,873257,928051,2319842⟩,
  ⟨522455,871656,926349,2317423⟩,
  ⟨521022,869266,923809,2313810⟩,
  ⟨495048,878791,1000000,2368353⟩,
  ⟨494232,877343,998992,2366099⟩,
  ⟨493420,875900,997349,2363852⟩,
  ⟨492609,874462,995712,2361613⟩,
  ⟨643430,815852,812853,2263168⟩,
  ⟨640853,812584,809597,2258108⟩,
  ⟨639146,810420,807441,2254758⟩,
  ⟨638296,809342,806367,2253089⟩]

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
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Grid.StrongerSecond
