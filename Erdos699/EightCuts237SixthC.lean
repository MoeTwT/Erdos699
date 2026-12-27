module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry10_14_14
public import Erdos699.EightCarry11_18_27
public import Erdos699.EightCarry16_22_22
public import Erdos699.EightCarry18_26_26
public import Erdos699.EightCarry19_28_28
public import Erdos699.EightCarry34_52_52
public import Erdos699.EightCarry9_15_22
public import Erdos699.EightCarry9_18_28

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerSixthC
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a48 : Three.Data :=
  Gain.make 76 112 112 236211 187572 52043625442527166857216 1513 66092 53537 2237835 621281 787767 831259

private theorem a48_ok : a48.gained 52043625442527166857216 1000000 100000000 := by decide +kernel

private theorem a48_common : a48.commonGain 52043625442527166857216 := by
  intro k s hk hs
  exact NewCarry.f19_28_28 ((show 59518 ≤ a48.t by decide +kernel).trans hk) hs _ _ _

theorem cut48 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 621281 787767 831259 2237835).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a48 rfl rfl rfl (by decide +kernel) a48_ok a48_common

private def a49 : Three.Data :=
  Gain.make 76 112 112 236211 187572 52043625442527166857216 1514 66049 53585 2237017 620870 787246 830710

private theorem a49_ok : a49.gained 52043625442527166857216 1000000 100000000 := by decide +kernel

private theorem a49_common : a49.commonGain 52043625442527166857216 := by
  intro k s hk hs
  exact NewCarry.f19_28_28 ((show 59518 ≤ a49.t by decide +kernel).trans hk) hs _ _ _

theorem cut49 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 620870 787246 830710 2237017).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a49 rfl rfl rfl (by decide +kernel) a49_ok a49_common

private def a50 : Three.Data :=
  Gain.make 76 112 112 236211 187572 52043625442527166857216 1515 66005 53635 2236201 620461 786727 830161

private theorem a50_ok : a50.gained 52043625442527166857216 1000000 100000000 := by decide +kernel

private theorem a50_common : a50.commonGain 52043625442527166857216 := by
  intro k s hk hs
  exact NewCarry.f19_28_28 ((show 59518 ≤ a50.t by decide +kernel).trans hk) hs _ _ _

theorem cut50 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 620461 786727 830161 2236201).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a50 rfl rfl rfl (by decide +kernel) a50_ok a50_common

private def a51 : Three.Data :=
  Gain.make 76 112 112 236211 187572 52043625442527166857216 1516 65962 53683 2235385 620051 786208 829614

private theorem a51_ok : a51.gained 52043625442527166857216 1000000 100000000 := by decide +kernel

private theorem a51_common : a51.commonGain 52043625442527166857216 := by
  intro k s hk hs
  exact NewCarry.f19_28_28 ((show 59518 ≤ a51.t by decide +kernel).trans hk) hs _ _ _

theorem cut51 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 620051 786208 829614 2235385).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a51 rfl rfl rfl (by decide +kernel) a51_ok a51_common

private def a52 : Three.Data :=
  Gain.make 32 44 44 225217 189521 3098195072 604 165561 9104 2242855 629138 797729 818037

private theorem a52_ok : a52.gained 3098195072 1000000 100000000 := by decide +kernel

private theorem a52_common : a52.commonGain 3098195072 := by
  intro k s hk hs
  exact NewCarry.f16_22_22 ((show 148804 ≤ a52.t by decide +kernel).trans hk) hs _ _ _

theorem cut52 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 629138 797729 818037 2242855).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a52 rfl rfl rfl (by decide +kernel) a52_ok a52_common

private def a53 : Three.Data :=
  Gain.make 32 44 44 225217 189521 3098195072 605 165288 9124 2240801 628098 796410 816685

private theorem a53_ok : a53.gained 3098195072 1000000 100000000 := by decide +kernel

private theorem a53_common : a53.commonGain 3098195072 := by
  intro k s hk hs
  exact NewCarry.f16_22_22 ((show 148804 ≤ a53.t by decide +kernel).trans hk) hs _ _ _

theorem cut53 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 628098 796410 816685 2240801).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a53 rfl rfl rfl (by decide +kernel) a53_ok a53_common

private def a54 : Three.Data :=
  Gain.make 72 104 104 232951 188120 2420913210830811037696 1412 70820 46792 2238917 623228 790236 827096

private theorem a54_ok : a54.gained 2420913210830811037696 1000000 100000000 := by decide +kernel

private theorem a54_common : a54.commonGain 2420913210830811037696 := by
  intro k s hk hs
  exact NewCarry.f18_26_26 ((show 63770 ≤ a54.t by decide +kernel).trans hk) hs _ _ _

theorem cut54 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 623228 790236 827096 2238917).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a54 rfl rfl rfl (by decide +kernel) a54_ok a54_common

private def a55 : Three.Data :=
  Gain.make 72 104 104 232951 188120 2420913210830811037696 1413 70770 46837 2238040 622787 789676 826510

private theorem a55_ok : a55.gained 2420913210830811037696 1000000 100000000 := by decide +kernel

private theorem a55_common : a55.commonGain 2420913210830811037696 := by
  intro k s hk hs
  exact NewCarry.f18_26_26 ((show 63770 ≤ a55.t by decide +kernel).trans hk) hs _ _ _

theorem cut55 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 622787 789676 826510 2238040).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a55 rfl rfl rfl (by decide +kernel) a55_ok a55_common

private def a56 : Three.Data :=
  Gain.make 72 104 104 232951 188120 2420913210830811037696 1414 70720 46883 2237165 622346 789118 825926

private theorem a56_ok : a56.gained 2420913210830811037696 1000000 100000000 := by decide +kernel

private theorem a56_common : a56.commonGain 2420913210830811037696 := by
  intro k s hk hs
  exact NewCarry.f18_26_26 ((show 63770 ≤ a56.t by decide +kernel).trans hk) hs _ _ _

theorem cut56 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 622346 789118 825926 2237165).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a56 rfl rfl rfl (by decide +kernel) a56_ok a56_common

private def a57 : Three.Data :=
  Gain.make 36 60 88 278685 149916 120755 899 111233 20193 2320395 533925 874462 924334

private theorem a57_ok : a57.gained 120755 1000000 100000000 := by decide +kernel

private theorem a57_common : a57.commonGain 120755 := by
  intro k s hk hs
  exact NewCarry.f9_15_22 ((show 97044 ≤ a57.t by decide +kernel).trans hk) hs _ _ _

theorem cut57 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 533925 874462 924334 2320395).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a57 rfl rfl rfl (by decide +kernel) a57_ok a57_common

private def a58 : Three.Data :=
  Gain.make 36 60 88 278685 149916 120755 901 110986 20253 2317464 532740 872520 922283

private theorem a58_ok : a58.gained 120755 1000000 100000000 := by decide +kernel

private theorem a58_common : a58.commonGain 120755 := by
  intro k s hk hs
  exact NewCarry.f9_15_22 ((show 97044 ≤ a58.t by decide +kernel).trans hk) hs _ _ _

theorem cut58 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 532740 872520 922283 2317464).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a58 rfl rfl rfl (by decide +kernel) a58_ok a58_common

private def a59 : Three.Data :=
  Gain.make 36 60 88 278685 149916 120755 903 110740 20313 2314546 531560 870588 920240

private theorem a59_ok : a59.gained 120755 1000000 100000000 := by decide +kernel

private theorem a59_common : a59.commonGain 120755 := by
  intro k s hk hs
  exact NewCarry.f9_15_22 ((show 97044 ≤ a59.t by decide +kernel).trans hk) hs _ _ _

theorem cut59 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 531560 870588 920240 2314546).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a59 rfl rfl rfl (by decide +kernel) a59_ok a59_common

private def a60 : Three.Data :=
  Gain.make 44 72 108 276339 148546 2533644 1102 90743 29823 2311455 526314 874462 917103

private theorem a60_ok : a60.gained 2533644 1000000 100000000 := by decide +kernel

private theorem a60_common : a60.commonGain 2533644 := by
  intro k s hk hs
  exact NewCarry.f11_18_27 ((show 79714 ≤ a60.t by decide +kernel).trans hk) hs _ _ _

theorem cut60 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 526314 874462 917103 2311455).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a60 rfl rfl rfl (by decide +kernel) a60_ok a60_common

private def a61 : Three.Data :=
  Gain.make 44 72 108 276339 148546 2533644 1103 90660 29860 2310267 525837 873669 916271

private theorem a61_ok : a61.gained 2533644 1000000 100000000 := by decide +kernel

private theorem a61_common : a61.commonGain 2533644 := by
  intro k s hk hs
  exact NewCarry.f11_18_27 ((show 79714 ≤ a61.t by decide +kernel).trans hk) hs _ _ _

theorem cut61 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 525837 873669 916271 2310267).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a61 rfl rfl rfl (by decide +kernel) a61_ok a61_common

private def a62 : Three.Data :=
  Gain.make 44 72 108 276339 148546 2533644 1104 90578 29896 2309080 525361 872877 915441

private theorem a62_ok : a62.gained 2533644 1000000 100000000 := by decide +kernel

private theorem a62_common : a62.commonGain 2533644 := by
  intro k s hk hs
  exact NewCarry.f11_18_27 ((show 79714 ≤ a62.t by decide +kernel).trans hk) hs _ _ _

theorem cut62 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 525361 872877 915441 2309080).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a62 rfl rfl rfl (by decide +kernel) a62_ok a62_common

private def a63 : Three.Data :=
  Gain.make 44 72 108 276339 148546 2533644 1108 90251 30042 2304354 523464 869726 912136

private theorem a63_ok : a63.gained 2533644 1000000 100000000 := by decide +kernel

private theorem a63_common : a63.commonGain 2533644 := by
  intro k s hk hs
  exact NewCarry.f11_18_27 ((show 79714 ≤ a63.t by decide +kernel).trans hk) hs _ _ _

theorem cut63 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 523464 869726 912136 2304354).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a63 rfl rfl rfl (by decide +kernel) a63_ok a63_common

private def a64 : Three.Data :=
  Gain.make 36 72 112 325961 143487 181610 1066 93807 28380 2344336 506565 880204 969143

private theorem a64_ok : a64.gained 181610 1000000 100000000 := by decide +kernel

private theorem a64_common : a64.commonGain 181610 := by
  intro k s hk hs
  exact NewCarry.f9_18_28 ((show 81163 ≤ a64.t by decide +kernel).trans hk) hs _ _ _

theorem cut64 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 506565 880204 969143 2344336).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a64 rfl rfl rfl (by decide +kernel) a64_ok a64_common

private def a65 : Three.Data :=
  Gain.make 36 72 112 325961 143487 181610 1069 93544 28487 2340563 505143 877734 966423

private theorem a65_ok : a65.gained 181610 1000000 100000000 := by decide +kernel

private theorem a65_common : a65.commonGain 181610 := by
  intro k s hk hs
  exact NewCarry.f9_18_28 ((show 81163 ≤ a65.t by decide +kernel).trans hk) hs _ _ _

theorem cut65 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 505143 877734 966423 2340563).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a65 rfl rfl rfl (by decide +kernel) a65_ok a65_common

private def a66 : Three.Data :=
  Gain.make 36 72 112 325961 143487 181610 1072 93282 28594 2336812 503730 875277 963718

private theorem a66_ok : a66.gained 181610 1000000 100000000 := by decide +kernel

private theorem a66_common : a66.commonGain 181610 := by
  intro k s hk hs
  exact NewCarry.f9_18_28 ((show 81163 ≤ a66.t by decide +kernel).trans hk) hs _ _ _

theorem cut66 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 503730 875277 963718 2336812).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a66 rfl rfl rfl (by decide +kernel) a66_ok a66_common

private def a67 : Three.Data :=
  Gain.make 36 72 112 325961 143487 181610 1077 92849 28774 2330606 501391 871214 959244

private theorem a67_ok : a67.gained 181610 1000000 100000000 := by decide +kernel

private theorem a67_common : a67.commonGain 181610 := by
  intro k s hk hs
  exact NewCarry.f9_18_28 ((show 81163 ≤ a67.t by decide +kernel).trans hk) hs _ _ _

theorem cut67 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 501391 871214 959244 2330606).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a67 rfl rfl rfl (by decide +kernel) a67_ok a67_common

private def a68 : Three.Data :=
  Gain.make 20 28 28 228000 189000 955413 383 261095 3871 2240364 626630 794550 820949

private theorem a68_ok : a68.gained 955413 1000000 100000000 := by decide +kernel

private theorem a68_common : a68.commonGain 955413 := by
  intro k s hk hs
  exact NewCarry.f10_14_14 ((show 234957 ≤ a68.t by decide +kernel).trans hk) hs _ _ _

theorem cut68 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 626630 794550 820949 2240364).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a68 rfl rfl rfl (by decide +kernel) a68_ok a68_common

private def a69 : Three.Data :=
  Gain.make 68 104 104 242427 186587 759933257949774086144 1394 71735 45528 2233466 616928 782248 837775

private theorem a69_ok : a69.gained 759933257949774086144 1000000 100000000 := by decide +kernel

private theorem a69_common : a69.commonGain 759933257949774086144 := by
  intro k s hk hs
  exact NewCarry.f34_52_52 ((show 64694 ≤ a69.t by decide +kernel).trans hk) hs _ _ _

theorem cut69 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 616928 782248 837775 2233466).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a69 rfl rfl rfl (by decide +kernel) a69_ok a69_common

private def a70 : Three.Data :=
  Gain.make 68 104 104 242427 186587 759933257949774086144 1397 71580 45664 2230818 615603 780568 835976

private theorem a70_ok : a70.gained 759933257949774086144 1000000 100000000 := by decide +kernel

private theorem a70_common : a70.commonGain 759933257949774086144 := by
  intro k s hk hs
  exact NewCarry.f34_52_52 ((show 64694 ≤ a70.t by decide +kernel).trans hk) hs _ _ _

theorem cut70 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 615603 780568 835976 2230818).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a70 rfl rfl rfl (by decide +kernel) a70_ok a70_common

private def a71 : Three.Data :=
  Gain.make 68 104 104 242427 186587 759933257949774086144 1398 71529 45709 2229937 615163 780010 835378

private theorem a71_ok : a71.gained 759933257949774086144 1000000 100000000 := by decide +kernel

private theorem a71_common : a71.commonGain 759933257949774086144 := by
  intro k s hk hs
  exact NewCarry.f34_52_52 ((show 64694 ≤ a71.t by decide +kernel).trans hk) hs _ _ _

theorem cut71 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 615163 780010 835378 2229937).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a71 rfl rfl rfl (by decide +kernel) a71_ok a71_common

def rows : List Cut := [
  ⟨621281,787767,831259,2237835⟩,
  ⟨620870,787246,830710,2237017⟩,
  ⟨620461,786727,830161,2236201⟩,
  ⟨620051,786208,829614,2235385⟩,
  ⟨629138,797729,818037,2242855⟩,
  ⟨628098,796410,816685,2240801⟩,
  ⟨623228,790236,827096,2238917⟩,
  ⟨622787,789676,826510,2238040⟩,
  ⟨622346,789118,825926,2237165⟩,
  ⟨533925,874462,924334,2320395⟩,
  ⟨532740,872520,922283,2317464⟩,
  ⟨531560,870588,920240,2314546⟩,
  ⟨526314,874462,917103,2311455⟩,
  ⟨525837,873669,916271,2310267⟩,
  ⟨525361,872877,915441,2309080⟩,
  ⟨523464,869726,912136,2304354⟩,
  ⟨506565,880204,969143,2344336⟩,
  ⟨505143,877734,966423,2340563⟩,
  ⟨503730,875277,963718,2336812⟩,
  ⟨501391,871214,959244,2330606⟩,
  ⟨626630,794550,820949,2240364⟩,
  ⟨616928,782248,837775,2233466⟩,
  ⟨615603,780568,835976,2230818⟩,
  ⟨615163,780010,835378,2229937⟩]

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

end Erdos699.Peaks.Eight.Grid.StrongerSixthC
