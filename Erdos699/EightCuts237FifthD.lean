module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry11_13_13
public import Erdos699.EightCarry13_19_19
public import Erdos699.EightCarry14_18_18
public import Erdos699.EightCarry14_19_19
public import Erdos699.EightCarry17_23_29
public import Erdos699.EightCarry18_17_23
public import Erdos699.EightCarry3_4_4
public import Erdos699.EightCarry9_11_13

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerFifthD
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a72 : Three.Data :=
  Gain.make 44 52 52 203756 194332 3562786503193 738 135500 13446 2260963 650405 824695 791232

private theorem a72_ok : a72.gained 3562786503193 1000000 100000000 := by decide +kernel

private theorem a72_common : a72.commonGain 3562786503193 := by
  intro k s hk hs
  exact NewCarry.f11_13_13 ((show 120651 ≤ a72.t by decide +kernel).trans hk) hs _ _ _

theorem cut72 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 650405 824695 791232 2260963).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a72 rfl rfl rfl (by decide +kernel) a72_ok a72_common

private def a73 : Three.Data :=
  Gain.make 44 52 52 203756 194332 3562786503193 740 135134 13494 2257555 648647 822467 789094

private theorem a73_ok : a73.gained 3562786503193 1000000 100000000 := by decide +kernel

private theorem a73_common : a73.commonGain 3562786503193 := by
  intro k s hk hs
  exact NewCarry.f11_13_13 ((show 120651 ≤ a73.t by decide +kernel).trans hk) hs _ _ _

theorem cut73 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 648647 822467 789094 2257555).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a73 rfl rfl rfl (by decide +kernel) a73_ok a73_common

private def a74 : Three.Data :=
  Gain.make 42 56 56 220580 190435 2137367040619 774 129197 14638 2246144 633073 802720 812464

private theorem a74_ok : a74.gained 2137367040619 1000000 100000000 := by decide +kernel

private theorem a74_common : a74.commonGain 2137367040619 := by
  intro k s hk hs
  exact NewCarry.f3_4_4 ((show 115950 ≤ a74.t by decide +kernel).trans hk) hs _ _ _

theorem cut74 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 633073 802720 812464 2246144).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a74 rfl rfl rfl (by decide +kernel) a74_ok a74_common

private def a75 : Three.Data :=
  Gain.make 72 68 92 185321 168990 1496478038249862 1137 87949 31436 2294588 615654 914455 790108

private theorem a75_ok : a75.gained 1496478038249862 1000000 100000000 := by decide +kernel

private theorem a75_common : a75.commonGain 1496478038249862 := by
  intro k s hk hs
  exact NewCarry.f18_17_23 ((show 76965 ≤ a75.t by decide +kernel).trans hk) hs _ _ _

theorem cut75 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 615654 914455 790108 2294588).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a75 rfl rfl rfl (by decide +kernel) a75_ok a75_common

private def a76 : Three.Data :=
  Gain.make 72 68 92 185321 168990 1496478038249862 1139 87795 31511 2292315 614573 912849 788721

private theorem a76_ok : a76.gained 1496478038249862 1000000 100000000 := by decide +kernel

private theorem a76_common : a76.commonGain 1496478038249862 := by
  intro k s hk hs
  exact NewCarry.f18_17_23 ((show 76965 ≤ a76.t by decide +kernel).trans hk) hs _ _ _

theorem cut76 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 614573 912849 788721 2292315).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a76 rfl rfl rfl (by decide +kernel) a76_ok a76_common

private def a77 : Three.Data :=
  Gain.make 72 68 92 185321 168990 1496478038249862 1147 87182 31812 2283302 610286 906482 783220

private theorem a77_ok : a77.gained 1496478038249862 1000000 100000000 := by decide +kernel

private theorem a77_common : a77.commonGain 1496478038249862 := by
  intro k s hk hs
  exact NewCarry.f18_17_23 ((show 76965 ≤ a77.t by decide +kernel).trans hk) hs _ _ _

theorem cut77 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 610286 906482 783220 2283302).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a77 rfl rfl rfl (by decide +kernel) a77_ok a77_common

private def a78 : Three.Data :=
  Gain.make 72 68 92 185321 168990 1496478038249862 1157 86429 32190 2272211 605011 898647 776450

private theorem a78_ok : a78.gained 1496478038249862 1000000 100000000 := by decide +kernel

private theorem a78_common : a78.commonGain 1496478038249862 := by
  intro k s hk hs
  exact NewCarry.f18_17_23 ((show 76965 ≤ a78.t by decide +kernel).trans hk) hs _ _ _

theorem cut78 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 605011 898647 776450 2272211).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a78 rfl rfl rfl (by decide +kernel) a78_ok a78_common

private def a79 : Three.Data :=
  Gain.make 54 66 78 213761 174835 17167524306 982 101831 23499 2279122 610996 852199 823338

private theorem a79_ok : a79.gained 17167524306 1000000 100000000 := by decide +kernel

private theorem a79_common : a79.commonGain 17167524306 := by
  intro k s hk hs
  exact NewCarry.f9_11_13 ((show 90182 ≤ a79.t by decide +kernel).trans hk) hs _ _ _

theorem cut79 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 610996 852199 823338 2279122).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a79 rfl rfl rfl (by decide +kernel) a79_ok a79_common

private def a80 : Three.Data :=
  Gain.make 54 66 78 213761 174835 17167524306 983 101728 23531 2277821 610375 851332 822500

private theorem a80_ok : a80.gained 17167524306 1000000 100000000 := by decide +kernel

private theorem a80_common : a80.commonGain 17167524306 := by
  intro k s hk hs
  exact NewCarry.f9_11_13 ((show 90182 ≤ a80.t by decide +kernel).trans hk) hs _ _ _

theorem cut80 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 610375 851332 822500 2277821).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a80 rfl rfl rfl (by decide +kernel) a80_ok a80_common

private def a81 : Three.Data :=
  Gain.make 54 66 78 213761 174835 17167524306 984 101625 23563 2276522 609755 850467 821664

private theorem a81_ok : a81.gained 17167524306 1000000 100000000 := by decide +kernel

private theorem a81_common : a81.commonGain 17167524306 := by
  intro k s hk hs
  exact NewCarry.f9_11_13 ((show 90182 ≤ a81.t by decide +kernel).trans hk) hs _ _ _

theorem cut81 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 609755 850467 821664 2276522).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a81 rfl rfl rfl (by decide +kernel) a81_ok a81_common

private def a82 : Three.Data :=
  Gain.make 68 92 116 231788 166117 213263893928 1362 73420 44467 2282272 587370 856484 857459

private theorem a82_ok : a82.gained 213263893928 1000000 100000000 := by decide +kernel

private theorem a82_common : a82.commonGain 213263893928 := by
  intro k s hk hs
  exact NewCarry.f17_23_29 ((show 64694 ≤ a82.t by decide +kernel).trans hk) hs _ _ _

theorem cut82 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 587370 856484 857459 2282272).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a82 rfl rfl rfl (by decide +kernel) a82_ok a82_common

private def a83 : Three.Data :=
  Gain.make 68 92 116 231788 166117 213263893928 1365 73259 44601 2279454 586079 854602 855574

private theorem a83_ok : a83.gained 213263893928 1000000 100000000 := by decide +kernel

private theorem a83_common : a83.commonGain 213263893928 := by
  intro k s hk hs
  exact NewCarry.f17_23_29 ((show 64694 ≤ a83.t by decide +kernel).trans hk) hs _ _ _

theorem cut83 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 586079 854602 855574 2279454).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a83 rfl rfl rfl (by decide +kernel) a83_ok a83_common

private def a84 : Three.Data :=
  Gain.make 68 92 116 231788 166117 213263893928 1370 72991 44826 2274785 583940 851483 852452

private theorem a84_ok : a84.gained 213263893928 1000000 100000000 := by decide +kernel

private theorem a84_common : a84.commonGain 213263893928 := by
  intro k s hk hs
  exact NewCarry.f17_23_29 ((show 64694 ≤ a84.t by decide +kernel).trans hk) hs _ _ _

theorem cut84 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 583940 851483 852452 2274785).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a84 rfl rfl rfl (by decide +kernel) a84_ok a84_common

private def a85 : Three.Data :=
  Gain.make 68 92 116 231788 166117 213263893928 1374 72779 45005 2271074 582240 849004 849970

private theorem a85_ok : a85.gained 213263893928 1000000 100000000 := by decide +kernel

private theorem a85_common : a85.commonGain 213263893928 := by
  intro k s hk hs
  exact NewCarry.f17_23_29 ((show 64694 ≤ a85.t by decide +kernel).trans hk) hs _ _ _

theorem cut85 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 582240 849004 849970 2271074).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a85 rfl rfl rfl (by decide +kernel) a85_ok a85_common

private def a86 : Three.Data :=
  Gain.make 68 92 116 231788 166117 213263893928 1378 72567 45186 2267384 580550 846540 847503

private theorem a86_ok : a86.gained 213263893928 1000000 100000000 := by decide +kernel

private theorem a86_common : a86.commonGain 213263893928 := by
  intro k s hk hs
  exact NewCarry.f17_23_29 ((show 64694 ≤ a86.t by decide +kernel).trans hk) hs _ _ _

theorem cut86 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 580550 846540 847503 2267384).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a86 rfl rfl rfl (by decide +kernel) a86_ok a86_common

private def a87 : Three.Data :=
  Gain.make 68 92 116 231788 166117 213263893928 1379 72515 45230 2266465 580129 845926 846888

private theorem a87_ok : a87.gained 213263893928 1000000 100000000 := by decide +kernel

private theorem a87_common : a87.commonGain 213263893928 := by
  intro k s hk hs
  exact NewCarry.f17_23_29 ((show 64694 ≤ a87.t by decide +kernel).trans hk) hs _ _ _

theorem cut87 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 580129 845926 846888 2266465).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a87 rfl rfl rfl (by decide +kernel) a87_ok a87_common

private def a88 : Three.Data :=
  Gain.make 68 92 116 231788 166117 213263893928 1386 72149 45546 2260069 577199 841653 842611

private theorem a88_ok : a88.gained 213263893928 1000000 100000000 := by decide +kernel

private theorem a88_common : a88.commonGain 213263893928 := by
  intro k s hk hs
  exact NewCarry.f17_23_29 ((show 64694 ≤ a88.t by decide +kernel).trans hk) hs _ _ _

theorem cut88 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 577199 841653 842611 2260069).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a88 rfl rfl rfl (by decide +kernel) a88_ok a88_common

private def a89 : Three.Data :=
  Gain.make 52 76 76 234857 187797 3188073137941261 1031 96992 25334 2235625 620755 787100 827774

private theorem a89_ok : a89.gained 3188073137941261 1000000 100000000 := by decide +kernel

private theorem a89_common : a89.commonGain 3188073137941261 := by
  intro k s hk hs
  exact NewCarry.f13_19_19 ((show 87530 ≤ a89.t by decide +kernel).trans hk) hs _ _ _

theorem cut89 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 620755 787100 827774 2235625).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a89 rfl rfl rfl (by decide +kernel) a89_ok a89_common

private def a90 : Three.Data :=
  Gain.make 56 76 76 223229 189906 25420890311191412 1047 95509 26194 2243829 630371 799293 815125

private theorem a90_ok : a90.gained 25420890311191412 1000000 100000000 := by decide +kernel

private theorem a90_common : a90.commonGain 25420890311191412 := by
  intro k s hk hs
  exact NewCarry.f14_19_19 ((show 85846 ≤ a90.t by decide +kernel).trans hk) hs _ _ _

theorem cut90 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 630371 799293 815125 2243829).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a90 rfl rfl rfl (by decide +kernel) a90_ok a90_common

private def a91 : Three.Data :=
  Gain.make 56 76 76 223229 189906 25420890311191412 1048 95418 26228 2242642 629769 798530 814347

private theorem a91_ok : a91.gained 25420890311191412 1000000 100000000 := by decide +kernel

private theorem a91_common : a91.commonGain 25420890311191412 := by
  intro k s hk hs
  exact NewCarry.f14_19_19 ((show 85846 ≤ a91.t by decide +kernel).trans hk) hs _ _ _

theorem cut91 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 629769 798530 814347 2242642).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a91 rfl rfl rfl (by decide +kernel) a91_ok a91_common

private def a92 : Three.Data :=
  Gain.make 56 72 72 215287 191556 14087343451975794 1003 99699 24177 2250896 638084 809073 806099

private theorem a92_ok : a92.gained 14087343451975794 1000000 100000000 := by decide +kernel

private theorem a92_common : a92.commonGain 14087343451975794 := by
  intro k s hk hs
  exact NewCarry.f14_18_18 ((show 89280 ≤ a92.t by decide +kernel).trans hk) hs _ _ _

theorem cut92 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 638084 809073 806099 2250896).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a92 rfl rfl rfl (by decide +kernel) a92_ok a92_common

private def a93 : Three.Data :=
  Gain.make 56 72 72 215287 191556 14087343451975794 1004 99600 24210 2249650 637449 808267 805297

private theorem a93_ok : a93.gained 14087343451975794 1000000 100000000 := by decide +kernel

private theorem a93_common : a93.commonGain 14087343451975794 := by
  intro k s hk hs
  exact NewCarry.f14_18_18 ((show 89280 ≤ a93.t by decide +kernel).trans hk) hs _ _ _

theorem cut93 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 637449 808267 805297 2249650).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a93 rfl rfl rfl (by decide +kernel) a93_ok a93_common

private def a94 : Three.Data :=
  Gain.make 56 72 72 215287 191556 14087343451975794 1005 99501 24242 2248406 636814 807463 804495

private theorem a94_ok : a94.gained 14087343451975794 1000000 100000000 := by decide +kernel

private theorem a94_common : a94.commonGain 14087343451975794 := by
  intro k s hk hs
  exact NewCarry.f14_18_18 ((show 89280 ≤ a94.t by decide +kernel).trans hk) hs _ _ _

theorem cut94 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 636814 807463 804495 2248406).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a94 rfl rfl rfl (by decide +kernel) a94_ok a94_common

def rows : List Cut := [
  ⟨650405,824695,791232,2260963⟩,
  ⟨648647,822467,789094,2257555⟩,
  ⟨633073,802720,812464,2246144⟩,
  ⟨615654,914455,790108,2294588⟩,
  ⟨614573,912849,788721,2292315⟩,
  ⟨610286,906482,783220,2283302⟩,
  ⟨605011,898647,776450,2272211⟩,
  ⟨610996,852199,823338,2279122⟩,
  ⟨610375,851332,822500,2277821⟩,
  ⟨609755,850467,821664,2276522⟩,
  ⟨587370,856484,857459,2282272⟩,
  ⟨586079,854602,855574,2279454⟩,
  ⟨583940,851483,852452,2274785⟩,
  ⟨582240,849004,849970,2271074⟩,
  ⟨580550,846540,847503,2267384⟩,
  ⟨580129,845926,846888,2266465⟩,
  ⟨577199,841653,842611,2260069⟩,
  ⟨620755,787100,827774,2235625⟩,
  ⟨630371,799293,815125,2243829⟩,
  ⟨629769,798530,814347,2242642⟩,
  ⟨638084,809073,806099,2250896⟩,
  ⟨637449,808267,805297,2249650⟩,
  ⟨636814,807463,804495,2248406⟩]

theorem valid {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    Valid rows (levels n).a (levels n).b (levels n).d := by
  unfold Valid rows
  exact List.forall_mem_cons.mpr ⟨cut72 hn hn9,
    List.forall_mem_cons.mpr ⟨cut73 hn hn9,
    List.forall_mem_cons.mpr ⟨cut74 hn hn9,
    List.forall_mem_cons.mpr ⟨cut75 hn hn9,
    List.forall_mem_cons.mpr ⟨cut76 hn hn9,
    List.forall_mem_cons.mpr ⟨cut77 hn hn9,
    List.forall_mem_cons.mpr ⟨cut78 hn hn9,
    List.forall_mem_cons.mpr ⟨cut79 hn hn9,
    List.forall_mem_cons.mpr ⟨cut80 hn hn9,
    List.forall_mem_cons.mpr ⟨cut81 hn hn9,
    List.forall_mem_cons.mpr ⟨cut82 hn hn9,
    List.forall_mem_cons.mpr ⟨cut83 hn hn9,
    List.forall_mem_cons.mpr ⟨cut84 hn hn9,
    List.forall_mem_cons.mpr ⟨cut85 hn hn9,
    List.forall_mem_cons.mpr ⟨cut86 hn hn9,
    List.forall_mem_cons.mpr ⟨cut87 hn hn9,
    List.forall_mem_cons.mpr ⟨cut88 hn hn9,
    List.forall_mem_cons.mpr ⟨cut89 hn hn9,
    List.forall_mem_cons.mpr ⟨cut90 hn hn9,
    List.forall_mem_cons.mpr ⟨cut91 hn hn9,
    List.forall_mem_cons.mpr ⟨cut92 hn hn9,
    List.forall_mem_cons.mpr ⟨cut93 hn hn9,
    List.forall_mem_cons.mpr ⟨cut94 hn hn9,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Grid.StrongerFifthD
