module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry10_15_20
public import Erdos699.EightCarry12_18_25

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerFourth
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a0 : Three.Data :=
  Gain.make 48 72 100 254484 155792 965975180 1087 91995 28754 2288782 551976 863199 888436

private theorem a0_ok : a0.gained 965975180 1000000 100000000 := by decide +kernel

private theorem a0_common : a0.commonGain 965975180 := by
  intro k s hk hs
  exact NewCarry.f12_18_25 ((show 81895 ≤ a0.t by decide +kernel).trans hk) hs _ _ _

theorem cut0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 551976 863199 888436 2288782).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a0 rfl rfl rfl (by decide +kernel) a0_ok a0_common

private def a1 : Three.Data :=
  Gain.make 48 72 100 254484 155792 965975180 1091 91658 28897 2284057 549953 860034 885178

private theorem a1_ok : a1.gained 965975180 1000000 100000000 := by decide +kernel

private theorem a1_common : a1.commonGain 965975180 := by
  intro k s hk hs
  exact NewCarry.f12_18_25 ((show 81895 ≤ a1.t by decide +kernel).trans hk) hs _ _ _

theorem cut1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 549953 860034 885178 2284057).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a1 rfl rfl rfl (by decide +kernel) a1_ok a1_common

private def a2 : Three.Data :=
  Gain.make 48 72 100 254484 155792 965975180 1095 91323 29040 2279366 547944 856892 881945

private theorem a2_ok : a2.gained 965975180 1000000 100000000 := by decide +kernel

private theorem a2_common : a2.commonGain 965975180 := by
  intro k s hk hs
  exact NewCarry.f12_18_25 ((show 81895 ≤ a2.t by decide +kernel).trans hk) hs _ _ _

theorem cut2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 547944 856892 881945 2279366).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a2 rfl rfl rfl (by decide +kernel) a2_ok a2_common

private def a3 : Three.Data :=
  Gain.make 48 72 100 254484 155792 965975180 1099 90990 29184 2274710 545949 853774 878735

private theorem a3_ok : a3.gained 965975180 1000000 100000000 := by decide +kernel

private theorem a3_common : a3.commonGain 965975180 := by
  intro k s hk hs
  exact NewCarry.f12_18_25 ((show 81895 ≤ a3.t by decide +kernel).trans hk) hs _ _ _

theorem cut3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 545949 853774 878735 2274710).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a3 rfl rfl rfl (by decide +kernel) a3_ok a3_common

private def a4 : Three.Data :=
  Gain.make 48 72 100 254484 155792 965975180 1100 90908 29220 2273551 545453 852998 877936

private theorem a4_ok : a4.gained 965975180 1000000 100000000 := by decide +kernel

private theorem a4_common : a4.commonGain 965975180 := by
  intro k s hk hs
  exact NewCarry.f12_18_25 ((show 81895 ≤ a4.t by decide +kernel).trans hk) hs _ _ _

theorem cut4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 545453 852998 877936 2273551).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a4 rfl rfl rfl (by decide +kernel) a4_ok a4_common

private def a5 : Three.Data :=
  Gain.make 40 60 80 252262 159131 124646148 870 114941 18894 2311572 574711 874462 903516

private theorem a5_ok : a5.gained 124646148 1000000 100000000 := by decide +kernel

private theorem a5_common : a5.commonGain 124646148 := by
  intro k s hk hs
  exact NewCarry.f10_15_20 ((show 100095 ≤ a5.t by decide +kernel).trans hk) hs _ _ _

theorem cut5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 574711 874462 903516 2311572).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a5 rfl rfl rfl (by decide +kernel) a5_ok a5_common

private def a6 : Three.Data :=
  Gain.make 40 60 80 252262 159131 124646148 873 114546 18981 2307065 572736 871457 900411

private theorem a6_ok : a6.gained 124646148 1000000 100000000 := by decide +kernel

private theorem a6_common : a6.commonGain 124646148 := by
  intro k s hk hs
  exact NewCarry.f10_15_20 ((show 100095 ≤ a6.t by decide +kernel).trans hk) hs _ _ _

theorem cut6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 572736 871457 900411 2307065).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a6 rfl rfl rfl (by decide +kernel) a6_ok a6_common

private def a7 : Three.Data :=
  Gain.make 40 60 80 252262 159131 124646148 891 112232 19503 2280660 561166 853851 882221

private theorem a7_ok : a7.gained 124646148 1000000 100000000 := by decide +kernel

private theorem a7_common : a7.commonGain 124646148 := by
  intro k s hk hs
  exact NewCarry.f10_15_20 ((show 100095 ≤ a7.t by decide +kernel).trans hk) hs _ _ _

theorem cut7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 561166 853851 882221 2280660).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a7 rfl rfl rfl (by decide +kernel) a7_ok a7_common

private def a8 : Three.Data :=
  Gain.make 40 60 80 252262 159131 124646148 892 112106 19533 2279224 560537 852894 881232

private theorem a8_ok : a8.gained 124646148 1000000 100000000 := by decide +kernel

private theorem a8_common : a8.commonGain 124646148 := by
  intro k s hk hs
  exact NewCarry.f10_15_20 ((show 100095 ≤ a8.t by decide +kernel).trans hk) hs _ _ _

theorem cut8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 560537 852894 881232 2279224).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a8 rfl rfl rfl (by decide +kernel) a8_ok a8_common

private def a9 : Three.Data :=
  Gain.make 40 60 80 252262 159131 124646148 895 111730 19621 2274936 558658 850035 878278

private theorem a9_ok : a9.gained 124646148 1000000 100000000 := by decide +kernel

private theorem a9_common : a9.commonGain 124646148 := by
  intro k s hk hs
  exact NewCarry.f10_15_20 ((show 100095 ≤ a9.t by decide +kernel).trans hk) hs _ _ _

theorem cut9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 558658 850035 878278 2274936).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a9 rfl rfl rfl (by decide +kernel) a9_ok a9_common

private def a10 : Three.Data :=
  Gain.make 40 60 80 252262 159131 124646148 899 111233 19738 2269264 556172 846253 874370

private theorem a10_ok : a10.gained 124646148 1000000 100000000 := by decide +kernel

private theorem a10_common : a10.commonGain 124646148 := by
  intro k s hk hs
  exact NewCarry.f10_15_20 ((show 100095 ≤ a10.t by decide +kernel).trans hk) hs _ _ _

theorem cut10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 556172 846253 874370 2269264).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a10 rfl rfl rfl (by decide +kernel) a10_ok a10_common

private def a11 : Three.Data :=
  Gain.make 40 60 80 252262 159131 124646148 902 110863 19826 2265042 554322 843439 871462

private theorem a11_ok : a11.gained 124646148 1000000 100000000 := by decide +kernel

private theorem a11_common : a11.commonGain 124646148 := by
  intro k s hk hs
  exact NewCarry.f10_15_20 ((show 100095 ≤ a11.t by decide +kernel).trans hk) hs _ _ _

theorem cut11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 554322 843439 871462 2265042).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a11 rfl rfl rfl (by decide +kernel) a11_ok a11_common

def rows : List Cut := [
  ⟨551976,863199,888436,2288782⟩,
  ⟨549953,860034,885178,2284057⟩,
  ⟨547944,856892,881945,2279366⟩,
  ⟨545949,853774,878735,2274710⟩,
  ⟨545453,852998,877936,2273551⟩,
  ⟨574711,874462,903516,2311572⟩,
  ⟨572736,871457,900411,2307065⟩,
  ⟨561166,853851,882221,2280660⟩,
  ⟨560537,852894,881232,2279224⟩,
  ⟨558658,850035,878278,2274936⟩,
  ⟨556172,846253,874370,2269264⟩,
  ⟨554322,843439,871462,2265042⟩]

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
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Grid.StrongerFourth
