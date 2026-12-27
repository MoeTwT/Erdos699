module

public import Erdos699.EightCommonPeaks
public import Erdos699.EightCarry12_13_13
public import Erdos699.EightCarry10_8_11
public import Erdos699.EightCarry20_16_23

/-!
# Three more directions for the identity 81 = 32 + 49

All six estimates hold without a restriction on the positions of the
prime powers. Each bound is truncated separately for 2, 3 and 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.CommonPeaks
open Nine

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def u0 : Three.Data :=
  Gain.make 72 78 78 192857 197483 199890674285592838144 1138 87872 31041 2262552 659049 835656 769679

private theorem u0_ok : u0.gained 199890674285592838144 1000000 100000000 := by decide +kernel

private theorem u0_common : u0.commonGain 199890674285592838144 := by
  intro k s hk hs
  exact NewCarry.f12_13_13 ((show 86674 ≤ u0.t by decide +kernel).trans hk) hs _ _ _

theorem cut0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    min (low 9 1000000 n 2) 659049 + min (low 9 1000000 n 3) 835656 +
      min (low 9 1000000 n 7) 769679 < 2262552 :=
  Grid.triple hn hn9 u0 rfl rfl rfl (by decide +kernel) u0_ok u0_common

private def u1 : Three.Data :=
  Gain.make 80 64 88 168350 172955 48999289674678 1144 87411 31864 2299793 629369 931026 746010

private theorem u1_ok : u1.gained 48999289674678 1000000 100000000 := by decide +kernel

private theorem u1_common : u1.commonGain 48999289674678 := by
  intro k s hk hs
  exact NewCarry.f10_8_11 ((show 85179 ≤ u1.t by decide +kernel).trans hk) hs _ _ _

theorem cut1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    min (low 9 1000000 n 2) 629369 + min (low 9 1000000 n 3) 931026 +
      min (low 9 1000000 n 7) 746010 < 2299793 :=
  Grid.triple hn hn9 u1 rfl rfl rfl (by decide +kernel) u1_ok u1_common

private def u2 : Three.Data :=
  Gain.make 80 64 88 168350 172955 48999289674678 1145 87335 31902 2298658 628819 930213 745358

private theorem u2_ok : u2.gained 48999289674678 1000000 100000000 := by decide +kernel

private theorem u2_common : u2.commonGain 48999289674678 := by
  intro k s hk hs
  exact NewCarry.f10_8_11 ((show 85179 ≤ u2.t by decide +kernel).trans hk) hs _ _ _

theorem cut2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    min (low 9 1000000 n 2) 628819 + min (low 9 1000000 n 3) 930213 +
      min (low 9 1000000 n 7) 745358 < 2298658 :=
  Grid.triple hn hn9 u2 rfl rfl rfl (by decide +kernel) u2_ok u2_common

private def u3 : Three.Data :=
  Gain.make 120 96 138 169484 168552 66249559325869555712 1755 56979 73305 2292507 615383 932012 748627

private theorem u3_ok : u3.gained 66249559325869555712 1000000 100000000 := by decide +kernel

private theorem u3_common : u3.commonGain 66249559325869555712 := by
  intro k s hk hs
  exact NewCarry.f20_16_23 ((show 55822 ≤ u3.t by decide +kernel).trans hk) hs _ _ _

theorem cut3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    min (low 9 1000000 n 2) 615383 + min (low 9 1000000 n 3) 932012 +
      min (low 9 1000000 n 7) 748627 < 2292507 :=
  Grid.triple hn hn9 u3 rfl rfl rfl (by decide +kernel) u3_ok u3_common

private def u4 : Three.Data :=
  Gain.make 120 96 138 169484 168552 66249559325869555712 1756 56946 73363 2291771 615033 931481 748201

private theorem u4_ok : u4.gained 66249559325869555712 1000000 100000000 := by decide +kernel

private theorem u4_common : u4.commonGain 66249559325869555712 := by
  intro k s hk hs
  exact NewCarry.f20_16_23 ((show 55822 ≤ u4.t by decide +kernel).trans hk) hs _ _ _

theorem cut4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    min (low 9 1000000 n 2) 615033 + min (low 9 1000000 n 3) 931481 +
      min (low 9 1000000 n 7) 748201 < 2291771 :=
  Grid.triple hn hn9 u4 rfl rfl rfl (by decide +kernel) u4_ok u4_common

private def u5 : Three.Data :=
  Gain.make 120 96 138 169484 168552 66249559325869555712 1761 56784 73653 2288103 613286 928836 746077

private theorem u5_ok : u5.gained 66249559325869555712 1000000 100000000 := by decide +kernel

private theorem u5_common : u5.commonGain 66249559325869555712 := by
  intro k s hk hs
  exact NewCarry.f20_16_23 ((show 55822 ≤ u5.t by decide +kernel).trans hk) hs _ _ _

theorem cut5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    min (low 9 1000000 n 2) 613286 + min (low 9 1000000 n 3) 928836 +
      min (low 9 1000000 n 7) 746077 < 2288103 :=
  Grid.triple hn hn9 u5 rfl rfl rfl (by decide +kernel) u5_ok u5_common

def rows : List Grid.Cut := [
  ⟨579999,836860,853435,2260272⟩,
  ⟨510724,958424,825861,2271700⟩,
  ⟨659049,835656,769679,2262552⟩,
  ⟨629369,931026,746010,2299793⟩,
  ⟨628819,930213,745358,2298658⟩,
  ⟨615383,932012,748627,2292507⟩,
  ⟨615033,931481,748201,2291771⟩,
  ⟨613286,928836,746077,2288103⟩]

theorem valid {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    Grid.Valid rows (levels n).a (levels n).b (levels n).d := by
  unfold Grid.Valid rows
  exact List.forall_mem_cons.mpr ⟨first hn hn9,
    List.forall_mem_cons.mpr ⟨second hn hn9,
    List.forall_mem_cons.mpr ⟨cut0 hn hn9,
    List.forall_mem_cons.mpr ⟨cut1 hn hn9,
    List.forall_mem_cons.mpr ⟨cut2 hn hn9,
    List.forall_mem_cons.mpr ⟨cut3 hn hn9,
    List.forall_mem_cons.mpr ⟨cut4 hn hn9,
    List.forall_mem_cons.mpr ⟨cut5 hn hn9, by simp⟩⟩⟩⟩⟩⟩⟩⟩

theorem large_three {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (h3 : 932000 ≤ low 9 1000000 n 3) (h7 : 746000 ≤ low 9 1000000 n 7) :
    low 9 1000000 n 2 ≤ 613266 := by
  have h := cut5 hn hn9
  clear hn
  omega

theorem large_two {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (h2 : 659000 ≤ low 9 1000000 n 2) (h3 : 836000 ≤ low 9 1000000 n 3) :
    low 9 1000000 n 7 ≤ 767895 := by
  have h := cut0 hn hn9
  clear hn
  omega

theorem large_seven {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (h2 : 629000 ≤ low 9 1000000 n 2) (h7 : 746000 ≤ low 9 1000000 n 7) :
    low 9 1000000 n 3 ≤ 924480 := by
  have h := cut2 hn hn9
  clear hn
  omega

end Erdos699.Peaks.Eight.CommonPeaks
