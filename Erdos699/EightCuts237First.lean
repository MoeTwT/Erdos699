module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry11_16_25
public import Erdos699.EightCarry5_6_9

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerFirst
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a0 : Three.Data :=
  Gain.make 40 48 72 220855 153920 3510496 801 124842 15784 2267513 549312 886470 841155

private theorem a0_ok : a0.gained 3510496 1000000 100000000 := by decide +kernel

private theorem a0_common : a0.commonGain 3510496 := by
  intro k s hk hs
  exact NewCarry.f5_6_9 ((show 112607 ≤ a0.t by decide +kernel).trans hk) hs _ _ _

theorem cut0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 549312 886470 841155 2267513).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a0 rfl rfl rfl (by decide +kernel) a0_ok a0_common

private def a1 : Three.Data :=
  Gain.make 40 48 72 220855 153920 3510496 804 124377 15863 2262784 547262 883163 838016

private theorem a1_ok : a1.gained 3510496 1000000 100000000 := by decide +kernel

private theorem a1_common : a1.commonGain 3510496 := by
  intro k s hk hs
  exact NewCarry.f5_6_9 ((show 112607 ≤ a1.t by decide +kernel).trans hk) hs _ _ _

theorem cut1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 547262 883163 838016 2262784).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a1 rfl rfl rfl (by decide +kernel) a1_ok a1_common

private def a2 : Three.Data :=
  Gain.make 40 48 72 220855 153920 3510496 807 123914 15942 2258090 545228 879880 834901

private theorem a2_ok : a2.gained 3510496 1000000 100000000 := by decide +kernel

private theorem a2_common : a2.commonGain 3510496 := by
  intro k s hk hs
  exact NewCarry.f5_6_9 ((show 112607 ≤ a2.t by decide +kernel).trans hk) hs _ _ _

theorem cut2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 545228 879880 834901 2258090).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a2 rfl rfl rfl (by decide +kernel) a2_ok a2_common

private def a3 : Three.Data :=
  Gain.make 44 64 100 255609 147388 3163069 1029 97180 25979 2300366 524780 887209 894861

private theorem a3_ok : a3.gained 3163069 1000000 100000000 := by decide +kernel

private theorem a3_common : a3.commonGain 3163069 := by
  intro k s hk hs
  exact NewCarry.f11_16_25 ((show 86620 ≤ a3.t by decide +kernel).trans hk) hs _ _ _

theorem cut3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 524780 887209 894861 2300366).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a3 rfl rfl rfl (by decide +kernel) a3_ok a3_common

private def a4 : Three.Data :=
  Gain.make 44 64 100 255609 147388 3163069 1031 96992 26046 2297844 523762 885488 893125

private theorem a4_ok : a4.gained 3163069 1000000 100000000 := by decide +kernel

private theorem a4_common : a4.commonGain 3163069 := by
  intro k s hk hs
  exact NewCarry.f11_16_25 ((show 86620 ≤ a4.t by decide +kernel).trans hk) hs _ _ _

theorem cut4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 523762 885488 893125 2297844).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a4 rfl rfl rfl (by decide +kernel) a4_ok a4_common

private def a5 : Three.Data :=
  Gain.make 44 64 100 255609 147388 3163069 1033 96804 26115 2295331 522748 883773 891396

private theorem a5_ok : a5.gained 3163069 1000000 100000000 := by decide +kernel

private theorem a5_common : a5.commonGain 3163069 := by
  intro k s hk hs
  exact NewCarry.f11_16_25 ((show 86620 ≤ a5.t by decide +kernel).trans hk) hs _ _ _

theorem cut5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 522748 883773 891396 2295331).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a5 rfl rfl rfl (by decide +kernel) a5_ok a5_common

private def a6 : Three.Data :=
  Gain.make 44 64 100 255609 147388 3163069 1034 96710 26149 2294078 522242 882919 890534

private theorem a6_ok : a6.gained 3163069 1000000 100000000 := by decide +kernel

private theorem a6_common : a6.commonGain 3163069 := by
  intro k s hk hs
  exact NewCarry.f11_16_25 ((show 86620 ≤ a6.t by decide +kernel).trans hk) hs _ _ _

theorem cut6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 522242 882919 890534 2294078).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a6 rfl rfl rfl (by decide +kernel) a6_ok a6_common

private def a7 : Three.Data :=
  Gain.make 44 64 100 255609 147388 3163069 1035 96617 26183 2292828 521738 882066 889673

private theorem a7_ok : a7.gained 3163069 1000000 100000000 := by decide +kernel

private theorem a7_common : a7.commonGain 3163069 := by
  intro k s hk hs
  exact NewCarry.f11_16_25 ((show 86620 ≤ a7.t by decide +kernel).trans hk) hs _ _ _

theorem cut7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 521738 882066 889673 2292828).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a7 rfl rfl rfl (by decide +kernel) a7_ok a7_common

def rows : List Cut := [
  ⟨549312,886470,841155,2267513⟩,
  ⟨547262,883163,838016,2262784⟩,
  ⟨545228,879880,834901,2258090⟩,
  ⟨524780,887209,894861,2300366⟩,
  ⟨523762,885488,893125,2297844⟩,
  ⟨522748,883773,891396,2295331⟩,
  ⟨522242,882919,890534,2294078⟩,
  ⟨521738,882066,889673,2292828⟩]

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
    by simp⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Grid.StrongerFirst
