module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry16_24_34
public import Erdos699.EightCarry32_48_48

/-!
# Truncated estimates from the three prime powers in 81 = 32 + 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerSixthD
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def a72 : Three.Data :=
  Gain.make 32 48 68 255598 154223 1173811 734 136238 13464 2285243 544958 863739 887338

private theorem a72_ok : a72.gained 1173811 1000000 100000000 := by decide +kernel

private theorem a72_common : a72.commonGain 1173811 := by
  intro k s hk hs
  exact NewCarry.f16_24_34 ((show 120651 ≤ a72.t by decide +kernel).trans hk) hs _ _ _

theorem cut72 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 544958 863739 887338 2285243).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a72 rfl rfl rfl (by decide +kernel) a72_ok a72_common

private def a73 : Three.Data :=
  Gain.make 32 48 68 255598 154223 1173811 736 135868 13512 2281751 543477 861392 884927

private theorem a73_ok : a73.gained 1173811 1000000 100000000 := by decide +kernel

private theorem a73_common : a73.commonGain 1173811 := by
  intro k s hk hs
  exact NewCarry.f16_24_34 ((show 120651 ≤ a73.t by decide +kernel).trans hk) hs _ _ _

theorem cut73 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 543477 861392 884927 2281751).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a73 rfl rfl rfl (by decide +kernel) a73_ok a73_common

private def a74 : Three.Data :=
  Gain.make 32 48 68 255598 154223 1173811 738 135500 13560 2278277 542004 859058 882528

private theorem a74_ok : a74.gained 1173811 1000000 100000000 := by decide +kernel

private theorem a74_common : a74.commonGain 1173811 := by
  intro k s hk hs
  exact NewCarry.f16_24_34 ((show 120651 ≤ a74.t by decide +kernel).trans hk) hs _ _ _

theorem cut74 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 542004 859058 882528 2278277).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a74 rfl rfl rfl (by decide +kernel) a74_ok a74_common

private def a75 : Three.Data :=
  Gain.make 32 48 68 255598 154223 1173811 739 135316 13584 2276548 541270 857895 881334

private theorem a75_ok : a75.gained 1173811 1000000 100000000 := by decide +kernel

private theorem a75_common : a75.commonGain 1173811 := by
  intro k s hk hs
  exact NewCarry.f16_24_34 ((show 120651 ≤ a75.t by decide +kernel).trans hk) hs _ _ _

theorem cut75 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 541270 857895 881334 2276548).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a75 rfl rfl rfl (by decide +kernel) a75_ok a75_common

private def a76 : Three.Data :=
  Gain.make 32 48 68 255598 154223 1173811 741 134951 13633 2273102 539810 855580 878955

private theorem a76_ok : a76.gained 1173811 1000000 100000000 := by decide +kernel

private theorem a76_common : a76.commonGain 1173811 := by
  intro k s hk hs
  exact NewCarry.f16_24_34 ((show 120651 ≤ a76.t by decide +kernel).trans hk) hs _ _ _

theorem cut76 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 539810 855580 878955 2273102).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a76 rfl rfl rfl (by decide +kernel) a76_ok a76_common

private def a77 : Three.Data :=
  Gain.make 64 96 96 239146 187097 28421783770505420800 1293 77338 39330 2234591 618715 784513 833738

private theorem a77_ok : a77.gained 28421783770505420800 1000000 100000000 := by decide +kernel

private theorem a77_common : a77.commonGain 28421783770505420800 := by
  intro k s hk hs
  exact NewCarry.f32_48_48 ((show 69749 ≤ a77.t by decide +kernel).trans hk) hs _ _ _

theorem cut77 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 618715 784513 833738 2234591).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a77 rfl rfl rfl (by decide +kernel) a77_ok a77_common

private def a78 : Three.Data :=
  Gain.make 64 96 96 239146 187097 28421783770505420800 1295 77219 39414 2232684 617759 783301 832451

private theorem a78_ok : a78.gained 28421783770505420800 1000000 100000000 := by decide +kernel

private theorem a78_common : a78.commonGain 28421783770505420800 := by
  intro k s hk hs
  exact NewCarry.f32_48_48 ((show 69749 ≤ a78.t by decide +kernel).trans hk) hs _ _ _

theorem cut78 {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (Cut.mk 617759 783301 832451 2232684).holds (levels n).a (levels n).b (levels n).d :=
  triple hn hn9 a78 rfl rfl rfl (by decide +kernel) a78_ok a78_common

def rows : List Cut := [
  ⟨544958,863739,887338,2285243⟩,
  ⟨543477,861392,884927,2281751⟩,
  ⟨542004,859058,882528,2278277⟩,
  ⟨541270,857895,881334,2276548⟩,
  ⟨539810,855580,878955,2273102⟩,
  ⟨618715,784513,833738,2234591⟩,
  ⟨617759,783301,832451,2232684⟩]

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
    by simp⟩⟩⟩⟩⟩⟩⟩

end Erdos699.Peaks.Eight.Grid.StrongerSixthD
