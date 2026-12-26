module

public import Erdos699.NineGainRows
import all Erdos699.NineGcd4_7_8

/-!
# Three-prime bounds for a large power of seven

Use the (4, 7, 8) factorial-ratio estimate with the three residual
forms for 81 = 32 + 49. There is no restriction on the peak positions.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

theorem gain478 {k s : ℕ} (hk : 73684 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Triple.Common (24*k) (42*k+s) (48*k) (6101155^k) A B D := by
  refine Pade.Triple.common_of_sweep (x:=24) (y:=42) (z:=48) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors

namespace Erdos699.Peaks.Eight
open Nine

set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1000000000

private def stepB : Three.Data :=
  Gain.make 24 42 48 273780 169890 6101155 505 198000 7100 2414100 653460 903890 1000000

private theorem checkedB : stepB.gained 6101155 1000000 100000000 := by decide +kernel

private theorem commonB : stepB.commonGain 6101155 := by
  intro k s hk hs
  exact Fourteen.Factors.gain478 ((show 73684 ≤ stepB.t by decide +kernel).trans hk) hs _ _ _

theorem tripleB {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    let L := low 9 1000000 n
    min (L 2) 653460 + min (L 3) 903890 + min (L 7) 1000000 < 2414100 := by
  have h := Gain.row_holds stepB rfl rfl rfl (by decide +kernel) checkedB commonB hn hn9
  change min (1 * low 9 1000000 n 2) 653460 + min (1 * low 9 1000000 n 3) 903890 +
    min (0 * low 9 1000000 n 5) 0 + min (1 * low 9 1000000 n 7) 1000000 < 2414100 at h
  simpa only [one_mul, zero_mul, min_self, Nat.add_zero] using h

end Erdos699.Peaks.Eight
