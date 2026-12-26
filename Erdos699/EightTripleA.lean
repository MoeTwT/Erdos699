module

public import Erdos699.NineGainRows
import all Erdos699.NineGcd3_3_5

/-!
# Three-prime bounds for a large power of three

Use the (3, 3, 5) factorial-ratio estimate with the three residual
forms for 81 = 32 + 49. There is no restriction on the peak positions.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

theorem gain335 {k s : ℕ} (hk : 45454 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Triple.Common (30*k) (30*k+s) (50*k) (4625864^k) A B D := by
  refine Pade.Triple.common_of_sweep (x:=30) (y:=30) (z:=50) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors

namespace Erdos699.Peaks.Eight
open Nine

set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1000000000

private def stepA : Three.Data :=
  Gain.make 30 30 50 199755 149653 4625864 498 200000 6800 2388400 602400 1000000 901950

private theorem checkedA : stepA.gained 4625864 1000000 100000000 := by decide +kernel

private theorem commonA : stepA.commonGain 4625864 := by
  intro k s hk hs
  exact Fourteen.Factors.gain335 ((show 45454 ≤ stepA.t by decide +kernel).trans hk) hs _ _ _

theorem tripleA {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    let L := low 9 1000000 n
    min (L 2) 602400 + min (L 3) 1000000 + min (L 7) 901950 < 2388400 := by
  have h := Gain.row_holds stepA rfl rfl rfl (by decide +kernel) checkedA commonA hn hn9
  change min (1 * low 9 1000000 n 2) 602400 + min (1 * low 9 1000000 n 3) 1000000 +
    min (0 * low 9 1000000 n 5) 0 + min (1 * low 9 1000000 n 7) 901950 < 2388400 at h
  simpa only [one_mul, zero_mul, min_self, Nat.add_zero] using h

end Erdos699.Peaks.Eight
