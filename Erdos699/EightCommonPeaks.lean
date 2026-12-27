module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightCarry13_12_24
import all Erdos699.EightCarry12_21_17

/-!
# Two three-prime bounds valid independently of the four positions

For the first bound the roles of the last two orders in the carry
certificate are exchanged. The extra shift by one is applied only after
the permutation, using the symmetry of the unshifted carry count.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

namespace NewCarry
open Erdos699.Seven.Analytic

private theorem swap_last (x y z q : ℕ) :
    doubleCarry x y z q = doubleCarry x z y q := by
  unfold doubleCarry
  rw [show x+y+z = x+z+y by omega, show x/q+y/q+z/q = x/q+z/q+y/q by omega]

theorem f12_17_21 {k s : ℕ} (hk : 54101 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Triple.Common (48*k) (68*k+s) (84*k) (1469842148^k) A B D := by
  refine Pade.Triple.common_of_sweep (x:=48) (y:=68) (z:=84) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  rw [swap_last]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end NewCarry

namespace CommonPeaks
open Nine

private def u : Three.Data :=
  Gain.make 48 68 84 238459 166977 1469842148 1000 99999 24148 2260272 579999 836860 853435

private theorem u_ok : u.gained 1469842148 1000000 100000000 := by decide +kernel

private theorem u_common : u.commonGain 1469842148 := by
  intro k s hk hs
  exact NewCarry.f12_17_21 ((show 54101 ≤ u.t by decide +kernel).trans hk) hs _ _ _

theorem first {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    min (low 9 1000000 n 2) 579999 + min (low 9 1000000 n 3) 836860 +
      min (low 9 1000000 n 7) 853435 < 2260272 :=
  Grid.triple hn hn9 u rfl rfl rfl (by decide +kernel) u_ok u_common

private def v : Three.Data :=
  Gain.make 52 48 96 197338 138558 3215015770 979 102144 23284 2271700 510724 958424 825861

private theorem v_ok : v.gained 3215015770 1000000 100000000 := by decide +kernel

private theorem v_common : v.commonGain 3215015770 := by
  intro k s hk hs
  exact NewCarry.f13_12_24 ((show 57932 ≤ v.t by decide +kernel).trans hk) hs _ _ _

theorem second {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    min (low 9 1000000 n 2) 510724 + min (low 9 1000000 n 3) 958424 +
      min (low 9 1000000 n 7) 825861 < 2271700 :=
  Grid.triple hn hn9 v rfl rfl rfl (by decide +kernel) v_ok v_common

theorem profile {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (h2 : 579999 ≤ low 9 1000000 n 2) (h3 : 835000 ≤ low 9 1000000 n 3) :
    low 9 1000000 n 7 ≤ 845272 := by
  have h := first hn hn9
  clear hn
  omega

end CommonPeaks
end Erdos699.Peaks.Eight
