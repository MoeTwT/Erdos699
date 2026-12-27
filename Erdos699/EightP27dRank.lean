module

public import Erdos699.EightHkPairBudget
public import Erdos699.EightP27dCellsData
public import Erdos699.EightP27dPacked
public import Erdos699.EightP27dExact0
public import Erdos699.EightP27dExact1
public import Erdos699.EightP27dExact2
public import Erdos699.EightP27dExact3
public import Erdos699.EightP27dExact4
public import Erdos699.EightP27dExact5
public import Erdos699.EightP27dExact6
public import Erdos699.EightP27dExact7
public import Erdos699.EightP27dExact8
public import Erdos699.EightP27dExact9
public import Erdos699.EightP27dExact10
public import Erdos699.EightP27dExact11
public import Erdos699.EightP27dExact12
public import Erdos699.EightP27dExact13
public import Erdos699.EightP27dExact14
public import Erdos699.EightP27dExact15
public import Erdos699.EightP27dExact16
public import Erdos699.EightP27dExact17
public import Erdos699.EightP27dExact18
public import Erdos699.EightP27dExact19
public import Erdos699.EightP27dExact20
public import Erdos699.EightP27dExact21
public import Erdos699.EightP27dWide0
public import Erdos699.EightP27dWide1
public import Erdos699.EightP27dWide2
public import Erdos699.EightP27dWide3
public import Erdos699.EightP27dWide4
public import Erdos699.EightP27dWide5
public import Erdos699.EightP27dWide6
public import Erdos699.EightP27dWide7
public import Erdos699.EightP27dWide8
public import Erdos699.EightP27dWide9
public import Erdos699.EightP27dWide10
public import Erdos699.EightP27dWide11
public import Erdos699.EightP27dWide12
public import Erdos699.EightP27dWide13
public import Erdos699.EightP27dWide14

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 33 1176000 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 629145600 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
      (Packed.join
      (Packed.join
      windows0
      windows1)
      (Packed.join
      windows2
      (Packed.join
      windows3
      windows4)))
      (Packed.join
      (Packed.join
      windows5
      (Packed.join
      windows6
      windows7))
      (Packed.join
      windows8
      (Packed.join
      windows9
      windows10))))
      (Packed.join
      (Packed.join
      (Packed.join
      windows11
      windows12)
      (Packed.join
      windows13
      (Packed.join
      windows14
      windows15)))
      (Packed.join
      (Packed.join
      windows16
      (Packed.join
      windows17
      windows18))
      (Packed.join
      windows19
      (Packed.join
      windows20
      windows21))))))
      (Bands.join
      (Bands.join
      (Bands.join
      wide0
      (Bands.join
      wide1
      wide2))
      (Bands.join
      (Bands.join
      wide3
      wide4)
      (Bands.join
      wide5
      wide6)))
      (Bands.join
      (Bands.join
      (Bands.join
      wide7
      wide8)
      (Bands.join
      wide9
      wide10))
      (Bands.join
      (Bands.join
      wide11
      wide12)
      (Bands.join
      wide13
      wide14))))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (495*r) (2400000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem rank_bound {r A : ℕ} (hr : 4568 ≤ r) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best (mult r) p (495*r))) ≤ A * (∏ p ∈ s, p)^2) :
    107100/1000000 * ((495*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ Real.log (A:ℝ) :=
  explicit_bound entropy hr (all_powers r) ha hprod

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2225 3686 4089 0 495 4568 107100 := by
  intro r A hr ha hprod
  have hm : ![2225*r,3686*r,4089*r,0*r] = mult r := by
    funext i
    fin_cases i <;> rfl
  rw [hm] at hprod
  exact rank_bound hr ha hprod

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
