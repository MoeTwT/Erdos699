module

public import Erdos699.EightHkPairBudget
public import Erdos699.EightP27cCellsData
public import Erdos699.EightP27cPacked
public import Erdos699.EightP27cExact0
public import Erdos699.EightP27cExact1
public import Erdos699.EightP27cExact2
public import Erdos699.EightP27cExact3
public import Erdos699.EightP27cExact4
public import Erdos699.EightP27cExact5
public import Erdos699.EightP27cExact6
public import Erdos699.EightP27cExact7
public import Erdos699.EightP27cExact8
public import Erdos699.EightP27cExact9
public import Erdos699.EightP27cExact10
public import Erdos699.EightP27cExact11
public import Erdos699.EightP27cExact12
public import Erdos699.EightP27cExact13
public import Erdos699.EightP27cExact14
public import Erdos699.EightP27cExact15
public import Erdos699.EightP27cExact16
public import Erdos699.EightP27cExact17
public import Erdos699.EightP27cExact18
public import Erdos699.EightP27cExact19
public import Erdos699.EightP27cExact20
public import Erdos699.EightP27cWide0
public import Erdos699.EightP27cWide1
public import Erdos699.EightP27cWide2
public import Erdos699.EightP27cWide3
public import Erdos699.EightP27cWide4
public import Erdos699.EightP27cWide5
public import Erdos699.EightP27cWide6
public import Erdos699.EightP27cWide7
public import Erdos699.EightP27cWide8
public import Erdos699.EightP27cWide9

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 34 1176000 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 157286400 := by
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
      windows6)
      (Packed.join
      windows7
      (Packed.join
      windows8
      windows9))))
      (Packed.join
      (Packed.join
      (Packed.join
      windows10
      windows11)
      (Packed.join
      windows12
      (Packed.join
      windows13
      windows14)))
      (Packed.join
      (Packed.join
      windows15
      (Packed.join
      windows16
      windows17))
      (Packed.join
      windows18
      (Packed.join
      windows19
      windows20))))))
      (Bands.join
      (Bands.join
      (Bands.join
      wide0
      wide1)
      (Bands.join
      wide2
      (Bands.join
      wide3
      wide4)))
      (Bands.join
      (Bands.join
      wide5
      wide6)
      (Bands.join
      wide7
      (Bands.join
      wide8
      wide9))))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (177*r) (2400000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem rank_bound {r A : ℕ} (hr : 4493 ≤ r) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best (mult r) p (177*r))) ≤ A * (∏ p ∈ s, p)^2) :
    91650/1000000 * ((177*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ Real.log (A:ℝ) :=
  explicit_bound entropy hr (all_powers r) ha hprod

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2277 4565 3158 0 177 4493 91650 := by
  intro r A hr ha hprod
  have hm : ![2277*r,4565*r,3158*r,0*r] = mult r := by
    funext i
    fin_cases i <;> rfl
  rw [hm] at hprod
  exact rank_bound hr ha hprod

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
