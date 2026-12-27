module

public import Erdos699.EightHkPairBudget
public import Erdos699.EightP27aCellsData
public import Erdos699.EightP27aPacked
public import Erdos699.EightP27aExact0
public import Erdos699.EightP27aExact1
public import Erdos699.EightP27aExact2
public import Erdos699.EightP27aExact3
public import Erdos699.EightP27aExact4
public import Erdos699.EightP27aExact5
public import Erdos699.EightP27aExact6
public import Erdos699.EightP27aExact7
public import Erdos699.EightP27aExact8
public import Erdos699.EightP27aExact9
public import Erdos699.EightP27aExact10
public import Erdos699.EightP27aExact11
public import Erdos699.EightP27aExact12
public import Erdos699.EightP27aExact13
public import Erdos699.EightP27aWide0
public import Erdos699.EightP27aWide1
public import Erdos699.EightP27aWide2
public import Erdos699.EightP27aWide3
public import Erdos699.EightP27aWide4
public import Erdos699.EightP27aWide5
public import Erdos699.EightP27aWide6
public import Erdos699.EightP27aWide7
public import Erdos699.EightP27aWide8
public import Erdos699.EightP27aWide9
public import Erdos699.EightP27aWide10

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27aFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 34 1176000 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 209715200 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
      (Packed.join
      windows0
      (Packed.join
      windows1
      windows2))
      (Packed.join
      (Packed.join
      windows3
      windows4)
      (Packed.join
      windows5
      windows6)))
      (Packed.join
      (Packed.join
      windows7
      (Packed.join
      windows8
      windows9))
      (Packed.join
      (Packed.join
      windows10
      windows11)
      (Packed.join
      windows12
      windows13)))))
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
      (Bands.join
      wide6
      wide7))
      (Bands.join
      wide8
      (Bands.join
      wide9
      wide10))))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (288*r) (2400000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem rank_bound {r A : ℕ} (hr : 4597 ≤ r) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best (mult r) p (288*r))) ≤ A * (∏ p ∈ s, p)^2) :
    81400/1000000 * ((288*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ Real.log (A:ℝ) :=
  explicit_bound entropy hr (all_powers r) ha hprod

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2345 4676 2979 0 288 4597 81400 := by
  intro r A hr ha hprod
  have hm : ![2345*r,4676*r,2979*r,0*r] = mult r := by
    funext i
    fin_cases i <;> rfl
  rw [hm] at hprod
  exact rank_bound hr ha hprod

end Erdos699.Peaks.Eight.FourPoint.P27aFloor
