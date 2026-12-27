module

public import Erdos699.EightHkPairBudget
public import Erdos699.EightP27bCellsData
public import Erdos699.EightP27bPacked
public import Erdos699.EightP27bExact0
public import Erdos699.EightP27bExact1
public import Erdos699.EightP27bExact2
public import Erdos699.EightP27bExact3
public import Erdos699.EightP27bExact4
public import Erdos699.EightP27bExact5
public import Erdos699.EightP27bExact6
public import Erdos699.EightP27bExact7
public import Erdos699.EightP27bWide0
public import Erdos699.EightP27bWide1
public import Erdos699.EightP27bWide2
public import Erdos699.EightP27bWide3
public import Erdos699.EightP27bWide4
public import Erdos699.EightP27bWide5
public import Erdos699.EightP27bWide6
public import Erdos699.EightP27bWide7
public import Erdos699.EightP27bWide8
public import Erdos699.EightP27bWide9
public import Erdos699.EightP27bWide10
public import Erdos699.EightP27bWide11
public import Erdos699.EightP27bWide12

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 32 1171792 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 157286400 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
      (Packed.join
      windows0
      windows1)
      (Packed.join
      windows2
      windows3))
      (Packed.join
      (Packed.join
      windows4
      windows5)
      (Packed.join
      windows6
      windows7))))
      (Bands.join
      (Bands.join
      (Bands.join
      wide0
      (Bands.join
      wide1
      wide2))
      (Bands.join
      wide3
      (Bands.join
      wide4
      wide5)))
      (Bands.join
      (Bands.join
      wide6
      (Bands.join
      wide7
      wide8))
      (Bands.join
      (Bands.join
      wide9
      wide10)
      (Bands.join
      wide11
      wide12))))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (564*r) (2400000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem rank_bound {r A : ℕ} (hr : 4680 ≤ r) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best (mult r) p (564*r))) ≤ A * (∏ p ∈ s, p)^2) :
    97620/1000000 * ((564*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ Real.log (A:ℝ) :=
  explicit_bound entropy hr (all_powers r) ha hprod

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2250 4108 3642 0 564 4680 97620 := by
  intro r A hr ha hprod
  have hm : ![2250*r,4108*r,3642*r,0*r] = mult r := by
    funext i
    fin_cases i <;> rfl
  rw [hm] at hprod
  exact rank_bound hr ha hprod

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
