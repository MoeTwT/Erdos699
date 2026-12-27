module

public import Erdos699.EightHkPairBudget
public import Erdos699.EightP23bCellsData
public import Erdos699.EightP23bPacked
public import Erdos699.EightP23bExact0
public import Erdos699.EightP23bExact1
public import Erdos699.EightP23bExact2
public import Erdos699.EightP23bExact3
public import Erdos699.EightP23bExact4
public import Erdos699.EightP23bExact5
public import Erdos699.EightP23bExact6
public import Erdos699.EightP23bExact7
public import Erdos699.EightP23bExact8
public import Erdos699.EightP23bExact9
public import Erdos699.EightP23bExact10
public import Erdos699.EightP23bExact11
public import Erdos699.EightP23bExact12
public import Erdos699.EightP23bExact13
public import Erdos699.EightP23bExact14
public import Erdos699.EightP23bExact15
public import Erdos699.EightP23bExact16
public import Erdos699.EightP23bExact17
public import Erdos699.EightP23bExact18
public import Erdos699.EightP23bExact19
public import Erdos699.EightP23bExact20
public import Erdos699.EightP23bWide0
public import Erdos699.EightP23bWide1
public import Erdos699.EightP23bWide2
public import Erdos699.EightP23bWide3
public import Erdos699.EightP23bWide4
public import Erdos699.EightP23bWide5
public import Erdos699.EightP23bWide6
public import Erdos699.EightP23bWide7
public import Erdos699.EightP23bWide8
public import Erdos699.EightP23bWide9

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23bFloor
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
    Test pos neg fees4 (mult r) (10000*r) (171*r) (2400000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem rank_bound {r A : ℕ} (hr : 3918 ≤ r) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best (mult r) p (171*r))) ≤ A * (∏ p ∈ s, p)^2) :
    149160/1000000 * ((171*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ Real.log (A:ℝ) :=
  explicit_bound entropy hr (all_powers r) ha hprod

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 1997 0 3955 4048 171 3918 149160 := by
  intro r A hr ha hprod
  have hm : ![1997*r,0*r,3955*r,4048*r] = mult r := by
    funext i
    fin_cases i <;> rfl
  rw [hm] at hprod
  exact rank_bound hr ha hprod

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
