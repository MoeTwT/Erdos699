module

public import Erdos699.EightHkPairBudget
public import Erdos699.EightP23eCellsData
public import Erdos699.EightP23ePacked
public import Erdos699.EightP23eExact0
public import Erdos699.EightP23eExact1
public import Erdos699.EightP23eExact2
public import Erdos699.EightP23eExact3
public import Erdos699.EightP23eExact4
public import Erdos699.EightP23eExact5
public import Erdos699.EightP23eExact6
public import Erdos699.EightP23eExact7
public import Erdos699.EightP23eExact8
public import Erdos699.EightP23eExact9
public import Erdos699.EightP23eExact10
public import Erdos699.EightP23eExact11
public import Erdos699.EightP23eExact12
public import Erdos699.EightP23eExact13
public import Erdos699.EightP23eExact14
public import Erdos699.EightP23eExact15
public import Erdos699.EightP23eExact16
public import Erdos699.EightP23eExact17
public import Erdos699.EightP23eExact18
public import Erdos699.EightP23eExact19
public import Erdos699.EightP23eExact20
public import Erdos699.EightP23eExact21
public import Erdos699.EightP23eExact22
public import Erdos699.EightP23eExact23
public import Erdos699.EightP23eExact24
public import Erdos699.EightP23eExact25
public import Erdos699.EightP23eExact26
public import Erdos699.EightP23eExact27
public import Erdos699.EightP23eWide0
public import Erdos699.EightP23eWide1
public import Erdos699.EightP23eWide2
public import Erdos699.EightP23eWide3
public import Erdos699.EightP23eWide4
public import Erdos699.EightP23eWide5
public import Erdos699.EightP23eWide6
public import Erdos699.EightP23eWide7
public import Erdos699.EightP23eWide8
public import Erdos699.EightP23eWide9
public import Erdos699.EightP23eWide10
public import Erdos699.EightP23eWide11
public import Erdos699.EightP23eWide12
public import Erdos699.EightP23eWide13

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 33 1159842 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 629145600 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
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
      windows13))))
      (Packed.join
      (Packed.join
      (Packed.join
      windows14
      (Packed.join
      windows15
      windows16))
      (Packed.join
      (Packed.join
      windows17
      windows18)
      (Packed.join
      windows19
      windows20)))
      (Packed.join
      (Packed.join
      windows21
      (Packed.join
      windows22
      windows23))
      (Packed.join
      (Packed.join
      windows24
      windows25)
      (Packed.join
      windows26
      windows27))))))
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
      wide7
      (Bands.join
      wide8
      wide9))
      (Bands.join
      (Bands.join
      wide10
      wide11)
      (Bands.join
      wide12
      wide13))))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (530*r) (2400000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem rank_bound {r A : ℕ} (hr : 4334 ≤ r) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best (mult r) p (530*r))) ≤ A * (∏ p ∈ s, p)^2) :
    90357/1000000 * ((530*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ Real.log (A:ℝ) :=
  explicit_bound entropy hr (all_powers r) ha hprod

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2195 0 4221 3584 530 4334 90357 := by
  intro r A hr ha hprod
  have hm : ![2195*r,0*r,4221*r,3584*r] = mult r := by
    funext i
    fin_cases i <;> rfl
  rw [hm] at hprod
  exact rank_bound hr ha hprod

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
