module

public import Erdos699.EightHkPairBudget
public import Erdos699.EightP23fCellsData
public import Erdos699.EightP23fPacked
public import Erdos699.EightP23fExact0
public import Erdos699.EightP23fExact1
public import Erdos699.EightP23fExact2
public import Erdos699.EightP23fExact3
public import Erdos699.EightP23fExact4
public import Erdos699.EightP23fExact5
public import Erdos699.EightP23fExact6
public import Erdos699.EightP23fExact7
public import Erdos699.EightP23fExact8
public import Erdos699.EightP23fExact9
public import Erdos699.EightP23fExact10
public import Erdos699.EightP23fExact11
public import Erdos699.EightP23fExact12
public import Erdos699.EightP23fExact13
public import Erdos699.EightP23fExact14
public import Erdos699.EightP23fExact15
public import Erdos699.EightP23fExact16
public import Erdos699.EightP23fExact17
public import Erdos699.EightP23fExact18
public import Erdos699.EightP23fExact19
public import Erdos699.EightP23fExact20
public import Erdos699.EightP23fExact21
public import Erdos699.EightP23fExact22
public import Erdos699.EightP23fExact23
public import Erdos699.EightP23fExact24
public import Erdos699.EightP23fExact25
public import Erdos699.EightP23fExact26
public import Erdos699.EightP23fExact27
public import Erdos699.EightP23fExact28
public import Erdos699.EightP23fExact29
public import Erdos699.EightP23fExact30
public import Erdos699.EightP23fExact31
public import Erdos699.EightP23fExact32
public import Erdos699.EightP23fWide0
public import Erdos699.EightP23fWide1
public import Erdos699.EightP23fWide2
public import Erdos699.EightP23fWide3
public import Erdos699.EightP23fWide4
public import Erdos699.EightP23fWide5
public import Erdos699.EightP23fWide6
public import Erdos699.EightP23fWide7
public import Erdos699.EightP23fWide8
public import Erdos699.EightP23fWide9
public import Erdos699.EightP23fWide10
public import Erdos699.EightP23fWide11
public import Erdos699.EightP23fWide12

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 34 1176000 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 629145600 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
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
      windows7)))
      (Packed.join
      (Packed.join
      (Packed.join
      windows8
      windows9)
      (Packed.join
      windows10
      windows11))
      (Packed.join
      (Packed.join
      windows12
      windows13)
      (Packed.join
      windows14
      windows15))))
      (Packed.join
      (Packed.join
      (Packed.join
      (Packed.join
      windows16
      windows17)
      (Packed.join
      windows18
      windows19))
      (Packed.join
      (Packed.join
      windows20
      windows21)
      (Packed.join
      windows22
      windows23)))
      (Packed.join
      (Packed.join
      (Packed.join
      windows24
      windows25)
      (Packed.join
      windows26
      windows27))
      (Packed.join
      (Packed.join
      windows28
      windows29)
      (Packed.join
      windows30
      (Packed.join
      windows31
      windows32)))))))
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
    Test pos neg fees4 (mult r) (10000*r) (316*r) (2400000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem rank_bound {r A : ℕ} (hr : 4239 ≤ r) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best (mult r) p (316*r))) ≤ A * (∏ p ∈ s, p)^2) :
    80557/1000000 * ((316*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ Real.log (A:ℝ) :=
  explicit_bound entropy hr (all_powers r) ha hprod

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2298 0 4624 3078 316 4239 80557 := by
  intro r A hr ha hprod
  have hm : ![2298*r,0*r,4624*r,3078*r] = mult r := by
    funext i
    fin_cases i <;> rfl
  rw [hm] at hprod
  exact rank_bound hr ha hprod

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
