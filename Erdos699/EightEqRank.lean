module

public import Erdos699.EightHkBudget
public import Erdos699.EightEqCellsData
public import Erdos699.EightEqPacked
public import Erdos699.EightEqExact0
public import Erdos699.EightEqExact1
public import Erdos699.EightEqExact2
public import Erdos699.EightEqExact3
public import Erdos699.EightEqExact4
public import Erdos699.EightEqExact5
public import Erdos699.EightEqExact6
public import Erdos699.EightEqExact7
public import Erdos699.EightEqExact8
public import Erdos699.EightEqExact9
public import Erdos699.EightEqExact10
public import Erdos699.EightEqWide0
public import Erdos699.EightEqWide1
public import Erdos699.EightEqWide2
public import Erdos699.EightEqWide3
public import Erdos699.EightEqWide4
public import Erdos699.EightEqWide5
public import Erdos699.EightEqWide6
public import Erdos699.EightEqWide7
public import Erdos699.EightEqWide8
public import Erdos699.EightEqWide9
public import Erdos699.EightEqWide10
public import Erdos699.EightEqWide11

/-!
# Explicit lower bound for the numerator of a nonzero four-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.EqualFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 29 162027 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 104857600 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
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
      windows10)))))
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
      wide9
      (Bands.join
      wide10
      wide11))))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (250*r) (800000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem rank_bound {r A : ℕ} (hr : 5000 ≤ r) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best (mult r) p (250*r))) ≤ A * (∏ p ∈ s, p)^2) :
    87720/1000000 * ((250*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ Real.log (A:ℝ) :=
  explicit_bound entropy hr (all_powers r) ha hprod

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.RankBound 87720 := by
  intro r A hr ha hprod
  have hm : (fun _ : Fin 4 => 2500*r) = mult r := by
    funext i
    fin_cases i <;> rfl
  rw [hm] at hprod
  exact rank_bound hr ha hprod

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
