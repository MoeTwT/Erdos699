module

public import Erdos699.EightFourFloorCellsData
public import Erdos699.EightFourFloorPacked
public import Erdos699.EightFourFloorExact0
public import Erdos699.EightFourFloorExact1
public import Erdos699.EightFourFloorExact2
public import Erdos699.EightFourFloorWide0
public import Erdos699.EightFourFloorWide1
public import Erdos699.EightFourFloorWide2
import Mathlib.Tactic.FinCases

/-!
# Explicit lower bound for the numerator of a nonzero four-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Floor
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 27 54718 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 52428800 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      windows0
      (Packed.join
      windows1
      windows2)))
      (Bands.join
      wide0
      (Bands.join
      wide1
      wide2))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (432*r) (700000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem rank_bound {r A : ℕ} (hr : 5000 ≤ r) (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best (mult r) p (432*r))) ≤ A * (∏ p ∈ s, p)^2) :
    61580/1000000 * ((432*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ Real.log (A:ℝ) :=
  explicit_bound entropy hr (all_powers r) ha hprod

theorem rank_of_counts {r A : ℕ} {m : Fin 4 → ℕ} (hr : 5000 ≤ r)
    (h₀ : m 0 = 2516*r) (h₁ : m 1 = 2392*r) (h₂ : m 2 = 2639*r) (h₃ : m 3 = 2453*r)
    (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best m p (432*r))) ≤ A * (∏ p ∈ s, p)^2) :
    61580/1000000 * ((432*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ Real.log (A:ℝ) := by
  have hm : m = mult r := by
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  subst m
  exact rank_bound hr ha hprod


open Polynomial

theorem rank_minor {r n : ℕ} {m : Fin 4 → ℕ} {P : ℚ[X]} (hn : 2 ≤ n) (hr : 5000 ≤ r)
    (h₀ : m 0 = 2516*r) (h₁ : m 1 = 2392*r) (h₂ : m 2 = 2639*r) (h₃ : m 3 = 2453*r)
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (values n i)) :
    ∃ e : Fin (432*r) ↪ Fin (432*r+2),
      let q := ((hankel (denominator poles m) P (432*r)).submatrix id e).det
      q ≠ 0 ∧ 61580/1000000 * ((432*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤
        Real.log (q.num.natAbs:ℝ) := by
  have hm : ∀ i, 432*r < m i := by
    intro i
    fin_cases i
    · exact lt_of_lt_of_eq (by omega) h₀.symm
    · exact lt_of_lt_of_eq (by omega) h₁.symm
    · exact lt_of_lt_of_eq (by omega) h₂.symm
    · exact lt_of_lt_of_eq (by omega) h₃.symm
  obtain ⟨e,hq,hprod⟩ := prime_product hn hm hp
  exact ⟨e,hq,rank_of_counts hr h₀ h₁ h₂ h₃
    (Int.natAbs_pos.mpr (fun h => hq (Rat.num_eq_zero.mp h))) hprod⟩

end Erdos699.Peaks.Eight.FourPoint.Floor
