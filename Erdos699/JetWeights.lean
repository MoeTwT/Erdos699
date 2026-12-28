module

public import Erdos699.JetDimension
public import Erdos699.JetGrid
public import Erdos699.JetGrowth

/-!
# Exact weight data for the three placements

Profile A puts depth 0.71 at row 0 (2015 and 1025). Profile B puts that depth
at row 1 (5102). The other three occupied rows have depth 0.72.
All coefficients below are scaled by 200.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def rowsA : Fin 8 → ℕ := ![58, 56, 56, 200, 200, 56, 200, 200]
def rowsB : Fin 8 → ℕ := ![56, 58, 56, 200, 200, 56, 200, 200]

/-- Each placement lists the positions for 2, 3, 5 and 7 in order. -/
def profile (s : Fin 4 → Fin 8) (t : Fin 8) : ℕ :=
  200 - ∑ j : Fin 4, if s j = t then (![144, 142, 144, 144] : Fin 4 → ℕ) j else 0

theorem placements :
    profile ![2, 0, 1, 5] = rowsA ∧ profile ![1, 0, 2, 5] = rowsA ∧
    profile ![5, 1, 0, 2] = rowsB := by
  refine ⟨funext ?_, funext ?_, funext ?_⟩ <;> decide +kernel

def lineWeights : Fin 12 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2]

def residualA : Fin 36 → ℕ :=
  ![56, 26, 26, 16, 18, 16, 45, 47, 47, 45, 33, 39, 38, 39, 33, 0, 12, 13,
    13, 12, 0, 7, 25, 39, 43, 39, 25, 7, 0, 16, 31, 45, 45, 31, 16, 0]

def residualB : Fin 36 → ℕ :=
  ![54, 27, 27, 16, 18, 16, 45, 47, 47, 45, 33, 39, 38, 39, 33, 0, 11, 14,
    14, 11, 0, 8, 25, 39, 41, 39, 25, 8, 0, 16, 30, 46, 46, 30, 16, 0]

theorem line_total : 200 = 186 + ∑ l, lineWeights l := by decide +kernel

theorem coverA : ∀ i, weightsA i ≤ residualA i + ∑ l, lineWeights l * hit l i := by
  decide +kernel

theorem coverB : ∀ i, weightsB i ≤ residualB i + ∑ l, lineWeights l * hit l i := by
  decide +kernel

theorem safeA : ∀ l, (∑ i, weightsA i * hit l i) ≤ 200 := by decide +kernel
theorem safeB : ∀ l, (∑ i, weightsB i * hit l i) ≤ 200 := by decide +kernel

theorem totalsA : ∀ t, rowsA t ≤ ∑ i with row i = t, weightsA i := by decide +kernel
theorem totalsB : ∀ t, rowsB t ≤ ∑ i with row i = t, weightsB i := by decide +kernel

theorem jet_sizes : (∑ i, tri (residualA i)) = 17374 ∧
    (∑ i, tri (residualB i)) = 17282 ∧ tri 186 = 17391 := by decide +kernel

/-- The row obstruction when the ordinary or symmetric dimension test
succeeds after removing factors with total point weight at most their cost. -/
theorem dimension_rows (b : Fin 36 → ℕ) (q : Fin 8 → ℕ)
    (hq : ∀ t, q t ≤ ∑ i with row i = t, b i)
    (hdim : ∀ d (r : Fin 36 → ℕ), (∑ i, r i * (r i + 1)) ≤ d * (d + 4) →
      (∑ i, b i * r i) ≤ 200 * d)
    (d e : ℕ) (r s : Fin 36 → ℕ) (m : Fin 8 → ℕ)
    (hm : ∀ i, m (row i) ≤ r i + s i)
    (hr : (∑ i, r i * (r i + 1)) ≤ d * (d + 4))
    (hs : (∑ i, b i * s i) ≤ 200 * e) :
    (∑ t, q t * m t) ≤ 200 * (d + e) := by
  apply row_bound row b (fun i => r i + s i) q m hq hm
  simp only [Nat.mul_add, Finset.sum_add_distrib]
  exact Nat.add_le_add (hdim d r hr) hs

theorem dimension_2015_1025 (d e : ℕ) (r s : Fin 36 → ℕ) (m : Fin 8 → ℕ)
    (hm : ∀ i, m (row i) ≤ r i + s i)
    (hr : (∑ i, r i * (r i + 1)) ≤ d * (d + 4))
    (hs : (∑ i, weightsA i * s i) ≤ 200 * e) :
    (∑ t, rowsA t * m t) ≤ 200 * (d + e) :=
  dimension_rows weightsA rowsA totalsA dimensionA d e r s m hm hr hs

theorem dimension_5102 (d e : ℕ) (r s : Fin 36 → ℕ) (m : Fin 8 → ℕ)
    (hm : ∀ i, m (row i) ≤ r i + s i)
    (hr : (∑ i, r i * (r i + 1)) ≤ d * (d + 4))
    (hs : (∑ i, weightsB i * s i) ≤ 200 * e) :
    (∑ t, rowsB t * m t) ≤ 200 * (d + e) :=
  dimension_rows weightsB rowsB totalsB dimensionB d e r s m hm hr hs

end Erdos699.JetCover.Grid
