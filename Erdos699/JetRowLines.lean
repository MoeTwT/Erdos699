module

public import Erdos699.JetWeights

/-!
# Line bounds for lower multiplicities shared by a whole row

The vertical axis meets each row once. The diagonals at 3, 4, 6 and 7
meet all four, five, seven and eight points of their respective rows.
These five lines suffice when a single multiplicity vector dominates
the row lower bounds and satisfies the line inequalities.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Prices assigned to lines can be summed along each row before applying
the common lower multiplicity of that row. -/
theorem row_line_prices (a : Fin 12 → ℕ) (q : Fin 8 → ℕ)
    (hq : ∀ t, q t ≤ ∑ i with row i = t, ∑ l, a l * hit l i)
    (d : ℕ) (m : Fin 36 → ℕ) (r : Fin 8 → ℕ)
    (hm : ∀ i, r (row i) ≤ m i) (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) :
    (∑ t, q t * r t) ≤ (∑ l, a l) * d := by
  apply row_bound row (fun i => ∑ l, a l * hit l i) m q r hq hm
  simp_rw [Finset.sum_mul, Nat.mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (hl l)

def rowCap : Fin 8 → ℕ :=
  ![300000,300000,300000,1000000,1000000,300000,1000000,1000000]

private def fivePrices : Fin 12 → ℕ :=
  ![300000,0,87500,0,0,100000,0,0,0,0,140000,175000]

private theorem five_totals :
    ∀ t, rowCap t = ∑ i with row i = t, ∑ l, fivePrices l * hit l i := by
  decide +kernel

/-- The coefficient is 300000 + 700000 (1/4 + 1/5 + 1/7 + 1/8).
No genus hypothesis is needed. -/
theorem row_line_bound (q : Fin 8 → ℕ) (hq : ∀ t, q t ≤ rowCap t)
    (d : ℕ) (m : Fin 36 → ℕ) (r : Fin 8 → ℕ)
    (hm : ∀ i, r (row i) ≤ m i) (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) :
    (∑ t, q t * r t) ≤ 802500 * d := by
  have hs : (∑ l, fivePrices l) = 802500 := by decide +kernel
  rw [← hs]
  exact row_line_prices fivePrices q (fun t => (hq t).trans_eq (five_totals t)) d m r hm hl

theorem row_line_no_excess (q : Fin 8 → ℕ) (hq : ∀ t, q t ≤ rowCap t)
    (d : ℕ) (m : Fin 36 → ℕ) (r : Fin 8 → ℕ)
    (hm : ∀ i, r (row i) ≤ m i) (hl : ∀ l, (∑ i, hit l i * m i) ≤ d)
    (he : 1000000 * d < ∑ t, q t * r t) : False := by
  exact he.not_ge ((row_line_bound q hq d m r hm hl).trans
    (Nat.mul_le_mul_right d (by decide : 802500 ≤ 1000000)))

/-- Sharpness for the numerical hypotheses, even with the genus budget.
This asserts no existence of a curve with the given multiplicities. -/
theorem row_line_sharp :
    ∃ (m : Fin 36 → ℕ) (r : Fin 8 → ℕ), (∀ i, r (row i) ≤ m i) ∧
      (∀ l, (∑ i, hit l i * m i) ≤ 280) ∧
      (∑ i, m i * (m i - 1)) ≤ (280 - 1) * (280 - 2) ∧
      (∑ t, rowCap t * r t) = 802500 * 280 := by
  let r : Fin 8 → ℕ := ![79,0,0,70,56,0,40,35]
  refine ⟨fun i => r (row i),r,fun _ => le_rfl,?_⟩
  unfold r
  decide +kernel

end Erdos699.JetCover.Grid
