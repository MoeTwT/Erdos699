module

public import Erdos699.JetGrowth

/-!
# Passing strict point-weight excess to a factor

Index repeated factors by distinct elements of a finite set. Multiplicities
may be underestimated and the total degree may be overestimated. Row lower
bounds are used once, on the product, before selecting any single factor.
-/

@[expose] public section
namespace Erdos699.JetCover

variable {ι α ρ : Type} [Fintype ι] {S d : ℕ}

/-- Point-weight bounds add across the factors. -/
theorem point_bound_of_factors (s : Finset α) (b m : ι → ℕ)
    (e : α → ℕ) (u : α → ι → ℕ)
    (hd : (∑ a ∈ s, e a) ≤ d) (hm : ∀ i, m i ≤ ∑ a ∈ s, u a i)
    (h : ∀ a ∈ s, (∑ i, b i * u a i) ≤ S * e a) :
    (∑ i, b i * m i) ≤ S * d := by
  calc
    _ ≤ ∑ i, b i * ∑ a ∈ s, u a i :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hm i)
    _ = ∑ a ∈ s, ∑ i, b i * u a i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ a ∈ s, S * e a := Finset.sum_le_sum h
    _ ≤ S * d := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hd

/-- Some factor has strict point-weight excess if the product does. -/
theorem exists_point_excess_factor (s : Finset α) (b m : ι → ℕ)
    (e : α → ℕ) (u : α → ι → ℕ)
    (hd : (∑ a ∈ s, e a) ≤ d) (hm : ∀ i, m i ≤ ∑ a ∈ s, u a i)
    (h : S * d < ∑ i, b i * m i) :
    ∃ a ∈ s, S * e a < ∑ i, b i * u a i := by
  by_contra! hsafe
  exact (not_le_of_gt h) (point_bound_of_factors s b m e u hd hm hsafe)

variable [Fintype ρ] [DecidableEq ρ]

/-- Strict row excess for a product forces point excess for a factor.
The row lower bounds need only hold for the sum of the point multiplicities. -/
theorem exists_point_excess_factor_of_rows (s : Finset α)
    (row : ι → ρ) (b : ι → ℕ) (q r : ρ → ℕ) (e : α → ℕ) (u : α → ι → ℕ)
    (hq : ∀ t, q t ≤ ∑ i with row i = t, b i)
    (hd : (∑ a ∈ s, e a) ≤ d) (hr : ∀ i, r (row i) ≤ ∑ a ∈ s, u a i)
    (h : S * d < ∑ t, q t * r t) :
    ∃ a ∈ s, S * e a < ∑ i, b i * u a i := by
  apply exists_point_excess_factor s b (fun i => ∑ a ∈ s, u a i) e u hd (fun _ => le_rfl)
  exact lt_of_not_ge fun hle =>
    (not_le_of_gt h) (row_bound row b _ q r hq hr hle)

/-- Exclude factors already covered by separate estimates, then apply the
degree bound only to the remaining factors. The predicate can encode any
collection of known lines, conics or other exceptional factors. -/
theorem exists_bounded_excess_factor_of_rows (s : Finset α)
    (row : ι → ρ) (b : ι → ℕ) (q r : ρ → ℕ) (e : α → ℕ) (u : α → ι → ℕ)
    (K : ℕ) (E : α → Prop)
    (hq : ∀ t, q t ≤ ∑ i with row i = t, b i)
    (hd : (∑ a ∈ s, e a) ≤ d) (hr : ∀ i, r (row i) ≤ ∑ a ∈ s, u a i)
    (h : S * d < ∑ t, q t * r t)
    (hsafe : ∀ a ∈ s, E a → (∑ i, b i * u a i) ≤ S * e a)
    (hlarge : ∀ a ∈ s, ¬ E a → K < e a → (∑ i, b i * u a i) ≤ S * e a) :
    ∃ a ∈ s, ¬ E a ∧ e a ≤ K ∧ S * e a < ∑ i, b i * u a i := by
  obtain ⟨a, ha, hex⟩ := exists_point_excess_factor_of_rows s row b q r e u hq hd hr h
  have he : ¬ E a := fun hE => (not_le_of_gt hex) (hsafe a ha hE)
  exact ⟨a, ha, he, le_of_not_gt (fun hgt => (not_le_of_gt hex) (hlarge a ha he hgt)), hex⟩

end Erdos699.JetCover
