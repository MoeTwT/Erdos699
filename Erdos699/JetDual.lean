module

public import Erdos699.JetGrowth
public import Erdos699.JetStrip

/-!
# A dual bound for weighted line covers

The candidate weights are covered by a constant plus paid incidences `M`.
A dual certificate pays for the row coefficients with point prices and a
second family of incidences `N`. Applying the two covers in succession
gives a bound independent of the cardinalities of the line families.
-/

@[expose] public section
namespace Erdos699.JetCover

variable {ι ρ σ κ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype σ] [Fintype κ]

/-- Weak duality with constant-cover price `B`, point budget `P` per
paid incidence and total test-line price `V`. -/
theorem dual_bound (B P V : ℕ) (row : ι → ρ) (q c : ρ → ℕ) (β w : ι → ℕ)
    (M : σ → ι → ℕ) (N : κ → ι → ℕ) (a : σ → ℕ) (v : κ → ℕ) (k r D : ℕ)
    (hq : ∀ t, q t * k ≤ ∑ i with row i = t, β i)
    (hβ : ∀ i, β i ≤ r + ∑ l, a l * M l i)
    (hbudget : B * r + (∑ l, a l) ≤ D)
    (hN : ∀ j, (∑ i, β i * N j i) ≤ D)
    (hc : ∀ i, c (row i) ≤ w i + ∑ j, v j * N j i)
    (hM : ∀ l, (∑ i, w i * M l i) ≤ P)
    (hw : (∑ i, w i) ≤ B * P) (hv : (∑ j, v j) = V) :
    (∑ t, q t * c t) * k ≤ (P + V) * D := by
  have hpaid : (∑ i, β i * w i) ≤ D * P := by
    refine le_trans ?_ (Nat.mul_le_mul_right P hbudget)
    refine strip_residual _ (B * r) β (fun _ => r) a M rfl hβ P w ?_ ?_
    · rw [← Finset.mul_sum, Nat.mul_comm B r, Nat.mul_assoc]
      exact Nat.mul_le_mul_left r hw
    · intro l
      simpa only [Nat.mul_comm] using hM l
  have hprice : (∑ i, β i * c (row i)) ≤ (P + V) * D := by
    have hpoint : (∑ i, w i * β i) ≤ P * D := by simpa only [Nat.mul_comm] using hpaid
    have htest (j) : (∑ i, N j i * β i) ≤ D := by simpa only [Nat.mul_comm] using hN j
    have h := strip_residual (P + V) P (fun i => c (row i)) w v N
      (by rw [hv]) hc D β hpoint htest
    simpa only [Nat.mul_comm] using h
  calc
    _ = ∑ t, q t * k * c t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Nat.mul_right_comm _ _ _
    _ ≤ _ := row_bound row β (fun i => c (row i)) (fun t => q t * k) c hq
      (fun _ => le_rfl) hprice

/-- Scale used by the 36-point grid certificate. -/
theorem dual_6720 (row : ι → ρ) (q c : ρ → ℕ) (β w : ι → ℕ)
    (M : σ → ι → ℕ) (N : κ → ι → ℕ) (a : σ → ℕ) (v : κ → ℕ) (k r D : ℕ)
    (hq : ∀ t, q t * k ≤ ∑ i with row i = t, β i)
    (hβ : ∀ i, β i ≤ r + ∑ l, a l * M l i)
    (hbudget : 8 * r + (∑ l, a l) ≤ D)
    (hN : ∀ j, (∑ i, β i * N j i) ≤ D)
    (hc : ∀ i, c (row i) ≤ w i + ∑ j, v j * N j i)
    (hM : ∀ l, (∑ i, w i * M l i) ≤ 2806)
    (hw : (∑ i, w i) ≤ 8 * 2806) (hv : (∑ j, v j) = 3914) :
    (∑ t, q t * c t) * k ≤ 6720 * D :=
  dual_bound 8 2806 3914 row q c β w M N a v k r D hq hβ hbudget hN hc hM hw hv

end Erdos699.JetCover
