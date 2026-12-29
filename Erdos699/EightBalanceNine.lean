module

public import Erdos699.EightWeightedCharge
public import Erdos699.EightMorePoints
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Doubling the free rows among twenty-two strong marks

The full strong set has mass greater than 5.086888 in base n.
Doubling all free rows supplies at least another 3.936092. When
these rows carry at most sixteen marks in total the resulting 54
conditions leave a nonzero polynomial through degree nine.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Balance
open Finset MvPolynomial Solo ShortSpan

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

private def order (P : Finset GridPt) (p : GridPt) := if p ∈ P then 2 else 1

private theorem filtered {P S : Finset GridPt} (hp : P ⊆ S) :
    S.filter (fun p => p ∈ P) = P := by
  ext p
  exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hp h, h⟩⟩

private theorem cost {P S : Finset GridPt} (hp : P ⊆ S) :
    (∑ p ∈ S, order P p * (order P p + 1) / 2) = S.card + 2 * P.card := by
  have he (p : GridPt) : order P p * (order P p + 1) / 2 =
      1 + (if p ∈ P then 2 else 0) := by
    unfold order
    split <;> decide
  simp_rw [he]
  rw [sum_add_distrib, ← sum_filter, filtered hp, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, Nat.mul_one, Nat.mul_comm _ 2]

private theorem product {P S : Finset GridPt} (hp : P ⊆ S) (f : GridPt → ℕ) :
    (∏ p ∈ S, f p ^ order P p) = (∏ p ∈ S, f p) * ∏ p ∈ P, f p := by
  have he (p : GridPt) : f p ^ order P p = f p * (if p ∈ P then f p else 1) := by
    unfold order
    split <;> simp [pow_two]
  simp_rw [he]
  rw [prod_mul_distrib, ← prod_filter, filtered hp]

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hcount : strongCount n j = 22)
include hij hj hbad hr hcount

theorem mass22 :
    n^5086888 < (∏ p ∈ points n j, Nat.gcd (n-p.1) (j-p.2))^1000000 := by
  have hw : ∑ t ∈ range 8, (t+1) ≤ (∑ t ∈ range 8, (strongMarks n j t).card) + 14 := by
    rw [← strongCount,hcount]
    decide +kernel
  have hp : 0 < ∏ p ∈ points n j, Nat.gcd (n-p.1) (j-p.2) := by
    refine prod_pos fun p h => Nat.gcd_pos_of_pos_left _ ?_
    have h8 := (mem_points.mp h).1
    omega
  apply strong_rows_weight hij hj hbad hr (Subset.refl _) hw (by decide) hp
  · exact fun _ ht h => (h (mem_range.mpr ht)).elim
  exact fun t ht s hs => dvd_prod_of_mem (fun p => Nat.gcd (n-p.1) (j-p.2))
    (mem_points.mpr ⟨mem_range.mp ht,hs⟩ : (t,s) ∈ points n j)

/-- The second layer may use an arbitrary subset of marks. -/
theorem double_subset {k : ℕ} (hk : k ≤ 10) {P : Finset GridPt} (hp : P ⊆ points n j)
    {T : Finset Exp2} (hc : 22 + 2*P.card + T.card < Multi.triangle k)
    {w : ℕ} (hw : n^w ≤ (∏ p ∈ P, Nat.gcd (n-p.1) (j-p.2))^1000000)
    (hgap : 1000000*k+10 ≤ 5086888+w) :
    ∃ F : Biv, F ≠ 0 ∧ Decic F ∧ (∀ d ∈ T, F.coeff d = 0) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  have ht : (∑ p ∈ points n j, order P p * (order P p + 1) / 2) + T.card < Multi.triangle k := by
    rwa [cost hp, points_card, hcount]
  have hn : 0 < n := by omega
  have hb : n^(1000000*k+10) <
      (∏ p ∈ points n j, Nat.gcd (n-p.1) (j-p.2) ^ order P p)^1000000 := by
    refine (Nat.pow_le_pow_right hn hgap).trans_lt ?_
    rw [product hp, mul_pow, pow_add]
    refine (Nat.mul_lt_mul_of_pos_right (mass22 hij hj hbad hr hcount) (pow_pos hn w)).trans_le ?_
    exact Nat.mul_le_mul_left _ hw
  obtain ⟨F,hf,df,bf,ho,_,hz⟩ := weighted_decic_root_exists
    (PeakBoundary.triple_large hij hj hbad hr) hij.le (by omega) hk
    (point_bounds hij hj hbad) ht hb
  exact ⟨F,hf,⟨df.trans hk,bf⟩,ho,hz⟩

theorem sparse_root (hs : ∀ t ∈ ({3,4,6,7} : Finset ℕ), (rowPoints n j t).card ≤ 4) :
    ∃ F : Biv, F ≠ 0 ∧ Decic F ∧ eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  let U : Finset ℕ := {3,4,6,7}
  let P := U.biUnion (rowPoints n j)
  have hp : P ⊆ points n j := by
    intro p h
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp h
    exact rowPoints_subset (by simp [U] at ht; omega) hm
  have hc : P.card ≤ 16 := by
    apply card_biUnion_le.trans
    exact (sum_le_sum hs).trans (by decide +kernel)
  have hu : (U : Set ℕ).PairwiseDisjoint (rowPoints n j) := by
    intro t _ u _ h
    apply Finset.disjoint_left.mpr
    intro p ht hv
    exact h ((mem_rowPoints.mp ht).1.symm.trans (mem_rowPoints.mp hv).1)
  have hw : n^3936092 ≤ (∏ p ∈ P, Nat.gcd (n-p.1) (j-p.2))^1000000 := by
    rw [show 3936092 = 984023 * U.card by decide +kernel, pow_mul, ← prod_const,
      show P = U.biUnion (rowPoints n j) by rfl, prod_biUnion hu, ← prod_pow]
    apply prod_le_prod
    intro t ht
    exact (Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_add_right _ _)).trans
      (rowPoints_weight hij hj hbad hr ht).le
  have hcost : 22 + 2*P.card + (∅ : Finset Exp2).card < Multi.triangle 9 := by
    rw [card_empty, show Multi.triangle 9 = 55 by decide]
    omega
  obtain ⟨F,hf,sf,_,hz⟩ := double_subset hij hj hbad hr hcount (by decide : 9 ≤ 10) hp
    hcost hw (by decide)
  exact ⟨F,hf,sf,hz⟩

end Erdos699.Peaks.Eight.Quint.Balance
