module

public import Erdos699.EightMultiSize
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Bounded grid equations with arbitrary orders

Each point p contributes m(p)(m(p)+1)/2 equations on the coefficients.
A zero order imposes no conditions. The integer box may omit any chosen
set of monomials. Its required width depends on the actual surplus.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option exponentiation.threshold 4000
set_option maxHeartbeats 900000

private def jetIndices : ℕ → Finset Exp2
  | 0 => ∅
  | k+1 => indices k

private theorem jetIndices_card (m : ℕ) : (jetIndices m).card = m * (m+1) / 2 := by
  cases m with
  | zero => rfl
  | succ k => rw [jetIndices, Multi.size]; rfl

private theorem mem_jetIndices {d : Exp2} {m : ℕ} (h : d 0 + d 1 < m) : d ∈ jetIndices m := by
  cases m with
  | zero => omega
  | succ k => exact mem_indices.mpr (Nat.le_of_lt_succ h)

/-- A nonuniform jet system on a subset of the eight by eight grid.
The bound on the box is expressed in bits for use with arbitrary degrees. -/
theorem weighted_exists_of_bits {S : Finset GridPt} {m : GridPt → ℕ} {k b r : ℕ}
    (hk : Multi.triangle k < 2^b) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    {T : Finset Exp2}
    (ht : (r + 3*k + b) * (∑ p ∈ S, m p * (m p + 1) / 2) <
      r * (Multi.triangle k - T.card)) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^r) ∧
      (∀ d ∈ T, F.coeff d = 0) ∧ ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p →
        (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0 := by
  let L := indices k \ T
  let J := S.sigma fun p => jetIndices (m p)
  have hl : L.card < 2^b := (card_le_card (sdiff_subset : L ⊆ indices k)).trans_lt
    ((Multi.size k).trans_lt hk)
  have hbits : (r + 3*k + b) * J.card < r * L.card := by
    have hh : (indices k).card ≤ L.card + T.card := card_le_card_sdiff_add_card
    rw [Multi.size] at hh
    simp only [J, card_sigma, jetIndices_card]
    exact ht.trans_le (Nat.mul_le_mul_left _ (by omega))
  let M (d : Exp2) (x : Σ _p : GridPt, Exp2) :=
    (shiftAt (center x.1) (monomial d 1)).coeff x.2
  have hM (d : Exp2) (hd : d ∈ L) (x) (hx : x ∈ J) : (M d x).natAbs ≤ 2^(3*k) := by
    obtain ⟨hx, hy⟩ := hg x.1 (mem_sigma.mp hx).1
    have hp (i : Fin 2) : (center x.1 i).natAbs ≤ 7 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [center] <;> omega
    refine (translate_monomial_le hp d x.2).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_right (by decide) (mem_indices.mp (mem_sdiff.mp hd).1)
  obtain ⟨a, ⟨i, hi, hne⟩, hb, hz⟩ := bounded_dependence L J
    (r := r) (H := 3*k) (b := b) hl hbits M hM
  refine ⟨multiplier L a, ?_, ?_, ?_, ?_, ?_⟩
  · apply support_nonempty.mp
    refine ⟨i, mem_support_iff.mpr ?_⟩
    rwa [coeff_multiplier, ite_eq_left hi]
  · unfold totalDegree
    apply Finset.sup_le
    intro d hd
    rw [exp_sum]
    exact mem_indices.mp (mem_sdiff.mp (multiplier_support L a hd)).1
  · intro d
    rw [coeff_multiplier]
    split
    next hd => exact hb d hd
    exact Nat.zero_le _
  · intro d hd
    rw [coeff_multiplier, ite_eq_right (fun h => (mem_sdiff.mp h).2 hd)]
  · intro p hp e he
    change (shiftAt (center p) (multiplier L a)).coeff e = 0
    rw [multiplier, map_sum, coeff_sum]
    refine Eq.trans (sum_congr rfl ?_) (hz ⟨p,e⟩ (mem_sigma.mpr ⟨hp, mem_jetIndices he⟩))
    intro d _
    have hC (z : ℤ) : shiftAt (center p) (C z) = C z := aeval_C _ _
    change _ = a d * (shiftAt (center p) (monomial d 1)).coeff e
    rw [← coeff_C_mul, ← hC (a d), ← map_mul, C_mul_monomial, mul_one]

private theorem triangle_mono {k l : ℕ} (h : k ≤ l) : Multi.triangle k ≤ Multi.triangle l :=
  Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.add_le_add_right h 2))

/-- All orders are allowed. At most 90 equations cost 43 bits each and
one free coefficient suffices to pay for the entire box. -/
theorem weighted_exists {S : Finset GridPt} {m : GridPt → ℕ} {k : ℕ}
    (hk : k ≤ 12) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) {T : Finset Exp2}
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) + T.card < Multi.triangle k) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3900) ∧
      (∀ d ∈ T, F.coeff d = 0) ∧ ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p →
        (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0 := by
  have hc : Multi.triangle k ≤ 91 := triangle_mono hk
  apply weighted_exists_of_bits (b := 7) (by omega) hg
  refine (Nat.mul_le_mul_right _ (show 3900 + 3*k + 7 ≤ 3943 by omega)).trans_lt ?_
  omega

/-- The degree-ten specialization meets the existing factor-height bound. -/
theorem weighted_decic_exists {S : Finset GridPt} {m : GridPt → ℕ} {k : ℕ}
    (hk : k ≤ 10) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) {T : Finset Exp2}
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) + T.card < Multi.triangle k) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3000) ∧
      (∀ d ∈ T, F.coeff d = 0) ∧ ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p →
        (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0 := by
  have hc : Multi.triangle k ≤ 66 := triangle_mono hk
  apply weighted_exists_of_bits (b := 7) (by omega) hg
  refine (Nat.mul_le_mul_right _ (show 3000 + 3*k + 7 ≤ 3037 by omega)).trans_lt ?_
  omega

end Erdos699.Peaks.Eight.Quint
