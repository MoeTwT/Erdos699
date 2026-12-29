module

public import Erdos699.EightQuintIndices
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# One integral equation on twenty grid points and two on nineteen

After reserving one exponent, the remaining twenty coefficients carry 8400
bits. The values on the grid use at most 8360 bits. Subtracting a collision
gives a relation. Reserving a nonzero coefficient of the first relation on
the second pass separates the two polynomials. With all twenty-one
coefficients the input has 8820 bits, enough for twenty points at 8800 bits.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 900000

private def weight (p : ℕ × ℕ) (d : Exp2) : ℕ := p.1 ^ d 0 * p.2 ^ d 1

private theorem packed_lt {T : Finset Exp2} (hd : T ⊆ indices 5)
    (x : T → Fin (2^420)) {p : ℕ × ℕ} (hp : p.1 < 8 ∧ p.2 < 8) :
    (∑ d : T, (x d).val * weight p d.val) < 2^440 := by
  have bound (d : T) : (x d).val * weight p d.val ≤ 2^420 * 7^5 := by
    apply Nat.mul_le_mul (x d).isLt.le
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left (show p.1 ≤ 7 by omega) _)
      (Nat.pow_le_pow_left (show p.2 ≤ 7 by omega) _)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (mem_indices.mp (hd d.property))
  refine lt_of_le_of_lt (sum_le_sum fun d _ => bound d) ?_
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ((card_le_card hd).trans_eq indices_five)) ?_
  decide +kernel

private theorem relation {S : Finset (ℕ × ℕ)} {T : Finset Exp2}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) (hd : T ⊆ indices 5)
    (hbits : 440 * S.card < 420 * T.card) :
    ∃ c : T → ℤ, (∃ d, c d ≠ 0) ∧ (∀ d, (c d).natAbs ≤ 2^420) ∧
      ∀ p ∈ S, ∑ d : T, c d * (weight p d.val : ℤ) = 0 := by
  let f : (T → Fin (2^420)) → S → Fin (2^440) := fun x p =>
    ⟨∑ d : T, (x d).val * weight p.val d.val, packed_lt hd x (hg p.val p.property)⟩
  have hcard : Fintype.card (S → Fin (2^440)) < Fintype.card (T → Fin (2^420)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hbits
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨fun d => ((x d).val : ℤ) - (y d).val, ?_, ?_, ?_⟩
  · by_contra! h
    apply hne
    funext d
    apply Fin.ext
    have := h d
    omega
  · intro d
    change (((x d).val : ℤ) - (y d).val).natAbs ≤ 2^420
    have hx := (x d).isLt
    have hy := (y d).isLt
    omega
  · intro p hp
    have hz := congrArg Fin.val (congrFun heq (⟨p, hp⟩ : S))
    change (∑ d : T, (x d).val * weight p d.val) = ∑ d : T, (y d).val * weight p d.val at hz
    simp_rw [sub_mul, sum_sub_distrib, ← Nat.cast_mul, ← Nat.cast_sum, hz, sub_self]

private def assemble {T : Finset Exp2} (c : T → ℤ) : Biv :=
  ∑ d : T, monomial d.val (c d)

private theorem coeff_assemble {T : Finset Exp2} (c : T → ℤ) (d : T) :
    (assemble c).coeff d.val = c d := by
  rw [assemble, coeff_sum, sum_eq_single_of_mem d (mem_univ _), coeff_monomial, ite_eq_left rfl]
  intro e _ hne
  rw [coeff_monomial, ite_eq_right (fun h : d.val = e.val => hne (Subtype.ext h.symm))]

private theorem coeff_outside {T : Finset Exp2} (c : T → ℤ) {d : Exp2} (hd : d ∉ T) :
    (assemble c).coeff d = 0 := by
  rw [assemble, coeff_sum]
  apply sum_eq_zero
  intro e _
  rw [coeff_monomial, ite_eq_right (fun h : d = e.val => hd (h.symm ▸ e.property))]

private theorem on_exponents {S : Finset (ℕ × ℕ)} {T : Finset Exp2}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) (hd : T ⊆ indices 5)
    (hbits : 440 * S.card < 420 * T.card) :
    ∃ P : Biv, Small P ∧ (∀ a ∉ T, P.coeff a = 0) ∧ (∃ d ∈ indices 5, P.coeff d ≠ 0) ∧
      ∀ p ∈ S, eval ![(p.1 : ℤ), (p.2 : ℤ)] P = 0 := by
  obtain ⟨c, ⟨d, hne⟩, hb, hz⟩ := relation hg hd hbits
  refine ⟨assemble c, ⟨?_, ?_⟩, fun _ ha => coeff_outside c ha,
    ⟨d.val, hd d.property, (coeff_assemble c d).trans_ne hne⟩, ?_⟩
  · apply totalDegree_finsetSum_le
    intro e _
    refine (totalDegree_monomial_le ..).trans ?_
    change e.val.sum (fun _ k => k) ≤ 5
    rw [exp_sum]
    exact mem_indices.mp (hd e.property)
  · intro e
    by_cases he : e ∈ T
    · rw [coeff_assemble c (⟨e, he⟩ : T)]
      exact hb _
    · rw [coeff_outside c he]
      exact Nat.zero_le _
  · intro p hp
    simpa only [assemble, map_sum, eval_monomial, Finsupp.prod_pow, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, weight, Nat.cast_mul, Nat.cast_pow] using hz p hp

/-- On at most nineteen points one may prescribe any single coefficient to be zero. -/
theorem one_quintic {S : Finset (ℕ × ℕ)} (hs : S.card ≤ 19)
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) {a : Exp2} (ha : a ∈ indices 5) :
    ∃ P : Biv, Small P ∧ P.coeff a = 0 ∧ (∃ d ∈ indices 5, P.coeff d ≠ 0) ∧
      ∀ p ∈ S, eval ![(p.1 : ℤ), (p.2 : ℤ)] P = 0 := by
  have ht : ((indices 5).erase a).card = 20 := by rw [card_erase_of_mem ha, indices_five]
  obtain ⟨P, hp, hz, hn, he⟩ := on_exponents hg (erase_subset a (indices 5)) (by omega)
  exact ⟨P, hp, hz a (notMem_erase _ _), hn, he⟩

/-- Using all twenty-one coefficients allows one further point. -/
theorem one_more (S : Finset (ℕ × ℕ)) (hs : S.card ≤ 20)
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) :
    ∃ F : Biv, F ≠ 0 ∧ Small F ∧ ∀ p ∈ S, eval ![(p.1 : ℤ), (p.2 : ℤ)] F = 0 := by
  obtain ⟨F, hf, _, ⟨d, _, hfd⟩, hfs⟩ := on_exponents hg (T := indices 5) (Subset.rfl)
    (by rw [indices_five]; omega)
  exact ⟨F, support_nonempty.mp ⟨d, mem_support_iff.mpr hfd⟩, hf, hfs⟩

/-- Two small quintics vanishing on the same grid set. The separating
coefficient certifies that they cannot be nonzero scalar multiples. -/
theorem two_quintics (S : Finset (ℕ × ℕ)) (hs : S.card ≤ 19)
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) :
    ∃ F G : Biv, F ≠ 0 ∧ G ≠ 0 ∧ Small F ∧ Small G ∧
      (∃ d, F.coeff d ≠ 0 ∧ G.coeff d = 0) ∧
      (∀ p ∈ S, eval ![(p.1 : ℤ), (p.2 : ℤ)] F = 0) ∧
      (∀ p ∈ S, eval ![(p.1 : ℤ), (p.2 : ℤ)] G = 0) := by
  obtain ⟨F, hf, _, ⟨d, hd, hfd⟩, hfs⟩ := one_quintic hs hg (a := 0) (by simp [mem_indices])
  obtain ⟨G, hg', hgd, ⟨e, _, hge⟩, hgs⟩ := one_quintic hs hg hd
  exact ⟨F, G, support_nonempty.mp ⟨d, mem_support_iff.mpr hfd⟩,
    support_nonempty.mp ⟨e, mem_support_iff.mpr hge⟩, hf, hg', ⟨d, hfd, hgd⟩, hfs, hgs⟩

end Erdos699.Peaks.Eight.Quint
