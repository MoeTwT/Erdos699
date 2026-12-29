module

public import Erdos699.EightContactBox
public import Erdos699.EightContactOrder
public import Erdos699.EightQuintFactor
public import Erdos699.EightQuintRelation
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Local polynomial relations on an arbitrary finite set of monomials

The first block translates the allowed monomials to the point. The
second block consists of local monomial multiples of the translated
polynomial. If their sum has zero jet and the first block is zero, a
low-degree term of the product forces the second block to be zero too.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 900000

private theorem translate_power (P : Biv) (i : Fin 2) {z : ℤ} {c H : ℕ}
    (hz : z.natAbs ≤ c) (hb : ∀ d, (P.coeff d).natAbs ≤ H) (k : ℕ) :
    ∀ d, ((P * (X i + C z)^k).coeff d).natAbs ≤ H * (c+1)^k := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    intro d
    rw [pow_succ, ← mul_assoc, mul_add, mul_comm _ (C z), AddMonoidAlgebra.coeff_add,
      add_apply, coeff_mul_X', coeff_C_mul]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, pow_succ, ← Nat.mul_assoc, Nat.mul_succ, Nat.add_comm,
      Nat.mul_comm _ c]
    refine Nat.add_le_add (Nat.mul_le_mul hz (ih d)) ?_
    split
    · exact ih _
    · exact Nat.zero_le _

/-- Translating a monomial by coordinates of magnitude at most `c`
bounds each coefficient by `(c+1)` to the degree of the monomial. -/
theorem translate_monomial_le {p : Fin 2 → ℤ} {c : ℕ} (hp : ∀ i, (p i).natAbs ≤ c)
    (d e : Exp2) : ((shiftAt p (monomial d 1)).coeff e).natAbs ≤ (c+1)^(d 0 + d 1) := by
  have h1 : ∀ a, ((C 1 : Biv).coeff a).natAbs ≤ 1 := by
    intro a
    rw [coeff_C]
    split <;> simp
  have h := translate_power _ 1 (hp 1) (translate_power _ 0 (hp 0) h1 (d 0)) (d 1) e
  rw [one_mul, ← pow_add] at h
  change ((aeval (fun i => X i + C (p i)) (monomial d 1) : Biv).coeff e).natAbs ≤ _
  rw [monomial_fin_two, map_mul, map_pow, aeval_X, map_mul, map_pow, aeval_X, aeval_C]
  exact h

private def jetColumn (p : Fin 2 → ℤ) (F : Biv) : Exp2 ⊕ Exp2 → Biv
  | .inl d => shiftAt p (monomial d 1)
  | .inr d => monomial d 1 * shiftAt p F

private theorem jet_blocks (p : Fin 2 → ℤ) (F : Biv) (S T : Finset Exp2)
    (a : Exp2 ⊕ Exp2 → ℤ) :
    ∑ i ∈ S.disjSum T, C (a i) * jetColumn p F i =
      shiftAt p (multiplier S (fun d => a (.inl d))) +
        multiplier T (fun d => a (.inr d)) * shiftAt p F := by
  rw [sum_disjSum, multiplier, multiplier, map_sum, sum_mul]
  congr 1
  · apply sum_congr rfl
    intro d _
    have hc (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
    rw [jetColumn, ← hc (a (.inl d)), ← map_mul, C_mul_monomial, mul_one]
  · simp only [jetColumn, ← mul_assoc, C_mul_monomial, mul_one]

/-- On a chosen finite set of exponents `S`, construct a bounded nonzero
polynomial whose translation is a multiple of the translated `F` up to
degree `k`. The multiplier may use all monomials through degree `l`. -/
theorem contact_of_bits {F : Biv} (p : Fin 2 → ℤ) (S : Finset Exp2)
    {μ k l H h b : ℕ} (hμ : ∃ d ∈ (shiftAt p F).support, d 0 + d 1 ≤ μ)
    (hl : l + μ ≤ k)
    (hS : ∀ d ∈ S, ∀ e, ((shiftAt p (monomial d 1)).coeff e).natAbs ≤ 2^H)
    (hF : ∀ e, ((shiftAt p F).coeff e).natAbs ≤ 2^H)
    (hs : S.card + (indices l).card < 2^b)
    (hbits : (h + H + b) * (indices k).card < h * (S.card + (indices l).card)) :
    ∃ G U : Biv, G ≠ 0 ∧ G.support ⊆ S ∧ (∀ d, (G.coeff d).natAbs ≤ 2^h) ∧
      ∀ d : Exp2, d 0 + d 1 ≤ k → (shiftAt p G + U * shiftAt p F).coeff d = 0 := by
  have hcol (i : Exp2 ⊕ Exp2) (hi : i ∈ S.disjSum (indices l)) (d : Exp2) :
      ((jetColumn p F i).coeff d).natAbs ≤ 2^H := by
    cases i with
    | inl i => exact hS i (by simpa using hi) d
    | inr i =>
      rw [jetColumn, coeff_monomial_mul']
      split
      · rw [one_mul]; exact hF _
      · exact Nat.zero_le _
  obtain ⟨a, ha, hb, hz⟩ := bounded_dependence (S.disjSum (indices l)) (indices k)
    (r := h) (H := H) (b := b) (by rwa [card_disjSum]) (by rwa [card_disjSum])
    (fun i d => (jetColumn p F i).coeff d) (fun i hi d _ => hcol i hi d)
  let G := multiplier S (fun d => a (.inl d))
  let U := multiplier (indices l) (fun d => a (.inr d))
  have he (d : Exp2) (hd : d 0 + d 1 ≤ k) :
      (shiftAt p G + U * shiftAt p F).coeff d = 0 := by
    unfold G U
    rw [← jet_blocks, coeff_sum]
    simp only [coeff_C_mul]
    exact hz d (mem_indices.mpr hd)
  refine ⟨G, U, ?_, multiplier_support _ _, ?_, he⟩
  · intro hzero
    obtain ⟨i, hi, hne⟩ := ha
    cases i with
    | inl i =>
      have hi' : i ∈ S := by simpa using hi
      have hgi : G.coeff i = 0 := by rw [hzero]; rfl
      unfold G at hgi
      rw [coeff_multiplier, ite_eq_left hi'] at hgi
      exact hne hgi
    | inr i =>
      have hi' : i ∈ indices l := by simpa using hi
      have hu : i ∈ U.support := by
        apply mem_support_iff.mpr
        unfold U
        rw [coeff_multiplier, ite_eq_left hi']
        exact hne
      obtain ⟨d, hd, hk⟩ := order_mul_le ⟨i, hu, mem_indices.mp hi'⟩ hμ
      have hprod := he d (hk.trans hl)
      rw [hzero, map_zero, zero_add] at hprod
      exact mem_support_iff.mp hd hprod
  · intro d
    unfold G
    rw [coeff_multiplier]
    split
    next hd => exact hb (.inl d) (by simpa using hd)
    exact Nat.zero_le _

end Erdos699.Peaks.Eight.Quint
