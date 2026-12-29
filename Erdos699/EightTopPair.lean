module

public import Erdos699.EightQuintIndices
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring

/-! # A short certificate for the top homogeneous parts of a pair of curves

Dehomogenize at the first variable. A single Bézout identity over the finite
field and a nonzero leading coefficient suffice to prove independence of all
the shifted top rows. -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.TopPair
open Finset Polynomial

set_option Elab.async false
set_option maxHeartbeats 1000000

variable {k p : ℕ}

def term (f : Fin (k+1) → ZMod p) (i : Fin k) (j : ℕ) : ZMod p :=
  if h : i.val ≤ j ∧ j - i.val ≤ k then f ⟨j-i.val, by omega⟩ else 0

def PrimePair (f g : Fin (k+1) → ZMod p) : Prop :=
  f ⟨k, by omega⟩ ≠ 0 ∧ ∃ a b : Fin k → ZMod p, ∀ j < 2*k,
    (∑ i : Fin k, (a i * term f i j + b i * term g i j)) = if j = 0 then 1 else 0

private def poly {m : ℕ} (u : Fin m → ZMod p) : Polynomial (ZMod p) :=
  ∑ i : Fin m, monomial i.val (u i)

private theorem coeff_poly {m : ℕ} (u : Fin m → ZMod p) (j : ℕ) :
    (poly u).coeff j = if hj : j < m then u ⟨j,hj⟩ else 0 := by
  rw [poly, finsetSum_coeff]
  by_cases hj : j < m
  · rw [dite_eq_left hj, sum_eq_single (⟨j,hj⟩ : Fin m)]
    · simp
    · intro i _ hi
      rw [coeff_monomial_apply, ite_eq_right (show j ≠ i.val from fun e => hi (Fin.ext e.symm))]
    · simp
  rw [dite_eq_right hj]
  apply sum_eq_zero
  intro i _
  rw [coeff_monomial_apply, ite_eq_right (by omega)]

private theorem coeff_product (a : Fin k → ZMod p) (f : Fin (k+1) → ZMod p) (j : ℕ) :
    (poly a * poly f).coeff j = ∑ i : Fin k, a i * term f i j := by
  rw [poly, sum_mul, finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_poly]
  unfold term
  split_ifs <;> first | rfl | omega

private theorem coeff_pair (a b : Fin k → ZMod p) (f g : Fin (k+1) → ZMod p) (j : ℕ) :
    (poly a * poly f + poly b * poly g).coeff j =
      ∑ i : Fin k, (a i * term f i j + b i * term g i j) := by
  rw [coeff_add, coeff_product, coeff_product, sum_add_distrib]

private theorem coeff_after (a b : Fin k → ZMod p) (f g : Fin (k+1) → ZMod p)
    {j : ℕ} (hj : 2*k ≤ j) :
    (poly a * poly f + poly b * poly g).coeff j = 0 := by
  rw [coeff_pair]
  apply sum_eq_zero
  intro i _
  simp only [term, mul_zero, add_zero, dite_eq_right (show ¬(i.val ≤ j ∧ j - i.val ≤ k) by omega)]

theorem independent [Fact p.Prime] {f g : Fin (k+1) → ZMod p} (hk : 0 < k)
    (hp : PrimePair f g) {c d : Fin k → ZMod p}
    (hh : ∀ j < 2*k, (∑ i : Fin k, (c i * term f i j + d i * term g i j)) = 0) :
    (∀ i, c i = 0) ∧ (∀ i, d i = 0) := by
  obtain ⟨hf, a, b, h⟩ := hp
  have hone : poly a * poly f + poly b * poly g = 1 := by
    ext j
    rw [coeff_one]
    by_cases hj : j < 2*k
    · rw [coeff_pair, h j hj]
    rw [coeff_after _ _ _ _ (by omega), ite_eq_right (by omega)]
  have hzero : poly c * poly f + poly d * poly g = 0 := by
    ext j
    rw [coeff_zero]
    by_cases hj : j < 2*k
    · rw [coeff_pair, hh j hj]
    exact coeff_after _ _ _ _ (by omega)
  have hf' : (poly f).coeff k ≠ 0 := by
    rw [coeff_poly, dite_eq_left (by omega)]
    exact hf
  have hd : poly d = 0 := by
    have he : poly d = poly f * (poly a * poly d - poly b * poly c) := by
      calc
        _ = (poly a * poly f + poly b * poly g) * poly d -
            (poly c * poly f + poly d * poly g) * poly b := by rw [hone, hzero, one_mul, zero_mul, sub_zero]
        _ = _ := by ring
    by_contra hn
    have hdn : (poly d).natDegree ≤ k - 1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [coeff_poly, dite_eq_right (by omega)]
    have hfn := le_natDegree_of_ne_zero hf'
    rw [he] at hn hdn
    rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hdn
    omega
  have hc : poly c = 0 := by
    rw [hd, zero_mul, add_zero] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right fun e => hf' (by rw [e, coeff_zero])
  constructor
  · intro i
    simpa only [coeff_poly, dite_eq_left i.isLt, coeff_zero] using congrArg (fun P : Polynomial (ZMod p) => P.coeff i.val) hc
  · intro i
    simpa only [coeff_poly, dite_eq_left i.isLt, coeff_zero] using congrArg (fun P : Polynomial (ZMod p) => P.coeff i.val) hd

end Erdos699.Peaks.Eight.Quint.TopPair
