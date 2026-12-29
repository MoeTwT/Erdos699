module

public import Erdos699.EightWeightedFifteen
public import Erdos699.EightDoubleWeighted
public import Erdos699.EightQuintElim
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # A monic basis for interpolation on the eight by eight grid

The coefficient norm of (X+t)² - 7(X+t) + 3 is at most eleven for
0 ≤ t ≤ 7. Pairing the powers this way reduces the size of the integer
system while preserving all its leading monomials.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Centered
open Finset MvPolynomial MonomialOrder

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 5000

def linear (i : Fin 2) : Biv := X i + C (-3)
def quad (i : Fin 2) : Biv := (X i + C (-7)) * X i + C 3
def term (i : Fin 2) (k : ℕ) : Biv := (quad i)^(k/2) * (linear i)^(k%2)
def basis (d : Exp2) := term 0 (d 0) * term 1 (d 1)

private theorem add_const {P : Biv} (h : degLex.degree P ≠ 0) (z : ℤ) :
    degLex.degree (P + C z) = degLex.degree P := by
  apply degLex.degree_add_of_lt
  rw [degLex.degree_C, map_zero, degLex.toSyn_lt_iff_ne_zero, Ne, degLex.toSyn_eq_zero_iff]
  exact h

private theorem linear_degree (i : Fin 2) (z : ℤ) :
    degLex.degree (X i + C z : Biv) = Finsupp.single i 1 := by
  rw [add_const (by rw [degLex.degree_X];simp),degLex.degree_X]

private theorem quad_degree (i : Fin 2) :
    degLex.degree (quad i) = Finsupp.single i 1 + Finsupp.single i 1 := by
  have hn : (X i + C (-7) : Biv) ≠ 0 :=
    degLex.ne_zero_of_degree_ne_zero (by rw [linear_degree]; simp)
  have h : degLex.degree ((X i + C (-7)) * X i : Biv) =
      Finsupp.single i 1 + Finsupp.single i 1 := by
    rw [degLex.degree_mul hn (X_ne_zero _),linear_degree,degLex.degree_X]
  have h' : degLex.degree ((X i + C (-7)) * X i : Biv) ≠ 0 := by
    rw [h]
    intro hh
    have := congrArg (fun d : Exp2 => d i) hh
    simp at this
  rw [quad,add_const h',h]

private theorem term_ne (i : Fin 2) (k : ℕ) : term i k ≠ 0 := by
  have hq : quad i ≠ 0 := by
    apply degLex.ne_zero_of_degree_ne_zero
    rw [quad_degree]
    intro hh
    have := congrArg (fun d : Exp2 => d i) hh
    simp at this
  have hl : linear i ≠ 0 := degLex.ne_zero_of_degree_ne_zero (by
    rw [linear,linear_degree]; simp)
  exact mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hl)

private theorem term_degree (i : Fin 2) (k : ℕ) :
    degLex.degree (term i k) = Finsupp.single i k := by
  have h := term_ne i k
  unfold term at h ⊢
  rw [degLex.degree_mul' h,degLex.degree_pow,degLex.degree_pow,quad_degree,linear,linear_degree]
  ext j
  by_cases hj : i = j
  · subst j
    simp
    omega
  simp [hj]

theorem basis_degree (d : Exp2) : degLex.degree (basis d) = d := by
  rw [basis,degLex.degree_mul (term_ne _ _) (term_ne _ _),term_degree,term_degree]
  ext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp

def combine (L : Finset Exp2) (a : Exp2 → ℤ) : Biv := ∑ d ∈ L, C (a d) * basis d

theorem combine_ne {L : Finset Exp2} {a : Exp2 → ℤ} (ha : ∃ i ∈ L, a i ≠ 0) :
    combine L a ≠ 0 := by
  obtain ⟨i,hi,hai⟩ := ha
  let S := L.filter fun i => a i ≠ 0
  obtain ⟨d,hd,hm⟩ := exists_max_image S degLex.toSyn ⟨i,mem_filter.mpr ⟨hi,hai⟩⟩
  obtain ⟨hdl,had⟩ := mem_filter.mp hd
  have hcoeff : (combine L a).coeff d = a d * (basis d).coeff d := by
    rw [combine,coeff_sum,sum_eq_single_of_mem d hdl,coeff_C_mul]
    intro e he hne
    rw [coeff_C_mul]
    by_cases hn : a e = 0
    · rw [hn,zero_mul]
    have hl : degLex.toSyn e < degLex.toSyn d :=
      lt_of_le_of_ne (hm e (mem_filter.mpr ⟨he,hn⟩)) (fun h => hne (degLex.toSyn.injective h))
    rw [degLex.coeff_eq_zero_of_lt (by rw [basis_degree];exact hl),mul_zero]
  have hb : (basis d).coeff d ≠ 0 := by
    have hs := degLex.degree_mem_support (show basis d ≠ 0 from mul_ne_zero (term_ne _ _) (term_ne _ _))
    rw [basis_degree] at hs
    exact mem_support_iff.mp hs
  intro h
  rw [h] at hcoeff
  exact mul_ne_zero had hb hcoeff.symm

theorem combine_degree {k : ℕ} (a : Exp2 → ℤ) : (combine (indices k) a).totalDegree ≤ k := by
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add,← lead_sum (basis d),basis_degree]
  exact mem_indices.mp hd

end Erdos699.Peaks.Eight.Quint.Centered
