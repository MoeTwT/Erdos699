module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

/-!
# Lifting a trivial kernel from one field to characteristic zero

Use a pivot that is nonzero in the first field, hence also nonzero in
characteristic zero. The reduced matrix has integer entries throughout.
The row index type need not be finite, and no choice of a maximal minor
or of a coefficient field for the original curve is required.
-/

@[expose] public section
namespace Erdos699.JetCover.Forced
open Finset

set_option Elab.async false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} {L K : Type} [Field L] [Field K] [CharZero K]

def Trivial (K : Type) [Field K] (s : Finset ι) (A : ρ → ι → ℤ) : Prop :=
  ∀ f : ι → K, (∀ t, (∑ j ∈ s, (A t j : K) * f j) = 0) → ∀ j ∈ s, f j = 0

private theorem cross_sum (s : Finset ι) (A : ρ → ι → ℤ) (r t : ρ) (i : ι) (f : ι → L) :
    (∑ j ∈ s, ((A r i * A t j - A t i * A r j : ℤ) : L) * f j) =
      (A r i : L)*(∑ j ∈ s, (A t j : L)*f j) - (A t i : L)*(∑ j ∈ s, (A r j : L)*f j) := by
  simp only [Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

theorem lift_trivial (s : Finset ι) (A : ρ → ι → ℤ) (h : Trivial L s A) : Trivial K s A := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simp [Trivial]
  | @insert i s hi ih =>
    obtain ⟨r,hr⟩ : ∃ r, (A r i : L) ≠ 0 := by
      by_contra! h0
      have he := h (fun j => if j = i then 1 else 0) (by intro t; simp [h0])
        i (mem_insert_self ..)
      simp at he
    let B (t : ρ) (j : ι) := A r i * A t j - A t i * A r j
    have hb : Trivial L s B := by
      intro f hf
      let g (j : ι) := if j = i then -(∑ k ∈ s, (A r k : L)*f k) else (A r i : L)*f j
      have hg (t : ρ) : (∑ j ∈ insert i s, (A t j : L)*g j) = 0 := by
        have eq : (∑ j ∈ s, (A t j : L)*g j) = (A r i : L)*(∑ j ∈ s, (A t j : L)*f j) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          have hn : j ≠ i := fun he => hi (he ▸ hj)
          rw [show g j = (A r i : L)*f j from ite_eq_right hn, mul_left_comm]
        rw [sum_insert hi,eq,show g i = _ from ite_eq_left rfl,mul_neg,neg_add_eq_sub]
        exact (cross_sum s A r t i f).symm.trans (hf t)
      intro j hj
      have hn : j ≠ i := fun he => hi (he ▸ hj)
      have he := h g hg j (mem_insert_of_mem hj)
      rw [show g j = (A r i : L)*f j from ite_eq_right hn] at he
      exact (mul_eq_zero.mp he).resolve_left hr
    intro f hf
    have hf' (t) : (∑ j ∈ s, (A t j : K)*f j) = -(A t i : K)*f i := by
      have ht := hf t
      rw [sum_insert hi] at ht
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans ht)
    have hz := ih B hb f (by
      intro t
      unfold B
      rw [cross_sum,hf',hf']
      ring)
    intro j hj
    rcases mem_insert.mp hj with rfl|hjs
    · have he := hf r
      rw [sum_insert hi,sum_eq_zero (fun k hk => by rw [hz k hk,mul_zero]),add_zero] at he
      apply (mul_eq_zero.mp he).resolve_left
      intro he'
      have hi' : A r j = 0 := Int.cast_injective (α:=K) (he'.trans (Int.cast_zero).symm)
      exact hr (by rw [hi',Int.cast_zero])
    · exact hz j hjs

end Erdos699.JetCover.Forced
