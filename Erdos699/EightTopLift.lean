module

public import Erdos699.EightTopPair
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-! # The integer matrix of shifted top coefficients has trivial kernel -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.TopPair
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1000000

variable {p k : ℕ}

private theorem descend [Fact p.Prime] {ι : Type} [Fintype ι] (r : ℕ)
    (M : ι → ℕ → ℤ)
    (hm : ∀ x : ι → ZMod p, (∀ j < r, (∑ i, x i * (M i j : ZMod p)) = 0) → ∀ i, x i = 0)
    (a : ι → ℤ) (ha : ∀ j < r, (∑ i, a i * M i j) = 0) (i : ι) : a i = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  generalize he : (a i).natAbs = m
  induction m using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    have hz : ∀ i, (a i : ZMod p) = 0 := by
      apply hm
      intro j hj
      simpa only [map_sum, map_mul, map_zero, Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod p)) (ha j hj)
    have hd : ∀ i, (p:ℤ) ∣ a i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz i)
    choose b hb using hd
    have hq : ∀ j < r, (∑ i, b i * M i j) = 0 := by
      intro j hj
      apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
      rw [mul_zero, mul_sum]
      simpa only [hb, mul_assoc] using ha j hj
    by_cases hbi : b i = 0
    · rw [hb, hbi, mul_zero]
    have hl : (b i).natAbs < m := by
      rw [← he, hb i, Int.natAbs_mul, Int.natAbs_natCast]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp (Int.natAbs_pos.mpr hbi)
    exact (hbi (ih _ hl b hq rfl)).elim

abbrev Side (k : ℕ) := Fin k ⊕ Fin k

def shift (F : Biv) (i : Fin k) : Biv :=
  monomial (expPair (k-1-i.val) i.val) 1 * F

def column (F G : Biv) : Side k → Biv := Sum.elim (shift F) (shift G)

def top (D j : ℕ) : Exp2 := expPair (D-j) j

private theorem shift_entry {F : Biv} {f : Fin (k+1) → ZMod p}
    (hf : ∀ i : Fin (k+1), (F.coeff (expPair (k-i.val) i.val) : ZMod p) = f i)
    (i : Fin k) {j : ℕ} (hj : j < 2*k) :
    ((shift F i).coeff (top (2*k-1) j) : ZMod p) = term f i j := by
  rw [shift, coeff_monomial_mul', top, term]
  split
  next h =>
    have h₀ := h 0
    have h₁ := h 1
    simp only [expPair_zero, expPair_one] at h₀ h₁
    have hh : i.val ≤ j ∧ j - i.val ≤ k := by omega
    rw [dite_eq_left hh, one_mul, ← hf]
    congr 2
    ext z
    fin_cases z <;> simp [Finsupp.tsub_apply]
    omega
  next h =>
    rw [dite_eq_right, Int.cast_zero]
    intro h'
    apply h
    intro z
    fin_cases z <;> simp <;> omega

theorem column_independent [Fact p.Prime] {F G : Biv} {f g : Fin (k+1) → ZMod p}
    (hk : 0 < k)
    (hf : ∀ i : Fin (k+1), (F.coeff (expPair (k-i.val) i.val) : ZMod p) = f i)
    (hg : ∀ i : Fin (k+1), (G.coeff (expPair (k-i.val) i.val) : ZMod p) = g i)
    (hp : PrimePair f g) (a : Side k → ℤ)
    (ha : ∀ j < 2*k, (∑ i, a i * (column F G i).coeff (top (2*k-1) j)) = 0) :
    ∀ i, a i = 0 := by
  refine descend (p:=p) (2*k) (fun i : Side k => fun j => (column F G i).coeff (top (2*k-1) j))
    ?_ a ha
  intro x hx
  have h : ∀ j < 2*k, (∑ i : Fin k, (x (.inl i) * term f i j + x (.inr i) * term g i j)) = 0 := by
    intro j hj
    have h' := hx j hj
    rw [Fintype.sum_sum_type] at h'
    simpa only [column, Sum.elim_inl, Sum.elim_inr, shift_entry hf _ hj, shift_entry hg _ hj,
      sum_add_distrib] using h'
  obtain ⟨hl,hr⟩ := independent hk hp (c:=fun i => x (.inl i)) (d:=fun i => x (.inr i)) h
  rintro (i|i)
  · exact hl i
  exact hr i

end Erdos699.Peaks.Eight.Quint.TopPair
