module

public import Erdos699.EightTopPair
public import Erdos699.JetPlane
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.List.GetD

/-! # Bivariate coefficient tables over a residue field -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.TopPair
open MvPolynomial Finset JetCover
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev Table := List (List ℕ)

def polyTable (p : ℕ) (m : Table) : MvPolynomial (Fin 2) (ZMod p) :=
  ∑ i ∈ range m.length, ∑ j ∈ range (m.getD i []).length,
    C (((m.getD i []).getD j 0 : ℕ) : ZMod p) * X 0 ^ i * X 1 ^ j

def topRow (k p : ℕ) (m : Table) (i : Fin (k+1)) : ZMod p :=
  (polyTable p m).coeff (expPair (k-i.val) i.val)

private theorem single_coeff (p i j a b : ℕ) (c : ZMod p) :
    (C c * X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) (ZMod p)).coeff (expPair a b) =
      if a = i then if b = j then c else 0 else 0 := by
  rw [show (C c * X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) (ZMod p)) =
        monomial (expPair i j) c by rw [monomial_fin_two, expPair_zero, expPair_one],
      coeff_monomial]
  have he : expPair a b = expPair i j ↔ a = i ∧ b = j := by
    constructor
    · intro h
      have hu := congrArg (fun e : Exp2 => e 0) h
      have hv := congrArg (fun e : Exp2 => e 1) h
      simp only [expPair_zero, expPair_one] at hu hv
      exact ⟨hu, hv⟩
    rintro ⟨rfl,rfl⟩
    rfl
  simp only [he]
  split_ifs <;> first | rfl | tauto

theorem coeff_polyTable (p : ℕ) (m : Table) (a b : ℕ) :
    (polyTable p m).coeff (expPair a b) = ((m.getD a []).getD b 0 : ZMod p) := by
  rw [polyTable, coeff_sum, sum_eq_single a]
  · rw [coeff_sum, sum_eq_single b]
    · simp only [single_coeff, ↓reduceIte]
    · intro j _ h
      rw [single_coeff, ite_eq_left rfl, ite_eq_right (Ne.symm h)]
    intro h
    rw [List.getD_eq_default _ _ (Nat.le_of_not_gt (mt mem_range.mpr h)), Nat.cast_zero, map_zero, zero_mul, zero_mul]
    rfl
  · intro i _ h
    rw [coeff_sum]
    apply sum_eq_zero
    intro j _
    rw [single_coeff, ite_eq_right (Ne.symm h)]
  intro h
  rw [List.getD_eq_default _ _ (Nat.le_of_not_gt (mt mem_range.mpr h))]
  simp

end Erdos699.Peaks.Eight.Quint.TopPair
