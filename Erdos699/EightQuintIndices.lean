module

public import Erdos699.EightQuintBasic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin

/-! # Exponent triangles for polynomials in two variables -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 1000000

abbrev Exp2 := Fin 2 →₀ ℕ

theorem exp_sum (d : Exp2) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

noncomputable def expPair (a b : ℕ) : Exp2 := Finsupp.equivFunOnFinite.symm ![a,b]

@[simp] theorem expPair_zero (a b : ℕ) : expPair a b 0 = a := by simp [expPair]

@[simp] theorem expPair_one (a b : ℕ) : expPair a b 1 = b := by simp [expPair]

def coords (k : ℕ) := (range (k+1)).sigma fun a => range (k+1-a)

noncomputable def indices (k : ℕ) : Finset Exp2 :=
  (coords k).image fun p => expPair p.1 p.2

theorem mem_indices {k : ℕ} {d : Exp2} : d ∈ indices k ↔ d 0 + d 1 ≤ k := by
  constructor
  · intro h
    unfold indices at h
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp h
    simp [coords] at hm
    simp only [expPair_zero,expPair_one]
    omega
  intro h
  unfold indices
  refine mem_image.mpr ⟨⟨d 0,d 1⟩,?_,?_⟩
  · simp [coords]; omega
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact expPair_zero _ _
  have : j = 0 := Fin.eq_zero j
  subst j
  exact expPair_one _ _

theorem support_le {P : Biv} {k : ℕ} (h : P.totalDegree ≤ k) : P.support ⊆ indices k := by
  intro d hd
  rw [mem_indices,← exp_sum]
  exact (le_totalDegree hd).trans h

theorem indices_card (k : ℕ) : (indices k).card = ∑ a ∈ range (k+1), (k+1-a) := by
  rw [indices,card_image_of_injective,coords,card_sigma]
  · simp
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have h0 := congrArg (fun e : Exp2 => e 0) he
  have h1 := congrArg (fun e : Exp2 => e 1) he
  simp at h0 h1
  subst c d
  rfl

theorem indices_five : (indices 5).card = 21 := by rw [indices_card]; decide +kernel

end Erdos699.Peaks.Eight.Quint
