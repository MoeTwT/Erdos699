module

public import Erdos699.EightQuintBasic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Independence of the two blocks of quintic multiples

The leading monomial of a quintic has total degree five for the graded
lexicographic order. Omitting its multiples from the support of the second
multiplier excludes every nonzero relation between the two blocks.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial

set_option Elab.async false

theorem lead_sum (A : Biv) :
    (MonomialOrder.degLex.degree A) 0 + (MonomialOrder.degLex.degree A) 1 = A.totalDegree := by
  rw [← degree_degLexDegree, Finsupp.degree_eq_sum, Fin.sum_univ_two]

private theorem scalar_multiple {A P : Biv} (hp : P ≠ 0) (sp : Small P)
    (hd : A ∣ P) (he : A.totalDegree = 5) :
    ∃ c : ℤ, c ≠ 0 ∧ P = C c * A := by
  obtain ⟨B, rfl⟩ := hd
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hp
  have hdeg := sp.1
  rw [totalDegree_mul_of_isDomain ha hb, he] at hdeg
  have hconst := totalDegree_eq_zero_iff_eq_C.mp (show B.totalDegree = 0 by omega)
  refine ⟨B.coeff 0, ?_, ?_⟩
  · intro hz
    exact hb (hconst.trans (by rw [hz, map_zero]))
  · rw [mul_comm, ← hconst]

theorem not_dvd_second {F G A : Biv} (hf : F ≠ 0) (hg : G ≠ 0) (sf : Small F) (sg : Small G)
    (hi : ∃ d, F.coeff d ≠ 0 ∧ G.coeff d = 0) (hd : A ∣ F) (he : A.totalDegree = 5) :
    ¬ A ∣ G := by
  intro hg'
  obtain ⟨c, _, hfc⟩ := scalar_multiple hf sf hd he
  obtain ⟨b, hb, hgb⟩ := scalar_multiple hg sg hg' he
  obtain ⟨d, hd₁, hd₂⟩ := hi
  rw [hgb, coeff_C_mul] at hd₂
  exact hd₁ (by rw [hfc, coeff_C_mul, (mul_eq_zero.mp hd₂).resolve_left hb, mul_zero])

theorem no_relation {F G A U V : Biv} (hf : F ≠ 0) (hg : G ≠ 0) (sf : Small F) (sg : Small G)
    (hi : ∃ d, F.coeff d ≠ 0 ∧ G.coeff d = 0) (ha : Prime A) (hd : A ∣ F)
    (he : A.totalDegree = 5) (hv : ∀ d ∈ V.support, ¬(MonomialOrder.degLex.degree A ≤ d))
    (h : U * F + V * G = 0) : U = 0 ∧ V = 0 := by
  have hdvg : A ∣ V * G := by
    rw [eq_neg_of_add_eq_zero_right h]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hd U)
  have hdv := (ha.dvd_or_dvd hdvg).resolve_right (not_dvd_second hf hg sf sg hi hd he)
  have hv₀ : V = 0 := by
    by_contra hne
    apply hv _ (MonomialOrder.degLex.degree_mem_support hne)
    obtain ⟨W, rfl⟩ := hdv
    rw [MonomialOrder.degLex.degree_mul' hne]
    exact le_self_add
  rw [hv₀, zero_mul, add_zero] at h
  exact ⟨(mul_eq_zero.mp h).resolve_right hf, hv₀⟩

end Erdos699.Peaks.Eight.Quint
