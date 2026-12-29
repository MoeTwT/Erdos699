module

public import Erdos699.EightThreeInterp
import all Erdos699.EightThreeInterp
import all Erdos699.EightAbsInterp
import Mathlib.Algebra.BigOperators.Fin

/-! # Redistributing the orders at four primes without changing the dimension -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Finset Polynomial Abs Adaptive

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

private theorem cross_dimension {r p q d : ℕ} (hw : Schedule r p q d)
    (K : ℕ → ℕ) (hK : K 2 + K 3 + K 5 + K 7 = p+p+q+q) :
    Fintype.card ((a : Fin 4) → Fin (K (primeFor a)) → Fin (2^(16016*r))) <
      Fintype.card (Box r d) := by
  rw [Fintype.card_pi, Fin.prod_univ_four]
  simp only [Box, Vec, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_mul,
    ← pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  change 16016*r*K 2 + 16016*r*K 3 + 16016*r*K 5 + 16016*r*K 7 <
    16000*r*(d+r+1) + (16000*r*(d+1) + 16000*r*(d-r-1+1))
  have hc := capacity hw
  rw [← hK] at hc
  convert Nat.mul_lt_mul_of_pos_right hc (by have := hw.bounds; omega : 0 < r)
    using 1 <;> ring

theorem cross_interpolate {r p q d : ℕ} (hw : Schedule r p q d)
    (K : ℕ → ℕ) (hK : K 2 + K 3 + K 5 + K 7 = p+p+q+q) (s t : Fin 4 → ℕ)
    (hs : ∀ a, s a < 8) (ht : ∀ a, t a < 8) :
    ∃ A B D : ℤ[X], A.natDegree ≤ d+r ∧ B.natDegree ≤ d ∧ D.natDegree ≤ d-r-1 ∧
      (∀ i, (A.coeff i).natAbs ≤ 2^(16000*r)) ∧
      (∀ i, (B.coeff i).natAbs ≤ 2^(16000*r)) ∧
      (∀ i, (D.coeff i).natAbs ≤ 2^(16000*r)) ∧
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧ ∀ a, ∀ i < K (primeFor a),
        jet (form A B D (t a)) (s a) i = 0 := by
  obtain ⟨hr,_,_,_,hd⟩ := hw.bounds
  let f : Box r d → (a : Fin 4) → Fin (K (primeFor a)) → Fin (2^(16016*r)) :=
    fun v a i => packValue hr hd v (hs a) (ht a) i.val
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (cross_dimension hw K hK)
  have ha := diff_bound v.1 w.1
  have hb := diff_bound v.2.1 w.2.1
  have hdif := diff_bound v.2.2 w.2.2
  refine ⟨_,_,_,ha.1,hb.1,hdif.1,ha.2,hb.2,hdif.2,?_,?_⟩
  · by_contra! h
    exact hne (Prod.ext (poly_inj h.1) (Prod.ext (poly_inj h.2.1) (poly_inj h.2.2)))
  · intro a i hi
    have h := packValue_eq hr hd (v:=v) (w:=w) (i:=i) (hs a) (ht a)
      (congrFun (congrFun he a) ⟨i,hi⟩)
    simp only [sample, jet_form] at h
    rw [jet_form, jet_sub, jet_sub, jet_sub]
    rw [← sub_eq_zero] at h
    convert h using 1
    ring

end Erdos699.Peaks.Eight.ShortSpan.Three
