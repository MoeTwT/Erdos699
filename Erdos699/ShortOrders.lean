module

public import Erdos699.EightAdaptiveInterp
public import Erdos699.EightShortInterp
import all Erdos699.EightAbsInterp
import all Erdos699.EightShortInterp

/-!
# Unequal interpolation orders for short spans

The short-span degree bounds allow four times r conditions in total.
Indexing the recorded jets by the order assigned to each prime leaves
the coefficient box and the height estimates unchanged.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Abs Adaptive Polynomial

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

/-- Redistribute the Taylor conditions freely among the four residue pairs. -/
theorem interpolate_orders {r : ℕ} (hr : 22 ≤ r) (K : ℕ → ℕ)
    (hk : K 2 + K 3 + K 5 + K 7 ≤ 4*r) (s t : Fin 4 → ℕ)
    (hs : ∀ a, s a < 8) (ht : ∀ a, t a < 8) :
    ∃ A B D : ℤ[X], A.natDegree ≤ (2*r+28*r/83-1) ∧ B.natDegree ≤ (r+28*r/83) ∧
      D.natDegree ≤ (28*r/83+1) ∧
      (∀ i, (A.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (∀ i, (B.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (∀ i, (D.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      ∀ a, ∀ i < K (primeFor a), jet (form A B D (t a)) (s a) i = 0 := by
  let f : ShortValues r → (a : Fin 4) → Fin (K (primeFor a)) → Fin (2^(4012*r)) :=
    fun v a i => packValue hr v (hs a) (ht a) i.val
  have hc : Fintype.card ((a : Fin 4) → Fin (K (primeFor a)) → Fin (2^(4012*r))) <
      Fintype.card (ShortValues r) := by
    apply lt_of_le_of_lt _ (dimension hr)
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_fin, Fin.prod_univ_succ]
    change (2^(4012*r))^(K 2) * ((2^(4012*r))^(K 3) * ((2^(4012*r))^(K 5) *
      ((2^(4012*r))^(K 7) * 1))) ≤ ((2^(4012*r))^r)^4
    rw [mul_one, ← pow_add, ← pow_add, ← pow_add, ← pow_mul (2^(4012*r)) r 4]
    exact Nat.pow_le_pow_right (n := 2^(4012*r)) (by positivity) (by omega)
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have ha := diff_bound v.1 w.1
  have hb := diff_bound v.2.1 w.2.1
  have hd := diff_bound v.2.2 w.2.2
  refine ⟨_,_,_,ha.1,hb.1,hd.1,ha.2,hb.2,hd.2,?_,?_⟩
  · by_contra! h
    exact hne (Prod.ext (poly_inj h.1) (Prod.ext (poly_inj h.2.1) (poly_inj h.2.2)))
  · intro a i hi
    have h := packValue_eq hr (v:=v) (w:=w) (i:=i) (hs a) (ht a)
      (congrFun (congrFun he a) ⟨i,hi⟩)
    simp only [sample, jet_form] at h
    rw [jet_form, jet_sub, jet_sub, jet_sub]
    rw [← sub_eq_zero] at h
    convert h using 1
    ring

end Erdos699.Peaks.Eight.ShortSpan
