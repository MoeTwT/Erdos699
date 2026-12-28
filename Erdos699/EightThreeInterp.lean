module

public import Erdos699.EightAbsInterp
import all Erdos699.EightAbsInterp

public import Erdos699.EightThreeBudget
public import Erdos699.EightAdaptiveInterp
import Mathlib.Algebra.BigOperators.Fin

/-!
# Interpolation with variable orders and a middle degree

The same box estimate applies to all h ≥ 10. The extra floor(h/200)
in each degree absorbs the cost of the sample values for large h.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Finset Polynomial Abs Adaptive

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

private theorem jet_small {r d s : ℕ} (hr : 10 ≤ r) (hs : s < 8) (hd : d ≤ 3*r)
    (v : Vec d (16000*r)) (i : ℕ) :
    (jet (poly v) s i).natAbs ≤ 2^((16016*r-9)) := by
  have h (j : ℕ) : ((poly v).coeff j).natAbs ≤ 2^(16000*r) := by
    have := poly_coeff v j
    omega
  refine (jet_bound i (poly_degree v) h (le_of_lt hs) (by decide)).trans ?_
  rw [show 8 = 2^3 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private abbrev Box (r d : ℕ) :=
  Vec (d+r) (16000*r) × Vec d (16000*r) × Vec (d-r-1) (16000*r)

private def sample {r d : ℕ} (v : Box r d) (s t i : ℕ) : ℤ :=
  jet (form (poly v.1) (poly v.2.1) (poly v.2.2) t) s i

private theorem sample_bound {r d s t : ℕ} (hr : 10 ≤ r) (hd : d ≤ 2*r) (v : Box r d) (hs : s < 8) (ht : t < 8)
    (i : ℕ) : (sample v s t i).natAbs ≤ 2^((16016*r-2)) := by
  rw [sample, jet_form]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.add_le_add (jet_small hr hs (by omega) v.1 i)
    (Nat.mul_le_mul ht.le (jet_small hr hs (by omega) v.2.1 i)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left ht.le 2) (jet_small hr hs (by omega) v.2.2 i))).trans ?_
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 7+(16016*r-9) ≤ (16016*r-2)))
  rw [pow_add]
  omega

private def packValue {r d : ℕ} (hr : 10 ≤ r) (hd : d ≤ 2*r) (v : Box r d) {s t : ℕ} (hs : s < 8) (ht : t < 8) (i : ℕ) :
    Fin (2^(16016*r)) :=
  ⟨(sample v s t i + (2^((16016*r-2)):ℕ)).toNat, by
    have ht := sample_bound hr hd v hs ht i
    have hu : 2^2 * 2^((16016*r-2)) ≤ (2:ℕ)^(16016*r) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hp : 0 < (2:ℕ)^((16016*r-2)) := Nat.pow_pos (by decide)
    omega⟩

private theorem packValue_eq {r d s t i : ℕ} (hr : 10 ≤ r) (hd : d ≤ 2*r) {v w : Box r d} (hs : s < 8) (ht : t < 8)
    (h : packValue hr hd v hs ht i = packValue hr hd w hs ht i) : sample v s t i = sample w s t i := by
  have hh := congrArg Fin.val h
  change (sample v s t i + (2^((16016*r-2)):ℕ)).toNat = (sample w s t i + (2^((16016*r-2)):ℕ)).toNat at hh
  have := sample_bound hr hd v hs ht i
  have := sample_bound hr hd w hs ht i
  omega

def order (p q l : ℕ) := if l ≤ 3 then p else q

private theorem dimension {r p q d : ℕ} (hw : Schedule r p q d) :
    Fintype.card ((a : Fin 4) → Fin (order p q (primeFor a)) → Fin (2^(16016*r))) <
      Fintype.card (Box r d) := by
  rw [Fintype.card_pi, Fin.prod_univ_four]
  simp only [Box, Vec, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_mul,
    ← pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  change 16016*r*p + 16016*r*p + 16016*r*q + 16016*r*q <
    16000*r*(d+r+1) + (16000*r*(d+1) + 16000*r*(d-r-1+1))
  convert Nat.mul_lt_mul_of_pos_right (capacity hw) (by have := hw.bounds; omega : 0 < r)
    using 1 <;> ring

theorem interpolate {r p q d : ℕ} (hw : Schedule r p q d) (s t : Fin 4 → ℕ)
    (hs : ∀ a, s a < 8) (ht : ∀ a, t a < 8) :
    ∃ A B D : ℤ[X], A.natDegree ≤ d+r ∧ B.natDegree ≤ d ∧ D.natDegree ≤ d-r-1 ∧
      (∀ i, (A.coeff i).natAbs ≤ 2^(16000*r)) ∧
      (∀ i, (B.coeff i).natAbs ≤ 2^(16000*r)) ∧
      (∀ i, (D.coeff i).natAbs ≤ 2^(16000*r)) ∧
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧ ∀ a, ∀ i < order p q (primeFor a),
        jet (form A B D (t a)) (s a) i = 0 := by
  obtain ⟨hr,_,_,_,hd⟩ := hw.bounds
  let f : Box r d → (a : Fin 4) → Fin (order p q (primeFor a)) → Fin (2^(16016*r)) :=
    fun v a i => packValue hr hd v (hs a) (ht a) i.val
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (dimension hw)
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
