module

public import Erdos699.EightAbsInterp
import all Erdos699.EightAbsInterp

/-!
# Taylor interpolation at four arbitrary pairs of small positions

The first coordinate determines the center of the Taylor expansion.
The second coordinate is used only in the quadratic evaluation.
Both coordinates are bounded independently, so the original coefficient
box and the original cardinality bound still apply.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.MixedAbs
open Abs Polynomial

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

private def test {r : ℕ} (v : Values r) (s t i : ℕ) : ℤ :=
  jet (form (poly v.1) (poly v.2.1) (poly v.2.2) t) s i

private theorem test_bound {r s t : ℕ} (hr : 397 ≤ r) (v : Values r) (hs : s < 8) (ht : t < 8)
    (i : ℕ) : (test v s t i).natAbs ≤ 2^((4012*r-2)) := by
  rw [test, jet_form]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.add_le_add (small_jet hr hs le_rfl v.1 i)
    (Nat.mul_le_mul ht.le (small_jet hr hs (by omega) v.2.1 i)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left ht.le 2) (small_jet hr hs (by omega) v.2.2 i))).trans ?_
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 7+(4012*r-9) ≤ (4012*r-2)))
  rw [pow_add]
  omega

private def encode {r : ℕ} (hr : 397 ≤ r) (v : Values r) {s t : ℕ} (hs : s < 8) (ht : t < 8) (i : ℕ) :
    Fin (2^(4012*r)) :=
  ⟨(test v s t i + (2^((4012*r-2)):ℕ)).toNat, by
    have ht := test_bound hr v hs ht i
    have hu : 2^2 * 2^((4012*r-2)) ≤ (2:ℕ)^(4012*r) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hp : 0 < (2:ℕ)^((4012*r-2)) := Nat.pow_pos (by decide)
    omega⟩

private theorem encode_eq {r s t i : ℕ} (hr : 397 ≤ r) {v w : Values r} (hs : s < 8) (ht : t < 8)
    (h : encode hr v hs ht i = encode hr w hs ht i) : test v s t i = test w s t i := by
  have hh := congrArg Fin.val h
  change (test v s t i + (2^((4012*r-2)):ℕ)).toNat = (test w s t i + (2^((4012*r-2)):ℕ)).toNat at hh
  have := test_bound hr v hs ht i
  have := test_bound hr w hs ht i
  omega

theorem interpolate {r : ℕ} (hr : 397 ≤ r) (s t : Fin 4 → ℕ)
    (hs : ∀ a, s a < 8) (ht : ∀ a, t a < 8) :
    ∃ A B D : ℤ[X], A.natDegree ≤ (2*r+28*r/83-(2+min 1 (r/510))) ∧ B.natDegree ≤ (r+28*r/83) ∧ D.natDegree ≤ (28*r/83+(2+min 1 (r/510))) ∧
      (∀ i, (A.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (∀ i, (B.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (∀ i, (D.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧ ∀ a, ∀ i < r, jet (form A B D (t a)) (s a) i = 0 := by
  let f : Values r → Fin 4 → Fin r → Fin (2^(4012*r)) :=
    fun v a i => encode hr v (hs a) (ht a) i.val
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (Abs.count hr)
  have ha := diff_bound v.1 w.1
  have hb := diff_bound v.2.1 w.2.1
  have hd := diff_bound v.2.2 w.2.2
  refine ⟨_,_,_,ha.1,hb.1,hd.1,ha.2,hb.2,hd.2,?_,?_⟩
  · by_contra! h
    exact hne (Prod.ext (poly_inj h.1) (Prod.ext (poly_inj h.2.1) (poly_inj h.2.2)))
  · intro a i hi
    have h := encode_eq hr (v:=v) (w:=w) (i:=i) (hs a) (ht a)
      (congrFun (congrFun he a) ⟨i,hi⟩)
    simp only [test, jet_form] at h
    rw [jet_form, jet_sub, jet_sub, jet_sub]
    rw [← sub_eq_zero] at h
    convert h using 1
    ring

end Erdos699.Peaks.Eight.MixedAbs
