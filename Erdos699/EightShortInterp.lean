module

public import Erdos699.EightAbsInterp
import all Erdos699.EightAbsInterp

/-!
# Interpolation for a span of twenty powers

Write r = 2 + floor(log_n m). The coefficients of 1, m and m² have
degrees spaced by r-1. At the four pairs of residues we impose r Taylor
conditions each. These degrees leave enough variables already for r = 22.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Finset Polynomial Abs

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

private theorem jet_small {r d s : ℕ} (hr : 22 ≤ r) (hs : s < 8) (hd : d ≤ (2*r+28*r/83-1))
    (v : Vec d (4000*r)) (i : ℕ) :
    (jet (poly v) s i).natAbs ≤ 2^((4012*r-9)) := by
  have h (j : ℕ) : ((poly v).coeff j).natAbs ≤ 2^(4000*r) := by
    have := poly_coeff v j
    omega
  refine (jet_bound i (poly_degree v) h (le_of_lt hs) (by decide)).trans ?_
  rw [show 8 = 2^3 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private abbrev ShortValues (r : ℕ) :=
  Vec ((2*r+28*r/83-1)) (4000*r) × Vec ((r+28*r/83)) (4000*r) × Vec ((28*r/83+1)) (4000*r)

private def sample {r : ℕ} (v : ShortValues r) (s t i : ℕ) : ℤ :=
  jet (form (poly v.1) (poly v.2.1) (poly v.2.2) t) s i

private theorem sample_bound {r s t : ℕ} (hr : 22 ≤ r) (v : ShortValues r) (hs : s < 8) (ht : t < 8)
    (i : ℕ) : (sample v s t i).natAbs ≤ 2^((4012*r-2)) := by
  rw [sample, jet_form]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.add_le_add (jet_small hr hs le_rfl v.1 i)
    (Nat.mul_le_mul ht.le (jet_small hr hs (by omega) v.2.1 i)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left ht.le 2) (jet_small hr hs (by omega) v.2.2 i))).trans ?_
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 7+(4012*r-9) ≤ (4012*r-2)))
  rw [pow_add]
  omega

private def packValue {r : ℕ} (hr : 22 ≤ r) (v : ShortValues r) {s t : ℕ} (hs : s < 8) (ht : t < 8) (i : ℕ) :
    Fin (2^(4012*r)) :=
  ⟨(sample v s t i + (2^((4012*r-2)):ℕ)).toNat, by
    have ht := sample_bound hr v hs ht i
    have hu : 2^2 * 2^((4012*r-2)) ≤ (2:ℕ)^(4012*r) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hp : 0 < (2:ℕ)^((4012*r-2)) := Nat.pow_pos (by decide)
    omega⟩

private theorem packValue_eq {r s t i : ℕ} (hr : 22 ≤ r) {v w : ShortValues r} (hs : s < 8) (ht : t < 8)
    (h : packValue hr v hs ht i = packValue hr w hs ht i) : sample v s t i = sample w s t i := by
  have hh := congrArg Fin.val h
  change (sample v s t i + (2^((4012*r-2)):ℕ)).toNat = (sample w s t i + (2^((4012*r-2)):ℕ)).toNat at hh
  have := sample_bound hr v hs ht i
  have := sample_bound hr w hs ht i
  omega

private theorem dimension {r : ℕ} (hr : 22 ≤ r) :
    Fintype.card (Fin 4 → Fin r → Fin (2^(4012*r))) < Fintype.card (ShortValues r) := by
  simp only [ShortValues, Vec, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_mul,
    ← pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have h : 4012 * r * 4 < 4000 * ((2*r+28*r/83-1+1) +
      (r+28*r/83+1) + (28*r/83+1+1)) := by omega
  convert Nat.mul_lt_mul_of_pos_right h (by omega : 0 < r) using 1 <;> ring

theorem interpolate {r : ℕ} (hr : 22 ≤ r) (s t : Fin 4 → ℕ)
    (hs : ∀ a, s a < 8) (ht : ∀ a, t a < 8) :
    ∃ A B D : ℤ[X], A.natDegree ≤ (2*r+28*r/83-1) ∧ B.natDegree ≤ (r+28*r/83) ∧ D.natDegree ≤ (28*r/83+1) ∧
      (∀ i, (A.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (∀ i, (B.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (∀ i, (D.coeff i).natAbs ≤ 2^(4000*r)) ∧
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧ ∀ a, ∀ i < r, jet (form A B D (t a)) (s a) i = 0 := by
  let f : ShortValues r → Fin 4 → Fin r → Fin (2^(4012*r)) :=
    fun v a i => packValue hr v (hs a) (ht a) i.val
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (dimension hr)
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
