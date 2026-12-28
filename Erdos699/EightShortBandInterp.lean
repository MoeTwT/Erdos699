module

public import Erdos699.EightAbsInterp
import all Erdos699.EightAbsInterp
import Mathlib.Algebra.BigOperators.Fin

/-!
# Interpolation for the bands from seven to nineteen

The three degrees differ successively by h + 1. Removing h mod 3
conditions at the second residue leaves one more variable than conditions.
The two rows may have different positions at every prime.
Each Taylor coefficient costs at most 250 extra bits.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Polynomial Abs

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

private abbrev BandValues (h H : ℕ) :=
  Vec (2*h+2+(1+h/3)) H × Vec (h+1+(1+h/3)) H × Vec (1+h/3) H

private def bandSample {h H : ℕ} (v : BandValues h H) (s t i : ℕ) : ℤ :=
  jet (form (poly v.1) (poly v.2.1) (poly v.2.2) t) s i

private theorem band_jet {d H s : ℕ} (hs : s < 8) (hd : d ≤ 47)
    (v : Vec d H) (i : ℕ) : (jet (poly v) s i).natAbs ≤ 2^(H+241) := by
  have h (j : ℕ) : ((poly v).coeff j).natAbs ≤ 2^H := by
    have := poly_coeff v j
    omega
  refine (jet_bound i (poly_degree v) h hs.le (by decide)).trans ?_
  rw [show 8 = 2^3 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem band_bound {h H s t : ℕ} (hu : h ≤ 19) (v : BandValues h H)
    (hs : s < 8) (ht : t < 8) (i : ℕ) : (bandSample v s t i).natAbs ≤ 2^(H+248) := by
  rw [bandSample, jet_form]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.add_le_add (band_jet hs (by omega) v.1 i)
    (Nat.mul_le_mul ht.le (band_jet hs (by omega) v.2.1 i)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left ht.le 2) (band_jet hs (by omega) v.2.2 i))).trans ?_
  rw [show H+248 = 7+(H+241) by omega, pow_add (2:ℕ) 7 (H+241)]
  omega

private def bandPack {h H : ℕ} (hu : h ≤ 19) (v : BandValues h H)
    {s t : ℕ} (hs : s < 8) (ht : t < 8) (i : ℕ) : Fin (2^(H+250)) :=
  ⟨(bandSample v s t i + (2^(H+248):ℕ)).toNat, by
    have hb := band_bound hu v hs ht i
    have hp : 0 < (2:ℕ)^(H+248) := Nat.pow_pos (by decide)
    rw [show H+250 = 2+(H+248) by omega, pow_add (2:ℕ) 2 (H+248)]
    omega⟩

private theorem bandPack_eq {h H s t i : ℕ} (hu : h ≤ 19) {v w : BandValues h H}
    (hs : s < 8) (ht : t < 8) (he : bandPack hu v hs ht i = bandPack hu w hs ht i) :
    bandSample v s t i = bandSample w s t i := by
  have hh := congrArg Fin.val he
  change (bandSample v s t i + (2^(H+248):ℕ)).toNat =
    (bandSample w s t i + (2^(H+248):ℕ)).toNat at hh
  have := band_bound hu v hs ht i
  have := band_bound hu w hs ht i
  omega

private def bandOrder (h : ℕ) (a : Fin 4) := h+2-(if a.val = 1 then h%3 else 0)

private theorem band_count {h : ℕ} (hl : 7 ≤ h) (hu : h ≤ 19) :
    Fintype.card ((a : Fin 4) → Fin (bandOrder h a) → Fin (2^(100000+250))) <
      Fintype.card (BandValues h 100000) := by
  rw [Fintype.card_pi, Fin.prod_univ_four]
  simp only [BandValues, Vec, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    ← pow_mul, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  change (100000+250)*(h+2) + (100000+250)*(h+2-h%3) + (100000+250)*(h+2) +
    (100000+250)*(h+2) < 100000*(2*h+2+(1+h/3)+1) +
    (100000*(h+1+(1+h/3)+1) + 100000*(1+h/3+1))
  omega

theorem band_interpolate {h : ℕ} (hl : 7 ≤ h) (hu : h ≤ 19)
    (s t : Fin 4 → ℕ) (hs : ∀ a, s a < 8) (ht : ∀ a, t a < 8) :
    ∃ A B D : ℤ[X], A.natDegree ≤ 2*h+2+(1+h/3) ∧
      B.natDegree ≤ h+1+(1+h/3) ∧ D.natDegree ≤ 1+h/3 ∧
      (∀ i, (A.coeff i).natAbs ≤ 2^100000) ∧
      (∀ i, (B.coeff i).natAbs ≤ 2^100000) ∧
      (∀ i, (D.coeff i).natAbs ≤ 2^100000) ∧
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧ ∀ a : Fin 4, ∀ i < h+2-(if a.val = 1 then h%3 else 0),
        jet (form A B D (t a)) (s a) i = 0 := by
  let f : BandValues h 100000 → (a : Fin 4) → Fin (bandOrder h a) → Fin (2^(100000+250)) :=
    fun v a i => bandPack hu v (hs a) (ht a) i.val
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (band_count hl hu)
  have ha := diff_bound v.1 w.1
  have hb := diff_bound v.2.1 w.2.1
  have hd := diff_bound v.2.2 w.2.2
  refine ⟨_,_,_,ha.1,hb.1,hd.1,ha.2,hb.2,hd.2,?_,?_⟩
  · by_contra! h
    exact hne (Prod.ext (poly_inj h.1) (Prod.ext (poly_inj h.2.1) (poly_inj h.2.2)))
  · intro a i hi
    have h := bandPack_eq hu (v:=v) (w:=w) (i:=i) (hs a) (ht a)
      (congrFun (congrFun he a) ⟨i,hi⟩)
    simp only [bandSample, jet_form] at h
    rw [jet_form, jet_sub, jet_sub, jet_sub]
    rw [← sub_eq_zero] at h
    convert h using 1
    ring

end Erdos699.Peaks.Eight.ShortSpan
