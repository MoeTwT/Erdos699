module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A small integer relation on at most fourteen grid points

Select fifteen coefficients in a weighted box of size 2^1975. For each
point, reverse the coordinate in every negative term before taking its
absolute value. This changes the signed linear form by a fixed offset and
packs its values into fewer than 2^141 slots. Fourteen records therefore
require at most 1974 bits. Subtracting two inputs with the same records
gives the desired nonzero relation.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset

set_option Elab.async false
set_option maxHeartbeats 1200000

private def offsetTerm {N : ℕ} (x : Fin N) (z : ℤ) : ℕ :=
  (if 0 ≤ z then x.val else N-1-x.val) * z.natAbs

private theorem offset_diff {N : ℕ} (x y : Fin N) (z : ℤ) :
    (offsetTerm x z : ℤ) - offsetTerm y z = ((x.val : ℤ) - y.val)*z := by
  unfold offsetTerm
  rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul]
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz, ite_eq_left hz, show (z.natAbs : ℤ) = z by omega]
  · rw [ite_eq_right hz, ite_eq_right hz, show (z.natAbs : ℤ) = -z by omega,
      show ((N-1-x.val : ℕ) : ℤ) - (N-1-y.val : ℕ) = -((x.val : ℤ)-y.val) by omega,
      neg_mul_neg]

private abbrev InputBox (e : Fin 15 → ℕ) := (i : Fin 15) → Fin (2^(137-e i))

private theorem packed_lt {e : Fin 15 → ℕ} (hb : ∀ i, e i ≤ 8)
    (x : InputBox e) (w : Fin 15 → ℤ) (hw : ∀ i, (w i).natAbs ≤ 2^(e i)) :
    (∑ i, offsetTerm (x i) (w i)) < 2^141 := by
  have h (i : Fin 15) : offsetTerm (x i) (w i) ≤ 2^137 := by
    have he : e i ≤ 137 := (hb i).trans (by decide)
    have hx : (if 0 ≤ w i then (x i).val else 2^(137-e i)-1-(x i).val) ≤ 2^(137-e i) := by
      split
      · exact (x i).isLt.le
      exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    exact (Nat.mul_le_mul hx (hw i)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel he])
  refine lt_of_le_of_lt (sum_le_sum fun i _ => h i) ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  decide +kernel

private theorem box_larger {S : Finset (ℕ × ℕ)} {e : Fin 15 → ℕ}
    (hs : S.card ≤ 14) (he : ∑ i, e i = 80) (hb : ∀ i, e i ≤ 8) :
    Fintype.card (S → Fin (2^141)) < Fintype.card (InputBox e) := by
  have hd : (∑ i, (137-e i)) + ∑ i, e i = 15*137 := by
    rw [← sum_add_distrib]
    have hh (i : Fin 15) : 137-e i + e i = 137 :=
      Nat.sub_add_cancel ((hb i).trans (by decide))
    simp only [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [he] at hd
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ← pow_mul]
  unfold InputBox
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [prod_pow_eq_pow_sum]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

theorem pigeonhole {S : Finset (ℕ × ℕ)} {w : (ℕ × ℕ) → Fin 15 → ℤ} {e : Fin 15 → ℕ}
    (hs : S.card ≤ 14) (he : ∑ i, e i = 80) (hb : ∀ i, e i ≤ 8)
    (hw : ∀ p ∈ S, ∀ i, (w p i).natAbs ≤ 2^(e i)) :
    ∃ c : Fin 15 → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, (c i).natAbs ≤ 2^(137-e i)) ∧
      ∀ p ∈ S, ∑ i, c i*w p i = 0 := by
  let f : InputBox e → S → Fin (2^141) := fun x p =>
    ⟨∑ i, offsetTerm (x i) (w p.val i), packed_lt hb x (w p.val) (hw p.val p.property)⟩
  obtain ⟨x,y,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (box_larger hs he hb)
  refine ⟨fun i => ((x i).val : ℤ)-(y i).val,?_,?_,?_⟩
  · by_contra! h
    apply hne
    funext i
    apply Fin.ext
    have := h i
    omega
  · intro i
    change (((x i).val : ℤ)-(y i).val).natAbs ≤ 2^(137-e i)
    have hx := (x i).isLt
    have hy := (y i).isLt
    omega
  · intro p hp
    have hz := congrArg Fin.val (congrFun heq (⟨p,hp⟩ : S))
    change (∑ i, offsetTerm (x i) (w p i)) = ∑ i, offsetTerm (y i) (w p i) at hz
    simp_rw [← offset_diff, sum_sub_distrib, ← Nat.cast_sum, hz, sub_self]

end Erdos699.Peaks.Eight.Quartic025
