module

public import Erdos699.EightContactBox
import all Erdos699.EightContactBox
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Signed integral dependence with a separate height for each column

Narrow the input interval for a column of height at most 2^H by H bits.
Each term in every output coordinate then fits in r bits, including the
fixed offset used for a negative coefficient.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Decic
open Finset

set_option Elab.async false
set_option maxHeartbeats 1200000

theorem weighted_dependence {ι κ : Type} (s : Finset ι) (t : Finset κ)
    {r b : ℕ} (H : ι → ℕ) (hs : s.card < 2^b) (hh : ∀ i ∈ s, H i ≤ r)
    (hr : (r + b) * t.card < ∑ i ∈ s, (r - H i))
    (M : ι → κ → ℤ) (hb : ∀ i ∈ s, ∀ k ∈ t, (M i k).natAbs ≤ 2^(H i)) :
    ∃ a : ι → ℤ, (∃ i ∈ s, a i ≠ 0) ∧ (∀ i ∈ s, (a i).natAbs ≤ 2^r) ∧
      (∀ k ∈ t, ∑ i ∈ s, a i * M i k = 0) := by
  classical
  let Box := (i : s) → Fin (2^(r - H i.val))
  have bound (x : Box) (k : t) :
      (∑ i : s, encode (M i.val k.val) (x i)) < 2^(r + b) := by
    calc
      _ ≤ ∑ _i : s, 2^r := by
        apply sum_le_sum
        intro i _
        have hx : (if 0 ≤ M i.val k.val then (x i).val else
            2^(r - H i.val) - 1 - (x i).val) ≤ 2^(r - H i.val) := by
          split
          · exact (x i).isLt.le
          exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        exact (Nat.mul_le_mul hx (hb i.val i.property k.val k.property)).trans_eq
          (by rw [← pow_add, Nat.sub_add_cancel (hh i.val i.property)])
      _ = s.card * 2^r := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]
      _ < 2^(r + b) := by
        rw [mul_comm, pow_add]
        exact Nat.mul_lt_mul_of_pos_left hs (Nat.pow_pos (by decide))
  let f : Box → t → Fin (2^(r + b)) := fun x k =>
    ⟨∑ i : s, encode (M i.val k.val) (x i), bound x k⟩
  have hc : Fintype.card (t → Fin (2^(r + b))) < Fintype.card Box := by
    unfold Box
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ← pow_mul, Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [prod_pow_eq_pow_sum]
    refine Nat.pow_lt_pow_right (by decide : 1 < 2) ?_
    rwa [← sum_coe_sort] at hr
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let a (i : ι) : ℤ := if hi : i ∈ s then ((x ⟨i, hi⟩).val : ℤ) - (y ⟨i, hi⟩).val else 0
  have ha (i : s) : a i.val = ((x i).val : ℤ) - (y i).val := dite_eq_left i.property
  refine ⟨a, ?_, ?_, ?_⟩
  · by_contra! hz
    apply hne
    funext i
    apply Fin.ext
    have h := (ha i).symm.trans (hz i.val i.property)
    omega
  · intro i hi
    rw [ha (⟨i, hi⟩ : s)]
    have hx := (x ⟨i, hi⟩).isLt
    have hy := (y ⟨i, hi⟩).isLt
    change (x ⟨i, hi⟩).val < 2^(r - H i) at hx
    change (y ⟨i, hi⟩).val < 2^(r - H i) at hy
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le r (H i)))
    omega
  · intro k hk
    have hz := congrArg Fin.val (congrFun heq (⟨k, hk⟩ : t))
    change (∑ i : s, encode (M i.val k) (x i)) = ∑ i : s, encode (M i.val k) (y i) at hz
    rw [← sum_coe_sort]
    simp_rw [ha, ← encode_diff, sum_sub_distrib, ← Nat.cast_sum, hz, sub_self]

end Erdos699.Peaks.Eight.Quint.Decic
