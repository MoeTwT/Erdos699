module

public import Erdos699.EightContactBox
import all Erdos699.EightContactBox
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-! # Bounded integral dependence with a separate budget for each equation

The code for an equation of height H has r + H + b bits. The output
box is a dependent product, so the total cost is the sum over the
equations and does not require a common upper bound for H.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset

set_option Elab.async false
set_option maxHeartbeats 1200000

theorem row_dependence {ι κ : Type} (s : Finset ι) (t : Finset κ)
    {r b : ℕ} (H : κ → ℕ) (hs : s.card < 2^b) (hr : (∑ k ∈ t, (r + H k + b)) < r * s.card)
    (M : ι → κ → ℤ) (hb : ∀ i ∈ s, ∀ k ∈ t, (M i k).natAbs ≤ 2^(H k)) :
    ∃ a : ι → ℤ, (∃ i ∈ s, a i ≠ 0) ∧ (∀ i ∈ s, (a i).natAbs ≤ 2^r) ∧
      (∀ k ∈ t, ∑ i ∈ s, a i * M i k = 0) := by
  classical
  have bound (x : s → Fin (2^r)) (k : t) :
      (∑ i : s, encode (M i.val k.val) (x i)) < 2^(r + H k.val + b) := by
    calc
      _ ≤ ∑ _i : s, 2^(r + H k.val) := by
        apply sum_le_sum
        intro i _
        rw [encode, pow_add]
        apply Nat.mul_le_mul _ (hb i.val i.property k.val k.property)
        split
        · exact (x i).isLt.le
        · exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
      _ = s.card * 2^(r + H k.val) := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]
      _ < 2^(r + H k.val + b) := by
        rw [mul_comm, pow_add 2 (r + H k.val) b]
        exact Nat.mul_lt_mul_of_pos_left hs (Nat.pow_pos (by decide))
  let Output := (k : t) → Fin (2^(r + H k.val + b))
  let f : (s → Fin (2^r)) → Output := fun x k =>
    ⟨∑ i : s, encode (M i.val k.val) (x i), bound x k⟩
  have hc : Fintype.card Output < Fintype.card (s → Fin (2^r)) := by
    unfold Output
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
    omega
  · intro k hk
    have hz := congrArg Fin.val (congrFun heq (⟨k, hk⟩ : t))
    change (∑ i : s, encode (M i.val k) (x i)) = ∑ i : s, encode (M i.val k) (y i) at hz
    rw [← sum_coe_sort]
    simp_rw [ha, ← encode_diff, sum_sub_distrib, ← Nat.cast_sum, hz, sub_self]

end Erdos699.Peaks.Eight.Quint.Pencil
