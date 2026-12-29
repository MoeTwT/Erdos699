module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Bounded integral dependence with variable height

Generalize the signed interval encoding of `EightQuintBoxLinear` to both
the local contact system and the larger elimination system. Each summand
is nonnegative and bounded by the product of the two heights. A collision
in all coordinates cancels the translations of the negative summands.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset

set_option Elab.async false

private def encode {N : ℕ} (z : ℤ) (x : Fin N) : ℕ :=
  (if 0 ≤ z then x.val else N - 1 - x.val) * z.natAbs

private theorem encode_diff {N : ℕ} (z : ℤ) (x y : Fin N) :
    (encode z x : ℤ) - encode z y = ((x.val : ℤ) - y.val) * z := by
  unfold encode
  rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul]
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz, ite_eq_left hz, show (z.natAbs : ℤ) = z by omega]
  · rw [ite_eq_right hz, ite_eq_right hz, show (z.natAbs : ℤ) = -z by omega,
      show ((N - 1 - x.val : ℕ) : ℤ) - (N - 1 - y.val : ℕ) = -((x.val : ℤ) - y.val) by omega,
      neg_mul_neg]

/-- More input bits than output bits suffice for a bounded nonzero vector
in the left kernel. The `b` bits allow for adding all the summands. -/
theorem bounded_dependence {ι κ : Type} (s : Finset ι) (t : Finset κ)
    {r H b : ℕ} (hs : s.card < 2^b) (hr : (r + H + b) * t.card < r * s.card)
    (M : ι → κ → ℤ) (hb : ∀ i ∈ s, ∀ k ∈ t, (M i k).natAbs ≤ 2^H) :
    ∃ a : ι → ℤ, (∃ i ∈ s, a i ≠ 0) ∧ (∀ i ∈ s, (a i).natAbs ≤ 2^r) ∧
      (∀ k ∈ t, ∑ i ∈ s, a i * M i k = 0) := by
  classical
  have bound (x : s → Fin (2^r)) (k : t) :
      (∑ i : s, encode (M i.val k.val) (x i)) < 2^(r + H + b) := by
    calc
      _ ≤ ∑ _i : s, 2^(r + H) := by
        apply sum_le_sum
        intro i _
        rw [encode, pow_add]
        apply Nat.mul_le_mul _ (hb i.val i.property k.val k.property)
        split
        · exact (x i).isLt.le
        · exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
      _ = s.card * 2^(r + H) := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]
      _ < 2^(r + H + b) := by
        rw [mul_comm, pow_add 2 (r + H) b]
        exact Nat.mul_lt_mul_of_pos_left hs (Nat.pow_pos (by decide))
  let f : (s → Fin (2^r)) → t → Fin (2^(r + H + b)) := fun x k =>
    ⟨∑ i : s, encode (M i.val k.val) (x i), bound x k⟩
  have hc : Fintype.card (t → Fin (2^(r + H + b))) < Fintype.card (s → Fin (2^r)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hr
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

end Erdos699.Peaks.Eight.Quint
