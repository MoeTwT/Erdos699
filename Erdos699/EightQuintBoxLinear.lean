module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A bounded integer relation for the elimination equations

For a negative entry, reverse the corresponding input interval before
multiplying by the absolute value. Every column sum is then nonnegative,
and subtracting two such sums recovers the signed linear form. Each column
costs at most 429 more bits than one input, since there are fewer than
2^9 terms and each matrix entry has magnitude at most 2^420.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset

set_option Elab.async false

private def shifted {N : ℕ} (x : Fin N) (z : ℤ) : ℕ :=
  (if 0 ≤ z then x.val else N - 1 - x.val) * z.natAbs

private theorem shifted_sub {N : ℕ} (x y : Fin N) (z : ℤ) :
    (shifted x z : ℤ) - shifted y z = ((x.val : ℤ) - y.val) * z := by
  unfold shifted
  rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul]
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz, ite_eq_left hz, show (z.natAbs : ℤ) = z by omega]
  · rw [ite_eq_right hz, ite_eq_right hz, show (z.natAbs : ℤ) = -z by omega,
      show ((N - 1 - x.val : ℕ) : ℤ) - (N - 1 - y.val : ℕ) = -((x.val : ℤ) - y.val) by omega,
      neg_mul_neg]

private theorem column_lt {ι : Type} {s : Finset ι} (hs : s.card = 352)
    {r : ℕ} (x : s → Fin (2^r)) (w : ι → ℤ) (hw : ∀ i ∈ s, (w i).natAbs ≤ 2^420) :
    (∑ i : s, shifted (x i) (w i.val)) < 2^(r + 420 + 9) := by
  have bound (i : s) : shifted (x i) (w i.val) ≤ 2^(r + 420) := by
    rw [shifted, pow_add]
    apply Nat.mul_le_mul _ (hw i.val i.property)
    split
    · exact (x i).isLt.le
    exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  refine lt_of_le_of_lt (sum_le_sum fun i _ => bound i) ?_
  rw [sum_const, card_univ, Fintype.card_coe, hs, nsmul_eq_mul, Nat.cast_id,
    pow_add 2 (r + 420) 9, mul_comm 352]
  exact Nat.mul_lt_mul_of_pos_left (by decide : 352 < 2^9) (Nat.pow_pos (by decide))

private theorem dependence_of_bits {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (hs : s.card = 352) (r : ℕ) (hr : (r + 420 + 9) * t.card < r * s.card)
    (M : ι → κ → ℤ) (hb : ∀ i ∈ s, ∀ k ∈ t, (M i k).natAbs ≤ 2^420) :
    ∃ a : ι → ℤ, (∃ i ∈ s, a i ≠ 0) ∧ (∀ i ∈ s, (a i).natAbs ≤ 2^r) ∧
      (∀ k ∈ t, ∑ i ∈ s, a i * M i k = 0) := by
  classical
  let f : (s → Fin (2^r)) → t → Fin (2^(r + 420 + 9)) := fun x k =>
    ⟨∑ i : s, shifted (x i) (M i.val k.val),
      column_lt hs x (fun i => M i k.val) (fun i hi => hb i hi k.val k.property)⟩
  have hcard : Fintype.card (t → Fin (2^(r + 420 + 9))) < Fintype.card (s → Fin (2^r)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hr
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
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
    change (∑ i : s, shifted (x i) (M i.val k)) = ∑ i : s, shifted (y i) (M i.val k) at hz
    rw [← sum_coe_sort]
    simp_rw [ha, ← shifted_sub, sum_sub_distrib, ← Nat.cast_sum, hz, sub_self]

/-- The 352 rows of the bounded integer matrix satisfy a nontrivial
integer relation whose coefficients have magnitude at most 2^160000. -/
theorem dependence {ι κ : Type} (s : Finset ι) (t : Finset κ) (hs : s.card = 352)
    (ht : t.card = 351) (M : ι → κ → ℤ) (hb : ∀ i ∈ s, ∀ k ∈ t, (M i k).natAbs ≤ 2^420) :
    ∃ a : ι → ℤ, (∃ i ∈ s, a i ≠ 0) ∧ (∀ i ∈ s, (a i).natAbs ≤ 2^160000) ∧
      (∀ k ∈ t, ∑ i ∈ s, a i * M i k = 0) :=
  dependence_of_bits s t hs 160000 (by rw [hs, ht]; decide) M hb

end Erdos699.Peaks.Eight.Quint
