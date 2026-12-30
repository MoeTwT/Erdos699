module

public import Erdos699.EightTangentBoxDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log

/-! # Pricing the contact equations separately

The translation cost depends on the row of the triangular grid.
Only directional equations incur the binomial and direction factors.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

def rowSize (t k u : ℕ) : ℕ :=
  if u = 2 then (t+1)^27 else (k+1)*((t+1)^27 * 2048^k)

def rowBits (R : Row) : ℕ := (rowSize R.1 R.2.2.1 R.2.2.2.1).log2 + 1

private theorem entry_bound {d : Exp2} (hd : d ∈ indices 27) {t s : ℕ} (hs : s ≤ t)
    (k i : ℕ) : (entry (monomial d 1) t s k i).natAbs ≤ (t+1)^27 := by
  have hp : ∀ r : Fin 2, (![(t:ℤ),(s:ℤ)] r).natAbs ≤ t := by
    intro r
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · exact le_rfl
    · exact hs
  exact (translate_monomial_le hp d _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos t) (mem_indices.mp hd))

private theorem tangent_bound {d : Exp2} (hd : d ∈ indices 27) {t s : ℕ} (hs : s ≤ t)
    (k z : ℕ) {v : Dir} (hv : small v) :
    (tangent (monomial d 1) t s k v z).natAbs ≤ (k+1)*((t+1)^27 * 2048^k) := by
  unfold tangent
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (k+1), (t+1)^27 * 2048^k := by
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
      rw [Nat.mul_assoc _ (v.1^_), Nat.mul_assoc _ (i.choose z),
        show (2048:ℕ) = 2*1024 by decide, mul_pow]
      refine Nat.mul_le_mul (entry_bound hd hs k i) (Nat.mul_le_mul
        ((Nat.choose_le_two_pow i z).trans (Nat.pow_le_pow_right (by decide) hi')) ?_)
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left hv.2.1 (k-i))
        (Nat.pow_le_pow_left hv.2.2 (i-z))).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]

theorem cell_bound {V : Field}
    (hv : ∀ t s u : ℕ, t < 8 → s ≤ t → u < 2 → small (V t s u))
    (d : Exp2) (hd : d ∈ indices 27) (R : Row) (hR : R ∈ rows) :
    (M V d R).natAbs ≤ 2^(rowBits R) := by
  obtain ⟨t,s,k,u,z⟩ := R
  obtain ⟨ht,hs,_,h⟩ := mem_rows.mp hR
  unfold rowBits
  rw [Nat.log2_eq_log_two]
  refine le_trans ?_ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (rowSize t k u)).le
  simp only [M, functional, rowSize]
  split
  · exact entry_bound hd hs k z
  next hne =>
    have hu : u < 2 := by
      split at h
      · exact False.elim (hne h.1)
      · exact h.1
    exact tangent_bound hd hs k z (hv t s u ht hs hu)

private theorem sum_list_bound (L : List Row) (f : Row → ℕ) :
    ∑ R ∈ L.toFinset, f R ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ L.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (Nat.le_add_left _ _)
    rw [sum_insert h]
    exact Nat.add_le_add_left ih _

theorem list_cost : rowList.length = 397 ∧
    (rowList.map (fun R => rowBits R + 9)).sum = 34538 := by
  decide +kernel

private theorem fit_of_cost (L : List Row) (hc : L.length = 397 ∧
    (L.map (fun R => rowBits R + 9)).sum = 34538) :
    (∑ R ∈ L.toFinset, (3848 + rowBits R + 9)) < 3848 * (indices 27).card := by
  have h₁ : L.toFinset.card ≤ 397 := (List.toFinset_card_le L).trans_eq hc.1
  have h₂ : ∑ R ∈ L.toFinset, (rowBits R + 9) ≤ 34538 :=
    (sum_list_bound L (fun R => rowBits R + 9)).trans_eq hc.2
  have h₃ : (indices 27).card = 406 := by rw [indices_card]; decide +kernel
  simp only [Nat.add_assoc, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at h₂ ⊢
  omega

theorem bits_fit : (∑ R ∈ rows, (3848 + rowBits R + 9)) < 3848 * (indices 27).card :=
  fit_of_cost rowList list_cost

end Erdos699.Peaks.Eight.Quint.Pencil
