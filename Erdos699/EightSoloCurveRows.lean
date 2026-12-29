module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Selecting equations over the integers

Each pivot costs one equation and removes one variable. When a nonzero
solution is known, first eliminate one variable without paying for a row.
All these operations use cross multiplication.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Box
open Finset
set_option Elab.async false
set_option maxHeartbeats 900000

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

private theorem select_rows (S : Finset ι) (I : Finset κ) (W : ι → κ → ℤ) :
    ∃ T ⊆ S, T.card ≤ I.card ∧ ∀ x : κ → ℤ,
      (∀ p ∈ T, ∑ i ∈ I, W p i * x i = 0) → ∀ p ∈ S, ∑ i ∈ I, W p i * x i = 0 := by
  induction I using Finset.induction_on generalizing W with
  | empty => exact ⟨∅,empty_subset _,le_rfl,by simp⟩
  | @insert i I hi ih =>
    by_cases h : ∃ r ∈ S, W r i ≠ 0
    · obtain ⟨r,hr,hri⟩ := h
      let V := fun p j => W r i * W p j - W p i * W r j
      have eq (p : ι) (x : κ → ℤ) :
          ∑ j ∈ I, V p j * x j =
            W r i * (∑ j ∈ insert i I, W p j * x j) -
            W p i * (∑ j ∈ insert i I, W r j * x j) := by
        simp only [V,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,sum_insert hi]
        ring
      obtain ⟨T,ht,hc,hv⟩ := ih V
      refine ⟨insert r T,insert_subset hr ht,?_,?_⟩
      · rw [card_insert_of_notMem hi]
        exact (card_insert_le ..).trans (Nat.succ_le_succ hc)
      intro x hx p hp
      have hz := hx r (mem_insert_self r T)
      have h' := hv x (fun u hu => by
        rw [eq,hz,hx u (mem_insert_of_mem hu),mul_zero,mul_zero,sub_zero]) p hp
      rw [eq,hz,mul_zero,sub_zero] at h'
      exact (mul_eq_zero.mp h').resolve_left hri
    push Not at h
    obtain ⟨T,ht,hc,hv⟩ := ih W
    refine ⟨T,ht,hc.trans (card_le_card (subset_insert _ _)),?_⟩
    intro x hx p hp
    rw [sum_insert hi,h p hp,zero_mul,zero_add]
    apply hv x _ p hp
    intro u hu
    simpa only [sum_insert hi,h u (ht hu),zero_mul,zero_add] using hx u hu

theorem select_fewer (S : Finset ι) (I : Finset κ) (W : ι → κ → ℤ) (c : κ → ℤ)
    (hne : ∃ i ∈ I, c i ≠ 0) (hz : ∀ p ∈ S, ∑ i ∈ I, W p i * c i = 0) :
    ∃ T ⊆ S, T.card ≤ I.card-1 ∧ ∀ x : κ → ℤ,
      (∀ p ∈ T, ∑ i ∈ I, W p i * x i = 0) → ∀ p ∈ S, ∑ i ∈ I, W p i * x i = 0 := by
  obtain ⟨i,hi,hci⟩ := hne
  obtain ⟨T,ht,hc,hv⟩ := select_rows S (I.erase i) W
  rw [card_erase_of_mem hi] at hc
  refine ⟨T,ht,hc,?_⟩
  intro x hx p hp
  let y := fun j => c i * x j - x i * c j
  have eq (q : ι) (hq : q ∈ S) :
      ∑ j ∈ I.erase i, W q j * y j = c i * (∑ j ∈ I, W q j * x j) := by
    have h0 : y i = 0 := sub_eq_zero.mpr (mul_comm ..)
    have he : ∑ j ∈ I, W q j * y j = c i * (∑ j ∈ I, W q j * x j) -
        x i * (∑ j ∈ I, W q j * c j) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by dsimp [y]; ring
    rw [hz q hq,mul_zero,sub_zero,← add_sum_erase _ _ hi,h0,mul_zero,zero_add] at he
    exact he
  have hh := hv y (fun q hq => by rw [eq q (ht hq),hx q hq,mul_zero]) p hp
  rw [eq p hp] at hh
  exact (mul_eq_zero.mp hh).resolve_left hci

end Erdos699.Peaks.Eight.Quartic025.Box
