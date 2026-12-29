module

public import Erdos699.EightMorePoints
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lower bounds for the mass on a prescribed number of marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyThree
open Finset

set_option Elab.async false
set_option maxHeartbeats 1600000

variable {α : Type} [DecidableEq α]

theorem top_subset (w : α → ℕ) {k : ℕ} {S : Finset α} (hk : k ≤ S.card) :
    ∃ U ⊆ S, U.card = k ∧ k*(∑ p ∈ S, w p) ≤ S.card*(∑ p ∈ U, w p) := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ k ih =>
    by_cases h : k+1 = S.card
    · exact ⟨S,Subset.refl _,h.symm,by rw [h]⟩
    obtain ⟨p,hp,hm⟩ := exists_max_image S w (card_pos.mp (by omega))
    have hc := card_erase_of_mem hp
    obtain ⟨U,hu,hu',hw⟩ := ih (S:=S.erase p) (by omega)
    have hn : p ∉ U := fun h => notMem_erase p S (hu h)
    refine ⟨insert p U, insert_subset hp (hu.trans (erase_subset _ _)), ?_,?_⟩
    · rw [card_insert_of_notMem hn,hu']
    rw [sum_insert hn]
    have ht : ∑ x ∈ S, w x ≤ S.card*w p :=
      (sum_le_sum hm).trans_eq (by rw [sum_const,smul_eq_mul])
    have hs := sum_erase_add _ w hp
    have hc' : S.card = (S.erase p).card+1 := by omega
    rw [← hs,hc'] at ht ⊢
    have hu'' : k ≤ (S.erase p).card := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (S.erase p).card by omega)
    have he := Nat.mul_le_mul_left ((S.erase p).card+1) hw
    have he' := Nat.mul_le_mul_left ((S.erase p).card-k) ht
    have hm' : (S.erase p).card-k+k = (S.erase p).card := Nat.sub_add_cancel hu''
    have eq : ((S.erase p).card-k) * (w p + ∑ x ∈ S.erase p, w x) +
        k * (w p + ∑ x ∈ S.erase p, w x) =
        (S.erase p).card * (w p + ∑ x ∈ S.erase p, w x) := by rw [← add_mul,hm']
    have eq' := congrArg (fun z => z * (((S.erase p).card+1)*w p)) hm'
    nlinarith only [eq,eq',he,he']

theorem top_within (w : α → ℕ) {k : ℕ} {U S : Finset α}
    (hu : U ⊆ S) (hk : k ≤ U.card) :
    ∃ V ⊆ S, V.card = k ∧ k*(∑ p ∈ U, w p) ≤ U.card*(∑ p ∈ V, w p) := by
  obtain ⟨V,hv,hc,hs⟩ := top_subset w hk
  exact ⟨V,hv.trans hu,hc,hs⟩

/-- Take all points outside U, and the heaviest points needed from U. -/
theorem omit_from (w : α → ℕ) {k : ℕ} {U S : Finset α}
    (hu : U ⊆ S) (hk : k ≤ U.card) :
    ∃ V ⊆ S, V.card+k = S.card ∧
      U.card*(∑ p ∈ S, w p) ≤ U.card*(∑ p ∈ V, w p) + k*(∑ p ∈ U, w p) := by
  obtain ⟨A,ha,hc,hs⟩ := top_subset w (Nat.sub_le U.card k)
  have hd : Disjoint (S \ U) A :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (ha hy)
  refine ⟨(S \ U) ∪ A, union_subset sdiff_subset (ha.trans hu), ?_, ?_⟩
  · have := card_le_card hu
    rw [card_union_of_disjoint hd, card_sdiff_of_subset hu,hc]
    omega
  rw [sum_union hd,← sum_sdiff hu, Nat.mul_add, Nat.mul_add, add_assoc]
  refine Nat.add_le_add_left ?_ _
  have he := Nat.add_le_add_right hs (k*(∑ p ∈ U, w p))
  rwa [← add_mul,Nat.sub_add_cancel hk] at he

end Erdos699.Peaks.Eight.Quint.TwentyThree
