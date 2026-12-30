module

public import Erdos699.EightSparseCount
import all Erdos699.EightOuterCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting primes in an arbitrary set of selected cells

Count every prime in a selected cell, and at least one prime for each
strong mark outside the selection. Seven cells containing at least
three primes each contribute at least fourteen extra primes.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Adapt
open Finset Slots Residual Solo
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem large_bound (S : Finset (ℕ × ℕ)) :
    (points n j \ S).card + (∑ z ∈ S, (cellSet n j z.1 z.2).card) ≤
      ((n.choose 8).primeFactors.filter (fun p => 8 ≤ p)).card := by
  let P := (n.choose 8).primeFactors.filter (fun p => 8 ≤ p)
  let f := fun p => (slot n p, j % top n 8 p)
  have hsel : (∑ z ∈ S, (cellSet n j z.1 z.2).card) ≤ (P.filter (fun p => f p ∈ S)).card := by
    rw [← sum_card_fiberwise_eq_card_filter P S f]
    apply sum_le_sum
    intro z _
    apply card_le_card
    intro p hp
    obtain ⟨_,h8,ht,hs⟩ := cell_prime hp
    have hpf := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpf,h8.le⟩,Prod.ext ht hs⟩
  have hother : (points n j \ S).card ≤ (P.filter (fun p => f p ∉ S)).card := by
    apply le_trans _ (card_image_le (f:=f))
    apply card_le_card
    intro z hz
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
    obtain ⟨p,hp,he⟩ := mem_image.mp (Outer.strong_labels hij hj hbad hm)
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,?_⟩,he⟩
    change f p = z at he
    rwa [he]
  rw [Nat.add_comm]
  exact (Nat.add_le_add hsel hother).trans_eq
    (card_filter_add_card_filter_not (s:=P) (fun p => f p ∈ S))

theorem count_bound (S : Finset (ℕ × ℕ)) :
    strongCount n j + (∑ z ∈ S, (cellSet n j z.1 z.2).card) + 4 ≤
      (n.choose 8).primeFactors.card + S.card := by
  have h := choose_add_four hij hj hbad (large_bound hij hj hbad S)
  have hm : (points n j).card ≤ (points n j \ S).card + S.card :=
    card_le_card_sdiff_add_card
  rw [points_card] at hm
  omega

variable (hr : residues n 3 = ⟨5,1,0,2⟩) {S : Finset (ℕ × ℕ)} (hs : 7 ≤ S.card)
    (hf : ∀ z ∈ S, 3 ≤ (cellSet n j z.1 z.2).card)
include hr hs hf

theorem count : 45 ≤ (n.choose 8).primeFactors.card := by
  have h := count_bound hij hj hbad S
  have hm := twenty_seven_strong_5102 hij hj hbad hr
  have hf' : (∑ _z ∈ S, 3) ≤ ∑ z ∈ S, (cellSet n j z.1 z.2).card := sum_le_sum hf
  rw [sum_const,smul_eq_mul] at hf'
  omega

theorem count_inside {z : ℕ × ℕ} (hz : z ∈ S) (h4 : 4 ≤ (cellSet n j z.1 z.2).card) :
    46 ≤ (n.choose 8).primeFactors.card := by
  have h := count_bound hij hj hbad S
  have hm := twenty_seven_strong_5102 hij hj hbad hr
  have hf' : (∑ _z ∈ S, 3) < ∑ z ∈ S, (cellSet n j z.1 z.2).card :=
    sum_lt_sum hf ⟨z,hz,h4⟩
  rw [sum_const,smul_eq_mul] at hf'
  omega

theorem count_outside {z : ℕ × ℕ} (hz : z ∉ S) (h2 : 2 ≤ (cellSet n j z.1 z.2).card) :
    46 ≤ (n.choose 8).primeFactors.card := by
  have h := count_bound hij hj hbad (insert z S)
  rw [sum_insert hz,card_insert_of_notMem hz] at h
  have hm := twenty_seven_strong_5102 hij hj hbad hr
  have hf' : (∑ _z ∈ S, 3) ≤ ∑ z ∈ S, (cellSet n j z.1 z.2).card := sum_le_sum hf
  rw [sum_const,smul_eq_mul] at hf'
  omega

end Erdos699.Peaks.Eight.Quint.Pencil.Adapt
