module

public import Erdos699.EightThirteen
import all Erdos699.EightThirteen

/-!
# Equality in the twelve-prime bounds

With all four small prime positions in the first four rows, the two
axis estimates and the row estimate are simultaneously sharp. Every
label is then at most five, and each of the last four rows has two primes.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PairMass
open Finset Slots Nine

set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

private theorem short_of_sum {n j x : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : (primes n).card = 12) (hx : x = j ∨ x = n-j)
    (hs : ∑ p ∈ primes n, x%p ≤ 25) :
    ∀ p ∈ primes n, x%p ≤ 5 := by
  have h : (∑ p ∈ primes n, (5-x%p)) ≤ 35 := by
    have he (a : ℕ) : 5-a = ∑ i ∈ range 5, if a < i+1 then 1 else 0 := by
      simp only [sum_range_succ, sum_range_zero]
      split_ifs <;> omega
    simp_rw [he]
    rw [sum_comm]
    simp only [sum_boole, Nat.cast_id]
    apply le_trans _ (by decide +kernel : ∑ i ∈ range 5, (2*(i+1)+1) ≤ 35)
    exact sum_le_sum fun i hi => axis_prefix hij hj hbad hc hx (by have := mem_range.mp hi; omega)
  have hl : ∀ p ∈ primes n, 5 ≤ (5-x%p)+x%p := fun _ _ => by omega
  have he : (∑ _p ∈ primes n, 5) = ∑ p ∈ primes n, ((5-x%p)+x%p) := by
    refine le_antisymm (sum_le_sum hl) ?_
    rw [sum_const, hc, smul_eq_mul, sum_add_distrib]
    omega
  intro p hp
  have := (sum_eq_sum_iff_of_le hl).mp he p hp
  omega

theorem short_axes {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : (primes n).card = 12) (hs : 6 ≤ (residues n 3).sum) :
    ∀ p ∈ primes n, j%p ≤ 5 ∧ (n-j)%p ≤ 5 := by
  have h := deficit hij hj hbad
  have hl := axis_sum hij hj hbad hc (Or.inl (rfl : j = j))
  have hr := axis_sum hij hj hbad hc (Or.inr (rfl : n-j = n-j))
  have he : (∑ p ∈ primes n, (7-n%p)) + (∑ p ∈ primes n, j%p) +
      (∑ p ∈ primes n, (n-j)%p) = 84 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine (sum_congr (s₂:=primes n) (g:=fun _ => 7) rfl ?_).trans ?_
    · intro p hp
      obtain ⟨ht,he,_⟩ := point hij hj hbad hp
      omega
    rw [sum_const, hc, smul_eq_mul]
  intro p hp
  exact ⟨short_of_sum hij hj hbad hc (Or.inl rfl) (by omega) p hp,
    short_of_sum hij hj hbad hc (Or.inr rfl) (by omega) p hp⟩

theorem last_rows {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : (primes n).card = 12)
    (hi : ({n%8,n%27,n%125,n%343} : Finset ℕ) = {0,1,2,3})
    (hl : 4 ≤ t) (ht : t < 8) :
    ((n-t).primeFactors.filter (fun p => 8 ≤ p)).card ≤ 2 ∧
      ((n-t).primeFactors.filter (fun p => 8 ≤ p)) ⊆ primes n := by
  let f : ℕ → ℕ := fun r => if r < 4 then 1 else 2
  let g : ℕ → ℕ := fun r => ((primes n).filter fun p => n%p = r).card
  have h : ∀ r ∈ range 8, f r ≤ g r := by
    intro r hr
    have hr' := mem_range.mp hr
    apply le_trans _ (card_le_card (row_subset hij hj hr'))
    unfold f
    split
    · obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj hbad hr'
      exact card_pos.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,h8⟩⟩
    · apply unoccupied_two hij hj hbad hr'
      rw [hi]
      simp only [mem_insert, mem_singleton]
      omega
  have hm : ∀ p ∈ primes n, n%p ∈ range 8 :=
    fun _ hp => mem_range.mpr (point hij hj hbad hp).1
  have he : ∑ r ∈ range 8, f r = ∑ r ∈ range 8, g r := by
    rw [show ∑ r ∈ range 8, f r = 12 by decide +kernel, ← hc]
    exact card_eq_sum_card_fiberwise (f:=fun p => n%p) hm
  have ht' := (sum_eq_sum_iff_of_le h).mp he t (mem_range.mpr ht)
  have hs := row_subset hij hj ht
  exact ⟨(card_le_card hs).trans_eq (ht'.symm.trans (ite_eq_right (by omega))),hs.trans (filter_subset _ _)⟩

end Erdos699.Peaks.Eight.PairMass
