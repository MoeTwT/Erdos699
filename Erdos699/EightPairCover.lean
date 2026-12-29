module

public import Erdos699.EightPairMass

/-!
# A packing restriction for twelve large primes

If 2r+2 of the twelve primes use the first r labels on one side,
their full powers divide a descending factorial of length r. Pairing
up the remaining 10-2r primes brings the total cost down to degree five.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PairMass
open Finset Slots

set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

private theorem pair_cover {n j k : ℕ} {S : Finset ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hs : S ⊆ primes n) (hk : S.card = 2*k) :
    (∏ p ∈ S, top n 8 p) ≤ (16*n)^k := by
  induction k generalizing S with
  | zero =>
    have h : S = ∅ := card_eq_zero.mp (by omega)
    simp [h]
  | succ k ih =>
    obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have hq' : q ∈ S.erase p := mem_erase.mpr ⟨hne.symm,hq⟩
    have hc : ((S.erase p).erase q).card = 2*k := by
      rw [card_erase_of_mem hq', card_erase_of_mem hp]
      omega
    have hi := ih ((erase_subset _ _).trans ((erase_subset _ _).trans hs)) hc
    rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ _ hq', ← mul_assoc, pow_succ']
    exact Nat.mul_le_mul (pair hij hj hbad (hs hp) (hs hq) hne) hi

private theorem on_axis {n j x r : ℕ} {S : Finset ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hx : x = j ∨ x = n-j) (hs : S ⊆ (primes n).filter (fun p => x%p < r)) :
    (∏ p ∈ S, top n 8 p) ∣ x.descFactorial r := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp' := mem_filter.mp (hs (mem_insert_self p S))
    have hs' : S ⊆ (primes n).filter (fun q => x%q < r) := fun q hq => hs (mem_insert_of_mem hq)
    have hc : (top n 8 p).Coprime (∏ q ∈ S, top n 8 q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq' := (mem_filter.mp (hs' hq)).1
      exact ((Nat.coprime_primes (mem hp'.1).1 (mem hq').1).mpr
        (by rintro rfl; contradiction)).pow _ _
    rw [prod_insert hp]
    apply hc.mul_dvd_of_dvd_of_dvd _ (ih hs')
    have hpw := (point hij hj hbad hp'.1).2.2.2
    have hd : top n 8 p ∣ x-x%p := by
      rcases hx with rfl|rfl
      · exact hpw.1
      exact hpw.2
    rw [Nat.descFactorial_eq_prod_range]
    exact hd.trans (dvd_prod_of_mem (fun u => x-u) (mem_range.mpr hp'.2))

theorem axis_prefix {n j x r : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : (primes n).card = 12) (hx : x = j ∨ x = n-j) (hr : r ≤ 5) :
    ((primes n).filter (fun p => x%p < r)).card ≤ 2*r+1 := by
  by_contra! hc'
  obtain ⟨S,hs,hs'⟩ := exists_subset_card_eq (by omega :
    2*r+2 ≤ ((primes n).filter (fun p => x%p < r)).card)
  have hs0 : S ⊆ primes n := hs.trans (filter_subset _ _)
  have hrest : (primes n \ S).card = 2*(5-r) := by
    rw [card_sdiff_of_subset hs0, hc, hs']
    omega
  have hu := pair_cover hij hj hbad sdiff_subset hrest
  have hxpos : 0 < x.descFactorial r := Nat.descFactorial_pos.mpr (by omega)
  have hd := Nat.le_of_dvd hxpos (on_axis hij hj hbad hx hs)
  have hl : (∏ p ∈ S, top n 8 p) ≤ (16*n)^r :=
    (hd.trans (Nat.descFactorial_le_pow _ _)).trans (Nat.pow_le_pow_left (by omega) _)
  apply (high hij hj hbad).not_ge
  rw [← prod_sdiff hs0]
  exact (Nat.mul_le_mul hu hl).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hr])

theorem axis_sum {n j x : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : (primes n).card = 12) (hx : x = j ∨ x = n-j) :
    25 ≤ ∑ p ∈ primes n, x%p := by
  have h : (∑ p ∈ primes n, (5-x%p)) ≤ 35 := by
    have he (a : ℕ) : 5-a = ∑ i ∈ range 5, if a < i+1 then 1 else 0 := by
      simp only [sum_range_succ, sum_range_zero]
      split_ifs <;> omega
    simp_rw [he]
    rw [sum_comm]
    simp only [sum_boole, Nat.cast_id]
    apply le_trans _ (by decide +kernel : ∑ i ∈ range 5, (2*(i+1)+1) ≤ 35)
    exact sum_le_sum fun i hi => axis_prefix hij hj hbad hc hx (by have := mem_range.mp hi; omega)
  have hl : (∑ _p ∈ primes n, 5) ≤ (∑ p ∈ primes n, (5-x%p)) + ∑ p ∈ primes n, x%p := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun p _ => by omega
  rw [sum_const, hc, smul_eq_mul] at hl
  omega

end Erdos699.Peaks.Eight.PairMass
