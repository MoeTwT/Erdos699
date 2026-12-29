module

public import Erdos699.EightPairCover
public import Erdos699.EightLastPrimes

/-!
# Thirteen large primes when the sum of the four positions is at least seven

For twelve primes the two label sums would each be at least 25. In the
opposite direction, weighting a row t by 7−t shows that the sum of the
two label sums is at most 56 minus the sum of the four positions.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Slots Nine

set_option Elab.async false
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 1000000000

namespace PairMass

private theorem row_subset {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (ht : t < 8) :
    ((n-t).primeFactors.filter (fun p => 8 ≤ p)) ⊆ (primes n).filter (fun p => n%p = t) := by
  intro p hmem
  obtain ⟨hp,h8⟩ := mem_filter.mp hmem
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hp (by decide))
  have hr : n % p = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
  have hdiv : p ∣ n.choose 8 := by
    apply E699B3.dvd_choose_of_digit (e := 1) hp (by omega) (by decide)
    rwa [pow_one,hr,Nat.mod_eq_of_lt hp8]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,hdiv,Nat.choose_ne_zero (by omega)⟩,h8⟩,hr⟩

private def discount (t a : ℕ) : ℕ := if t = a then 7-t else 0

private theorem discount_total {a : ℕ} (ha : a ≤ 6) :
    ∑ t ∈ range 8, discount t a = 7-a := by
  simp [discount, show a < 8 by omega]

private theorem row_budget {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t ∈ range 8) :
    2*(7-t) ≤ (∑ _p ∈ (primes n).filter (fun p => n%p = t), (7-t)) +
      discount t (n%8) + discount t (n%27) + discount t (n%125) + discount t (n%343) := by
  have ht' := mem_range.mp ht
  have hh := card_le_card (row_subset hij hj ht')
  obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj hbad ht'
  have hl : 1 ≤ ((n-t).primeFactors.filter (fun p => 8 ≤ p)).card :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,h8⟩⟩
  rw [sum_const, smul_eq_mul]
  by_cases hf : t ∈ ({n%8,n%27,n%125,n%343} : Finset ℕ)
  · have h := Nat.mul_le_mul_right (7-t) (hl.trans hh)
    rw [one_mul] at h
    simp only [mem_insert, mem_singleton] at hf
    unfold discount
    rcases hf with h₁|h₁|h₁|h₁ <;> rw [ite_eq_left h₁] <;> omega
  · have h := Nat.mul_le_mul_right (7-t) ((unoccupied_two hij hj hbad ht' hf).trans_le hh)
    omega

theorem deficit {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    28 + (residues n 3).sum ≤ ∑ p ∈ primes n, (7-n%p) := by
  have hsm := CyclicEight.no_last_position (by decide : 7 ≤ 8) hij hj hbad le_rfl (by decide)
  change n%8 ≤ 6 ∧ n%27 ≤ 6 ∧ n%125 ≤ 6 ∧ n%343 ≤ 6 at hsm
  have hm : ∀ p ∈ primes n, n%p ∈ range 8 :=
    fun _ hp => mem_range.mpr (point hij hj hbad hp).1
  have hb := sum_le_sum (s:=range 8) fun t ht => row_budget hij hj hbad ht
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    discount_total hsm.1, discount_total hsm.2.1, discount_total hsm.2.2.1,
    discount_total hsm.2.2.2, sum_fiberwise_of_maps_to' hm (fun t => 7-t),
    show ∑ t ∈ range 8, 2*(7-t) = 56 by decide +kernel] at hb
  change 28 + (n%8+n%27+n%125+n%343) ≤ _
  omega

theorem twelve_sum_le {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : (primes n).card = 12) : (residues n 3).sum ≤ 6 := by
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
  omega

end PairMass

theorem thirteen_large_primes {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hs : 7 ≤ (residues n 3).sum) :
    13 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  have h := twelve_large_primes hij hj hbad
  by_contra! h'
  have ht := PairMass.twelve_sum_le hij hj hbad (by unfold PairMass.primes; omega)
  omega

theorem Ord5102.thirteen {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    13 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  thirteen_large_primes hij hj hbad (by rw [hr]; decide)

end Erdos699.Peaks.Eight
