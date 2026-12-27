module

public import Erdos699.EightOffsetWheel
public import Erdos699.EightNearPower
public import Erdos699.EightUniform

/-!
# Every term in a bad eighth-column interval has a prime factor above seven

A smooth term would have one large prime power and a bounded cofactor,
or two competing small prime powers in the middle of 2110. The character
test rules out the latter. In the former case a neighboring term would
have too small a valuation. The eight resulting primes are distinct
because their residues recover the eight positions.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

theorem interval_prime {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) : ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ n-t := by
  by_contra h
  have hs (q : ℕ) (hq : q.Prime) (hd : q ∣ n-t) : q < 8 :=
    lt_of_not_ge fun h8 => h ⟨q,hq,h8,hd⟩
  obtain ⟨p,hp,q,hq,c,d,u,hne,hc,hu,he,hgap⟩ := offset_pattern hij hj hbad ht hs
  obtain ⟨hs7,hd⟩ := stable_small hij hj hbad hq
  have hpp := (Finset.mem_filter.mp hp).2
  have hqp := (Finset.mem_filter.mp hq).2
  have hp7 : p ≤ 7 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hq7 : q ≤ 7 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
  have hv : top n 8 q ^ 25 ≤ n := near_power_bound (B:=depth n 8 q)
    (large hij hj hbad) hpp hp7 hqp hq7 hne he (by omega) hs7 hc hu hgap hd
  have hforce : n^threshold q < (top n 8 q)^1000000 :=
    (force_part hij hj hbad hq).trans_le (Nat.pow_le_pow_left
      (part_le (j:=j) (by omega : 8 < n) hqp) _)
  have hmin : 40000 ≤ threshold q := by
    rcases four_cases hq with rfl|rfl|rfl|rfl <;> decide
  have hl := Nat.pow_le_pow_left hv 40000
  rw [← pow_mul,show 25 * 40000 = 1000000 by decide] at hl
  exact hforce.not_ge (hl.trans (Nat.pow_le_pow_right (by omega) hmin))

theorem interval_support {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ n-t ∧ n % p = t ∧
      p ∣ n.choose 8 ∧ ¬p ∣ n.choose j ∧ j % p ≤ t := by
  obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj hbad ht
  have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hp (by decide))
  have hr : n % p = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
  have h₁ : p ∣ n.choose 8 := by
    apply E699B3.dvd_choose_of_digit (e:=1) hp (by omega) (by decide)
    rwa [pow_one,hr,Nat.mod_eq_of_lt hp8]
  have h₂ : ¬p ∣ n.choose j := fun h => hbad ⟨p,hp,h8,Nat.dvd_gcd h₁ h⟩
  refine ⟨p,hp,h8,hd,hr,h₁,h₂,?_⟩
  apply le_of_not_gt
  intro h
  exact h₂ (E699B3.dvd_choose_of_digit (e:=1) hp (by omega) (by decide) (by rwa [pow_one,hr]))

theorem eight_large_primes {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    8 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  have he : ∀ t ∈ Finset.range 8, ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ n-t ∧ n % p = t ∧
      p ∣ n.choose 8 ∧ ¬p ∣ n.choose j ∧ j % p ≤ t :=
    fun _ ht => interval_support hij hj hbad (Finset.mem_range.mp ht)
  choose! f hf using he
  apply le_trans (Finset.card_range 8).symm.le
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    obtain ⟨hp,h8,_,_,hd,_⟩ := hf t ht
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,hd,Nat.choose_ne_zero (by omega)⟩,h8⟩
  intro u hu v hv heq
  have h₁ := (hf u hu).2.2.2.1
  have h₂ := (hf v hv).2.2.2.1
  rw [heq] at h₁
  exact h₁.symm.trans h₂

end Erdos699.Peaks.Eight

namespace Erdos699
open Peaks.Eight

theorem smooth_interval_ge_seven {n i j t : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (ht : t < 8) (hs : ∀ p : ℕ, p.Prime → p ∣ n-t → p < 8) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj h ht
  exact (hs p hp hd).not_ge h8

theorem few_large_primes_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card < 8) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  exact hc.not_ge (eight_large_primes hij hj h)

end Erdos699
