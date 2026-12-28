module

public import Erdos699.EightIntervalFactors
public import Erdos699.EightUnoccupied

/-!
# Two prime factors after removing bounded powers of 2, 3, 5 and 7

For each of the eight entries n-t, a failure requires a large prime.
At an unoccupied position there are two such primes. At an occupied
position one small prime occurs to such a high power that at least one
copy remains after removing the gcd with 210^K for K < 1500000.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Slots

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000000

def stripped (n t K : ℕ) := (n-t) / Nat.gcd (n-t) (210^K)

theorem stripped_dvd (n t K : ℕ) : stripped n t K ∣ n-t :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem stripped_pos {n t K : ℕ} (ht : t < n) : 0 < stripped n t K :=
  Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt ht) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt ht))

private theorem stripped_factorization {n t K : ℕ} (ht : t < n) (p : ℕ) :
    (stripped n t K).factorization p = (n-t).factorization p - K * (210:ℕ).factorization p := by
  rw [stripped, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd (Nat.sub_pos_of_lt ht).ne' (pow_ne_zero _ (by decide)),
    Finsupp.tsub_apply, Finsupp.inf_apply, Nat.factorization_pow, smul_apply, smul_eq_mul]
  omega

theorem stripped_small {n t K p : ℕ} (ht : t < n) (hp : p.Prime) (hp8 : p < 8) :
    p ∣ stripped n t K ↔ p^(K+1) ∣ n-t := by
  have hs : p ∣ 210 ∧ ¬p^2 ∣ 210 := by
    revert hp
    interval_cases p <;> decide
  have hu : (210:ℕ).factorization p = 1 := by
    have hl := (hp.dvd_iff_one_le_factorization (by decide : (210:ℕ) ≠ 0)).mp hs.1
    have hh := mt (hp.pow_dvd_iff_le_factorization (by decide : (210:ℕ) ≠ 0)).mpr hs.2
    omega
  rw [hp.dvd_iff_one_le_factorization (stripped_pos ht).ne',
    hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt ht).ne', stripped_factorization ht,
    hu, mul_one]
  omega

private theorem large_primes {n t K : ℕ} (ht : t < n) :
    ((n-t).primeFactors.filter fun p => 8 ≤ p) ⊆ (stripped n t K).primeFactors := by
  intro p hp
  obtain ⟨hp, hp8⟩ := mem_filter.mp hp
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  have hnd : ¬p ∣ 210 := by
    intro h
    rw [show 210 = 2*3*5*7 by decide, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at h
    rcases h with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, (stripped_pos ht).ne'⟩
  rw [hp.dvd_iff_one_le_factorization (stripped_pos ht).ne', stripped_factorization ht,
    Nat.factorization_eq_zero_of_not_dvd hnd, mul_zero, Nat.sub_zero]
  exact (hp.dvd_iff_one_le_factorization hn).mp hd

private theorem occupied_power {n j p K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) (hK : K < 1500007) : p^(K+1) ∣ n - n % p^3 := by
  obtain ⟨s,hs,hd⟩ := locate (by decide : 1 ≤ 8) n p
  have hpr := (mem_filter.mp hp).2
  have h8 : p ≤ 2^3 := (mem_range.mp (mem_filter.mp hp).1).le
  have hh : 4500021 ≤ 100*threshold p := by
    rcases four_cases hp with rfl|rfl|rfl|rfl <;> decide
  have bound (r : ℕ) (hr : r ≤ 1500007) : p^r ≤ 2^(100*threshold p) :=
    (Nat.pow_le_pow_left h8 r).trans ((pow_mul 2 3 r).symm.le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [stable_residue hij hj hbad hp hs hd (Nat.pow_le_pow_left hpr.two_le 3)
    (bound 3 (by decide))]
  exact (pow_dvd_pow p ((Nat.pow_le_pow_iff_right hpr.one_lt).mp
    ((bound (K+1) hK).trans (top_lower hij hj hbad hp).le))).trans hd

/-- The extra seven copies cover the full power of 2 in 8!. -/
theorem stripped_two_extended {n j t K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hK : K < 1500007) :
    2 ≤ (stripped n t K).primeFactors.card := by
  have htn : t < n := by omega
  by_cases hf : t ∈ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ)
  · obtain ⟨p,hp,he⟩ : ∃ p ∈ indices 8, t = n % p^3 := by
      simp only [mem_insert,mem_singleton] at hf
      rcases hf with h|h|h|h
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
      · exact ⟨5, by decide, h⟩
      · exact ⟨7, by decide, h⟩
    have hp8 : p < 8 := mem_range.mp (mem_filter.mp hp).1
    have hpr := (mem_filter.mp hp).2
    have hd : p ∣ stripped n t K := (stripped_small htn hpr hp8).mpr
      (he.symm ▸ occupied_power hij hj hbad hp hK)
    obtain ⟨q,hq,hq8,hqd⟩ := interval_prime hij hj hbad ht
    exact one_lt_card.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hpr,hd,(stripped_pos htn).ne'⟩,
      q, large_primes htn (mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hq,hqd,(Nat.sub_pos_of_lt htn).ne'⟩,hq8⟩), by omega⟩
  · exact (unoccupied_two hij hj hbad ht hf).trans_le (card_le_card (large_primes htn))

theorem stripped_two {n j t K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hK : K < 1500000) :
    2 ≤ (stripped n t K).primeFactors.card :=
  stripped_two_extended hij hj hbad ht (by omega)

theorem stripped_dvd_of_dvd {n t K u : ℕ} (ht : t < n) (hd : n-t ∣ 210^K*u) :
    stripped n t K ∣ u := by
  have hg := Nat.gcd_pos_of_pos_left (210^K) (Nat.sub_pos_of_lt ht)
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact hd

end Erdos699.Peaks.Eight

namespace Erdos699
open Peaks.Eight

theorem stripped_few_ge_seven {n i j t K : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (ht : t < 8) (hK : K < 1500000) (hc : (stripped n t K).primeFactors.card ≤ 1) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  exact (stripped_two hij hj h ht hK).not_gt (Nat.lt_succ_of_le hc)

theorem stripped_power_of_dvd {n i j t K p e : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (ht : t < 8) (hK : K < 1500000) (hp : p.Prime) (hd : n-t ∣ 210^K*p^e) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  apply stripped_few_ge_seven hi hij hj ht hK
  refine (Finset.card_le_card (t := {p}) ?_).trans (by simp)
  intro q hq
  obtain ⟨hq,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  rw [Finset.mem_singleton]
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (hqd.trans (stripped_dvd_of_dvd (by omega) hd)))

set_option exponentiation.threshold 2000000 in
theorem stripped_prime_power_ge_seven {n i j t p e : ℕ} (hi : 7 ≤ i) (hij : i < j)
    (hj : j ≤ n/2) (ht : t < 8) (hp : p.Prime) (hd : n-t ∣ 210^1499999*p^e) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) :=
  stripped_power_of_dvd hi hij hj ht (by decide : 1499999 < 1500000) hp hd

end Erdos699
