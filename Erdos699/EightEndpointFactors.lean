module

public import Erdos699.EightPrimeIndex
public import Erdos699.EightIntervalFactors

/-!
# Both endpoints must have distinct large prime factors

One prime is shared with n. A second one at each endpoint divides one
of n-1 through n-7, so cannot divide n. The latter two primes must
also be different. These statements have no restriction on n modulo 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

theorem endpoint_other_prime {n j x : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hx : x = j ∨ x = n-j) :
    ∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ x ∧ ¬q ∣ n := by
  obtain ⟨q,s,hq,h8,hd,hs,hs',hqs⟩ := endpoint_shift_prime hij hj hbad hx
  refine ⟨q,hq,h8,hd,fun h => ?_⟩
  have he : q ∣ s := by
    simpa only [Nat.sub_sub_self (by omega : s ≤ n)] using Nat.dvd_sub h hqs
  have := Nat.le_of_dvd hs he
  omega

/-- All three pieces after removing the common factor have a large prime. -/
theorem reduced_pair_primes {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    let g := Nat.gcd n j
    (∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ g) ∧
    (∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ j/g ∧ ¬q ∣ n) ∧
    (∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ (n-j)/g ∧ ¬r ∣ n) := by
  obtain ⟨p,hp,h8,hn,hj',_⟩ := shared_large_prime hij hj hbad
  have clear_factor (x : ℕ) (hx : x = j ∨ x = n-j) (hd : Nat.gcd n j ∣ x) :
      ∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ x / Nat.gcd n j ∧ ¬ q ∣ n := by
    obtain ⟨q,hq,h8q,hxq,hqn⟩ := endpoint_other_prime hij hj hbad hx
    have hmul : q ∣ x / Nat.gcd n j * Nat.gcd n j := by rwa [Nat.div_mul_cancel hd]
    exact ⟨q,hq,h8q,(hq.dvd_mul.mp hmul).resolve_right
      (fun h => hqn (h.trans (Nat.gcd_dvd_left _ _))),hqn⟩
  exact ⟨⟨p,hp,h8,Nat.dvd_gcd hn hj'⟩, clear_factor j (.inl rfl) (Nat.gcd_dvd_right _ _),
    clear_factor (n-j) (.inr rfl) (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))⟩

theorem endpoint_two_primes {n j x : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hx : x = j ∨ x = n-j) : 1 < (x.primeFactors.filter fun p => 8 ≤ p).card := by
  obtain ⟨p,hp,h8,hn,ha,hb⟩ := shared_large_prime hij hj hbad
  obtain ⟨q,hq,h8q,hxq,hqn⟩ := endpoint_other_prime hij hj hbad hx
  have hd : p ∣ x := by rcases hx with rfl|rfl <;> assumption
  have h0 : x ≠ 0 := by omega
  by_contra! h
  have he := Finset.card_le_one.mp h p
    (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,h0⟩,h8⟩) q
    (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hxq,h0⟩,h8q⟩)
  exact hqn (he ▸ hn)

end Erdos699.Peaks.Eight

namespace Erdos699
open Peaks.Eight

theorem sparse_endpoint_ge_seven {n i j x : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2) (hx : x = j ∨ x = n-j)
    (hs : (x.primeFactors.filter fun p => 8 ≤ p).card ≤ 1) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  exact (endpoint_two_primes hij hj h hx).not_ge hs

/-- The prime-power case holds for every row, including rows prime to seven. -/
theorem prime_power_endpoint_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hh : IsPrimePow j ∨ IsPrimePow (n-j)) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have sparse (x : ℕ) (h : IsPrimePow x) :
      (x.primeFactors.filter fun p => 8 ≤ p).card ≤ 1 := by
    obtain ⟨r,k,hr,_,rfl⟩ := (isPrimePow_nat_iff x).mp h
    have base (p : ℕ) (hp : p ∈ (r^k : ℕ).primeFactors) : p = r := by
      obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
      exact (Nat.prime_dvd_prime_iff_eq h₁ hr).mp (h₁.dvd_of_dvd_pow h₂)
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact (base a (Finset.mem_filter.mp ha).1).trans (base b (Finset.mem_filter.mp hb).1).symm
  exact hh.elim (fun h => sparse_endpoint_ge_seven hi hij hj (.inl rfl) (sparse j h))
    (fun h => sparse_endpoint_ge_seven hi hij hj (.inr rfl) (sparse (n-j) h))

end Erdos699
