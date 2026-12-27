module

public import Erdos699.EightEndpointFactors
public import Erdos699.EightFarShift

/-!
# At least four distinct large primes in the product of the endpoints

In the repeated placement, the offsets 0 and 1 each supply a prime.
The two primes coming from offsets 3 to 7 are distinct because they
divide opposite endpoints and neither divides their sum.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

private theorem separated {n p a b : ℕ} (hn : 8 ≤ n)
    (hp : 8 ≤ p) (ha : a < b) (hb : b < 8) (ha' : p ∣ n-a) (hb' : p ∣ n-b) : False := by
  have hd : p ∣ b-a := by
    rw [show b-a = n-a-(n-b) by omega]
    exact Nat.dvd_sub ha' hb'
  have := Nat.le_of_dvd (by omega : 0 < b-a) hd
  omega

theorem repeated_four_primes {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) :
    (2 < (j.primeFactors.filter fun p => 8 ≤ p).card ∨
     2 < ((n-j).primeFactors.filter fun p => 8 ≤ p).card) ∧
    3 < ((j*(n-j)).primeFactors.filter fun p => 8 ≤ p).card := by
  have hn : 8 ≤ n := by omega
  obtain ⟨p,hp,hp8,hpn,hpj,hpk⟩ := shared_large_prime hij hj hbad
  obtain ⟨q,hq,hq8,hqn⟩ := interval_prime hij hj hbad (by decide : 1 < 8)
  obtain ⟨a,s,ha,ha8,haj,hs,hs',has⟩ := repeated_far_prime hij hj hbad hr (.inl rfl)
  obtain ⟨b,t,hb,hb8,hbk,ht,ht',hbt⟩ := repeated_far_prime hij hj hbad hr (.inr rfl)
  have hq11 : 11 ≤ q := by
    by_contra! h
    interval_cases q <;> exact absurd hq (by decide)
  have hqx : q ∣ j ∨ q ∣ n-j := by
    simpa only [pow_one] using
      (mid_power_index hij hj hbad hq hq11 (by decide : 0 < 1) (by rwa [pow_one])).imp
        And.left And.left
  have hpq : p ≠ q := by
    rintro rfl
    exact separated (a:=0) hn hp8 (by decide) (by decide) hpn hqn
  have hpa : p ≠ a := by
    rintro rfl
    exact separated (a:=0) hn hp8 (by omega) hs' hpn has
  have hpb : p ≠ b := by
    rintro rfl
    exact separated (a:=0) hn hp8 (by omega) ht' hpn hbt
  have hqa : q ≠ a := by
    rintro rfl
    exact separated hn hq8 (by omega) hs' hqn has
  have hqb : q ≠ b := by
    rintro rfl
    exact separated hn hq8 (by omega) ht' hqn hbt
  have hab : a ≠ b := by
    rintro rfl
    have hd := Nat.dvd_add haj hbk
    rw [Nat.add_sub_of_le (by omega : j ≤ n)] at hd
    exact separated (a:=0) hn ha8 (by omega) hs' hd has
  have mem {x r : ℕ} (hx : x ≠ 0) (hr : r.Prime) (h8 : 8 ≤ r) (hd : r ∣ x) :
      r ∈ x.primeFactors.filter (fun z => 8 ≤ z) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,hx⟩,h8⟩
  have hj0 : j ≠ 0 := by omega
  have hk0 : n-j ≠ 0 := by omega
  have hx := mul_ne_zero hj0 hk0
  constructor
  · rcases hqx with h|h
    · exact .inl (Finset.two_lt_card_iff.mpr ⟨p,q,a,mem hj0 hp hp8 hpj,
        mem hj0 hq hq8 h,mem hj0 ha ha8 haj,hpq,hpa,hqa⟩)
    · exact .inr (Finset.two_lt_card_iff.mpr ⟨p,q,b,mem hk0 hp hp8 hpk,
        mem hk0 hq hq8 h,mem hk0 hb hb8 hbk,hpq,hpb,hqb⟩)
  · exact Finset.three_lt_card_iff.mpr ⟨p,q,a,b,mem hx hp hp8 (dvd_mul_of_dvd_left hpj _),
      mem hx hq hq8 (hq.dvd_mul.mpr hqx),mem hx ha ha8 (dvd_mul_of_dvd_left haj _),
      mem hx hb hb8 (dvd_mul_of_dvd_right hbk _),hpq,hpa,hpb,hqa,hqb,hab⟩

end Erdos699.Peaks.Eight

namespace Erdos699
open Peaks.Eight

theorem few_product_primes_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : hasCollision (residues n 3))
    (hs : ((j*(n-j)).primeFactors.filter fun p => 8 ≤ p).card ≤ 3 ∨
      (j.primeFactors.filter fun p => 8 ≤ p).card ≤ 2 ∧
      ((n-j).primeFactors.filter fun p => 8 ≤ p).card ≤ 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  obtain ⟨he,hp⟩ := repeated_four_primes hij hj h hr
  exact hs.elim hp.not_ge fun h' => he.elim (fun h => h.not_ge h'.1) (fun h => h.not_ge h'.2)

end Erdos699
