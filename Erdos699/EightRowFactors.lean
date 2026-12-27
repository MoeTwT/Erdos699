module

public import Erdos699.EightRowWheel
public import Erdos699.EightRowLTE
public import Erdos699.EightRowSmooth
public import Erdos699.EightRowShift
public import Erdos699.EightUniform

/-!
# Large prime divisors forced in the row and the two lower indices

The 79 residue classes constrain a hypothetical smooth row to c*p^d, with
c its residue modulo eight. The valuation of n-c is then too small.
If seven divides n, the preceding row supplies a different large prime
in each of the two lower indices j and n-j.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

theorem row_prime {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ n := by
  by_contra h
  have hs (q : ℕ) (hq : q.Prime) (hd : q ∣ n) : q < 8 :=
    lt_of_not_ge fun h8 => h ⟨q,hq,h8,hd⟩
  obtain ⟨p,hp,hd,ho,hr⟩ := row_wheel hij hj hbad
  obtain ⟨e,he⟩ := row_smooth_form (by omega : 0 < n) hp hs hd ho
  obtain ⟨hp2,hc⟩ := hr e he
  rw [hc] at he
  have hc0 : 0 < n % 8 := by
    by_contra! h0
    rw [show n % 8 = 0 by omega, zero_mul] at he
    omega
  have hn := large hij hj hbad
  obtain ⟨t,ht,htd⟩ := locate (by decide : 1 ≤ 8) n 2
  have hm : n % 8 = t := stable_residue (r:=3) hij hj hbad (by decide) ht htd
    le_rfl (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : top n 8 2 ^ 16 ≤ n := by
    have hv : 2 ^ depth n 8 2 ∣ n % 8 * p^(3+e) - n % 8 := by
      rw [← he, hm]
      exact htd
    exact (row_lte_bound (by omega : p = 3 ∨ p = 5 ∨ p = 7) hc0 (by omega)
      (hn.trans_eq he) hv).trans_eq he.symm
  clear hn
  have hl : n^98580 < (top n 8 2)^1000000 :=
    (force_part (b:=2) hij hj hbad (by decide)).trans_le (Nat.pow_le_pow_left
      (part_le (j:=j) (by omega : 8 < n) (by decide : Nat.Prime 2)) _)
  have hu := Nat.pow_le_pow_left hb 62500
  rw [← pow_mul, show 16 * 62500 = 1000000 by decide] at hu
  exact hl.not_ge (hu.trans (Nat.pow_le_pow_right (by omega) (by decide)))

/-- Each large prime of the row divides both lower indices. -/
theorem row_prime_divides {n j p : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (h8 : 8 ≤ p) (hn : p ∣ n) : p ∣ j ∧ p ∣ n-j := by
  have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hp (by decide))
  have hjp : p ∣ j := by
    by_contra h
    apply hbad
    refine ⟨p,hp,h8,Nat.dvd_gcd
      (E699B3.dvd_choose_of_digit (e:=1) hp (by omega) (by decide) ?_)
      (E699B3.dvd_choose_of_digit (e:=1) hp (by omega) (by decide) ?_)⟩
    · rw [pow_one,Nat.mod_eq_zero_of_dvd hn,Nat.mod_eq_of_lt hp8]
      decide
    · rw [pow_one,Nat.mod_eq_zero_of_dvd hn]
      exact Nat.pos_of_ne_zero fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  exact ⟨hjp,Nat.dvd_sub hn hjp⟩

theorem shared_large_prime {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ n ∧ p ∣ j ∧ p ∣ n-j := by
  obtain ⟨p,hp,h8,hn⟩ := row_prime hij hj hbad
  exact ⟨p,hp,h8,hn,row_prime_divides hij hj hbad hp h8 hn⟩

theorem off_row_primes {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h7 : 7 ∣ n) :
    (∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ j ∧ ¬ p ∣ n) ∧
    (∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ n-j ∧ ¬ q ∣ n) := by
  apply row_shift_primes hij hj hbad
  have hr := (row_mod49 hij hj hbad).1
  have hd : 7 ∣ n % 49 := (Nat.dvd_mod_iff (by decide : 7 ∣ 49)).mpr h7
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem two_primes {m n p : ℕ} (hp : p.Prime) (hn : p ∣ n) (hm : p ∣ m)
    (hq : ∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ m ∧ ¬ q ∣ n) : ¬IsPrimePow m := by
  obtain ⟨q,hq,_,hqm,hqn⟩ := hq
  intro h
  obtain ⟨r,k,hr,_,he⟩ := (isPrimePow_nat_iff m).mp h
  subst m
  have hp' := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hm)
  have hq' := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqm)
  exact hqn (by rwa [hq',← hp'])

theorem neither_prime_power {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h7 : 7 ∣ n) : ¬IsPrimePow j ∧ ¬IsPrimePow (n-j) := by
  obtain ⟨p,hp,_,hn,hpj,hpk⟩ := shared_large_prime hij hj hbad
  obtain ⟨hj',hk'⟩ := off_row_primes hij hj hbad h7
  exact ⟨two_primes hp hn hpj hj',two_primes hp hn hpk hk'⟩

/-- With a prime power at one endpoint, only 56 of the 79 classes remain. -/
def primePowerPlacements := concentrated.filter fun w => decide (w.d ≠ 0)

set_option maxRecDepth 60000 in
theorem primePowerPlacements_length : primePowerPlacements.length = 56 := by
  decide +kernel

theorem prime_power_placement {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hh : IsPrimePow j ∨ IsPrimePow (n-j)) :
    residues n 3 ∈ primePowerPlacements := by
  refine List.mem_filter.mpr ⟨residues_mem hij hj hbad le_rfl (by decide),decide_eq_true ?_⟩
  intro hr
  have h7 : 7 ∣ n := dvd_trans (by decide : 7 ∣ 7^3) (Nat.dvd_of_mod_eq_zero hr)
  obtain ⟨h₁,h₂⟩ := neither_prime_power hij hj hbad h7
  exact hh.elim h₁ h₂

end Erdos699.Peaks.Eight

namespace Erdos699
open Peaks.Eight

theorem smooth_gcd_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd n j → p < 8) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  obtain ⟨p,hp,h8,hn,hj',_⟩ := shared_large_prime hij hj h
  exact (hs p hp (Nat.dvd_gcd hn hj')).not_ge h8

theorem coprime_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n.Coprime j) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  apply smooth_gcd_ge_seven hi hij hj
  intro p hp hd
  rw [hc.gcd_eq_one] at hd
  exact absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one

theorem prime_power_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (h7 : 7 ∣ n) (hh : IsPrimePow j ∨ IsPrimePow (n-j)) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  obtain ⟨h₁,h₂⟩ := neither_prime_power hij hj h h7
  exact hh.elim h₁ h₂

theorem prime_power_count_ge_seven {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      (IsPrimePow j ∨ IsPrimePow (n-j)) ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 317520 := by
  have hbound : s.card ≤ 7 * (primePowerPlacements.length * (9 * (9 * 10))) := by
    apply count_with_cover
    · intro n hn
      obtain ⟨i,j,hi,hij,hj,_,h⟩ := hbad n hn
      obtain rfl := failure_ge_seven hi hij hj h
      have hu := paired_profile_mem (paired_bounds hij hj h)
      simp only [Finset.mem_product, Finset.mem_range] at hu
      exact hu.2.2
    · intro n hn
      obtain ⟨i,j,hi,hij,hj,hh,h⟩ := hbad n hn
      obtain rfl := failure_ge_seven hi hij hj h
      exact prime_power_placement hij hj h hh
    · intro n hn
      obtain ⟨i,j,hi,hij,hj,_,h⟩ := hbad n hn
      obtain rfl := failure_ge_seven hi hij hj h
      exact ⟨j,hij,hj,h⟩
  rw [primePowerPlacements_length] at hbound
  exact hbound

end Erdos699
