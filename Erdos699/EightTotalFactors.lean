module

public import Erdos699.EightAllFifteen
public import Erdos699.EightStripped
import all Erdos699.EightStripped
import all Erdos699.EightEarlyPositions

/-!
# Counting all prime divisors after removing powers of 210

The four small-prime lower bounds already hold for the gcd of the two
binomial coefficients. At each of these primes at least one copy survives
removing the gcd with 210^K for K ≤ 1963023. This range follows from
a 643rd-power comparison, with the tightest test at 5.
-/

@[expose] public section
namespace Erdos699
open Finset
namespace Peaks.Eight
open Slots

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

private theorem small_comparison :
    ∀ p ∈ indices 8, p^643 ≤ 2^((100*threshold p*643)/1963023) := by
  decide +kernel

private theorem power_comparison {p K : ℕ} (hp : p ∈ indices 8) (hK : K ≤ 1963023) :
    p^K ≤ 2^(100*threshold p) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 643 ≠ 0)).mp
  have hh := Nat.pow_le_pow_left (small_comparison p hp) K
  rw [← pow_mul, Nat.mul_comm 643 K, ← pow_mul] at hh
  rw [← pow_mul, ← pow_mul]
  exact hh.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left _ hK).trans (Nat.div_mul_le_self _ _)))

theorem small_power_in_gcd {n j p K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) (hK : K ≤ 1963023) :
    p^(K+1) ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  have he : 2^(100*threshold p) <
      p^(Nat.gcd (n.choose 8) (n.choose j)).factorization p := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 1000000 ≠ 0)).mp
    rw [scale_peak]
    exact (Nat.pow_le_pow_left (large hij hj hbad) _).trans_lt (force_part hij hj hbad hp)
  have hlt := (Nat.pow_lt_pow_iff_right (mem_filter.mp hp).2.one_lt).mp
    ((power_comparison hp hK).trans_lt he)
  exact (pow_dvd_pow p hlt).trans (Nat.ordProj_dvd _ _)

/-- The exact support after stripping, for any number carrying all four powers. -/
theorem stripped_support {m K : ℕ} (hm : 0 < m)
    (hd : ∀ p ∈ indices 8, p^(K+1) ∣ m) :
    (m / Nat.gcd m (210^K)).primeFactors =
      (m.primeFactors.filter fun p => 8 ≤ p) ∪ indices 8 := by
  change (stripped m 0 K).primeFactors = _
  apply Subset.antisymm
  · intro p hp
    have hm' : p ∈ m.primeFactors :=
      Nat.primeFactors_mono (stripped_dvd m 0 K) hm.ne' hp
    rcases le_or_gt 8 p with h8|h8
    · exact mem_union_left _ (mem_filter.mpr ⟨hm',h8⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr h8,Nat.prime_of_mem_primeFactors hp⟩)
  apply union_subset (large_primes hm)
  intro p hp
  have hpr := (mem_filter.mp hp).2
  exact Nat.mem_primeFactors.mpr ⟨hpr,
    (stripped_small hm hpr (mem_range.mp (mem_filter.mp hp).1)).mpr (hd p hp),
    (stripped_pos hm).ne'⟩

theorem stripped_choose_count {n j K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hK : K ≤ 1963023) :
    (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card =
      ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card + 4 := by
  have hd (p : ℕ) (hp : p ∈ indices 8) : p^(K+1) ∣ n.choose 8 :=
    (small_power_in_gcd hij hj hbad hp hK).trans (Nat.gcd_dvd_left _ _)
  have hs : Disjoint ((n.choose 8).primeFactors.filter fun p => 8 ≤ p) (indices 8) := by
    refine disjoint_left.mpr fun p hq hp => ?_
    exact (mem_filter.mp hq).2.not_gt (mem_range.mp (mem_filter.mp hp).1)
  rw [stripped_support (Nat.choose_pos (by omega)) hd,card_union_of_disjoint hs,
    show (indices 8).card = 4 by decide +kernel]

theorem stripped_choose_add_four {n j K k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hK : K ≤ 1963023)
    (hk : k ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card) :
    k+4 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card := by
  rw [stripped_choose_count hij hj hbad hK]
  exact Nat.add_le_add_right hk _

theorem choose_add_four {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hk : k ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card) :
    k+4 ≤ (n.choose 8).primeFactors.card := by
  simpa using stripped_choose_add_four hij hj hbad (by decide : 0 ≤ 1963023) hk

theorem stripped_choose_nineteen {n j K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hK : K ≤ 1963023) :
    19 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card :=
  stripped_choose_add_four hij hj hbad hK (fifteen_unconditional hij hj hbad)

theorem nineteen_prime_factors {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    19 ≤ (n.choose 8).primeFactors.card :=
  choose_add_four hij hj hbad (fifteen_unconditional hij hj hbad)

/-- The same bound applies to any common multiple of the eight stripped entries. -/
theorem stripped_multiple_add_four {n j K k m : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hK : K ≤ 1963023)
    (hk : k ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card)
    (hm : 0 < m) (hd : ∀ t < 8, n-t ∣ 210^K*m) : k+4 ≤ m.primeFactors.card := by
  have he : n.choose 8 ∣ 210^K*m := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp hpe
    have hl := ((hp.pow_dvd_iff_le_factorization
      (Nat.choose_ne_zero (by omega : 8 ≤ n))).mp hpe).trans (short_valuation (by omega) hp)
    obtain ⟨t,ht,hpt⟩ := locate (by decide : 1 ≤ 8) n p
    exact (pow_dvd_pow p hl).trans (hpt.trans (hd t ht))
  have hn := Nat.choose_pos (by omega : 8 ≤ n)
  have hv : stripped (n.choose 8) 0 K ∣ m := stripped_dvd_of_dvd hn he
  exact (stripped_choose_add_four hij hj hbad hK hk).trans
    (card_le_card (Nat.primeFactors_mono hv hm.ne'))

theorem stripped_range_nineteen {n j K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hK : K ≤ 1963023) :
    19 ≤ (∏ t ∈ range 8, stripped n t K).primeFactors.card := by
  refine stripped_multiple_add_four hij hj hbad hK (fifteen_unconditional hij hj hbad) ?_ ?_
  · exact prod_pos fun t ht => stripped_pos (by have := mem_range.mp ht; omega)
  intro t ht
  have he : Nat.gcd (n-t) (210^K) * stripped n t K = n-t :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  exact he ▸ Nat.mul_dvd_mul (Nat.gcd_dvd_right (n-t) (210^K))
    (dvd_prod_of_mem (fun u => stripped n u K) (mem_range.mpr ht))

end Peaks.Eight

open Peaks.Eight

theorem stripped_choose_nineteen_ge_seven {n i j K : ℕ} (hi : 7 ≤ i) (hij : i < j)
    (hj : j ≤ n/2) (hK : K ≤ 1963023)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card < 19) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (stripped_choose_nineteen hij hj hbad hK)

theorem fewer_than_nineteen_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j)
    (hj : j ≤ n/2) (hf : (n.choose 8).primeFactors.card < 19) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (nineteen_prime_factors hij hj hbad)

end Erdos699
