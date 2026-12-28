module

public import Erdos699.EightStripped
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Counting distinct prime factors on any subset of the eight positions

After removing at most K copies of each small prime, a common remaining
prime below eight would force its (K+1)-st power to divide the difference
of the positions. For K at least two this is impossible. The supports are
therefore disjoint and their cardinalities add exactly.
-/

@[expose] public section
namespace Erdos699
open Finset

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace Peaks.Eight

theorem stripped_coprime {n t u K : ℕ} (hn : 8 ≤ n) (ht : t < 8) (hu : u < 8)
    (hne : t ≠ u) (hk : 2 ≤ K) :
    (stripped n t K).Coprime (stripped n u K) := by
  have short {q : ℕ} (h : q ∣ n-t) (h' : q ∣ n-u) : q < 8 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.le_of_dvd (by omega : 0 < (n-t)-(n-u)) (Nat.dvd_sub h h')
      omega
    · have := Nat.le_of_dvd (by omega : 0 < (n-u)-(n-t)) (Nat.dvd_sub h' h)
      omega
  apply Nat.coprime_of_dvd
  intro p hp h₁ h₂
  have hp8 := short (h₁.trans (stripped_dvd n t K)) (h₂.trans (stripped_dvd n u K))
  have hpow := short ((stripped_small (by omega : t < n) hp hp8).mp h₁)
    ((stripped_small (by omega : u < n) hp hp8).mp h₂)
  have hge : 8 ≤ p^(K+1) :=
    (Nat.pow_le_pow_left hp.two_le 3).trans (Nat.pow_le_pow_right hp.pos (by omega))
  exact hpow.not_ge hge

theorem stripped_support_sum {n K : ℕ} {S : Finset ℕ} (hn : 8 ≤ n)
    (hS : S ⊆ range 8) (hk : 2 ≤ K) :
    (∏ t ∈ S, stripped n t K).primeFactors.card =
      ∑ t ∈ S, (stripped n t K).primeFactors.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    have ht8 := mem_range.mp (hS (mem_insert_self t S))
    have hs : S ⊆ range 8 := fun _ hu => hS (mem_insert_of_mem hu)
    have hc : (stripped n t K).Coprime (∏ u ∈ S, stripped n u K) := by
      apply Nat.Coprime.prod_right
      intro u hu
      exact stripped_coprime hn ht8 (mem_range.mp (hs hu)) (by rintro rfl; contradiction) hk
    rw [prod_insert ht, hc.primeFactors_mul, card_union_of_disjoint hc.disjoint_primeFactors,
        sum_insert ht, ih hs]

theorem stripped_subset {n j K : ℕ} {S : Finset ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hS : S ⊆ range 8) (hk : 2 ≤ K) (hK : K < 1500000) :
    2*S.card ≤ (∏ t ∈ S, stripped n t K).primeFactors.card := by
  rw [stripped_support_sum (by omega) hS hk]
  calc
    2*S.card = ∑ _t ∈ S, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun _ ht => stripped_two hij hj hbad (mem_range.mp (hS ht)) hK

/-- Any common multiple of the selected terms, after allowing K copies of
each small prime, still needs two distinct primes per position. -/
theorem stripped_common_multiple {n j K m : ℕ} {S : Finset ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hS : S ⊆ range 8) (hK : K < 1500007) (hm : 0 < m)
    (hd : ∀ t ∈ S, n-t ∣ 210^K*m) :
    2*S.card ≤ m.primeFactors.card := by
  let L := max 2 K
  have hl : 2 ≤ L := le_max_left _ _
  have hlu : L < 1500007 := max_lt (by decide) hK
  let f := fun t => (stripped n t L).primeFactors
  have dis : (S : Set ℕ).PairwiseDisjoint f := by
    intro t ht u hu hne
    exact (stripped_coprime (by omega : 8 ≤ n) (mem_range.mp (hS ht))
      (mem_range.mp (hS hu)) hne hl).disjoint_primeFactors
  have sub : S.biUnion f ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨t,ht,hp⟩ := mem_biUnion.mp hp
    have ht8 := mem_range.mp (hS ht)
    have hdiv := (hd t ht).trans
      (Nat.mul_dvd_mul (pow_dvd_pow 210 (le_max_right 2 K)) (dvd_refl m))
    exact Nat.primeFactors_mono (stripped_dvd_of_dvd (by omega : t < n) hdiv) hm.ne' hp
  calc
    2*S.card = ∑ _t ∈ S, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ S, (f t).card :=
      sum_le_sum fun _ ht => stripped_two_extended hij hj hbad (mem_range.mp (hS ht)) hlu
    _ = (S.biUnion f).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card sub

/-- The factorial in the denominator costs at most seven copies of 210. -/
theorem stripped_choose_sixteen {n j K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hK : K < 1500000) :
    16 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card := by
  let m := n.choose 8 / Nat.gcd (n.choose 8) (210^K)
  have hn := Nat.choose_pos (by omega : 8 ≤ n)
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hn)
  have he : Nat.gcd (n.choose 8) (210^K) * m = n.choose 8 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hd : n.choose 8 ∣ 210^K*m :=
    he ▸ Nat.mul_dvd_mul (Nat.gcd_dvd_right (n.choose 8) (210^K)) (dvd_refl m)
  have hd' : n.descFactorial 8 ∣ 210^(7+K)*m := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, pow_add, Nat.mul_assoc]
    exact Nat.mul_dvd_mul (by decide : Nat.factorial 8 ∣ 210^7) hd
  have hs : ∀ t ∈ range 8, n-t ∣ 210^(7+K)*m := by
    intro t ht
    rw [Nat.descFactorial_eq_prod_range] at hd'
    exact (dvd_prod_of_mem (fun u => n-u) ht).trans hd'
  simpa only [card_range] using stripped_common_multiple hij hj hbad
    (S:=range 8) (by exact fun _ h => h) (by omega : 7+K < 1500007) hm hs

theorem sixteen_prime_factors {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    16 ≤ (n.choose 8).primeFactors.card := by
  simpa using stripped_choose_sixteen hij hj hbad (by decide : 0 < 1500000)

end Peaks.Eight

open Peaks.Eight

theorem stripped_subset_ge_seven {n i j K : ℕ} {S : Finset ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hS : S ⊆ range 8) (hk : 2 ≤ K) (hK : K < 1500000)
    (hf : (∏ t ∈ S, stripped n t K).primeFactors.card < 2*S.card) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (stripped_subset hij hj hbad hS hk hK)

theorem stripped_range_ge_seven {n i j K : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hk : 2 ≤ K) (hK : K < 1500000)
    (hf : (∏ t ∈ range 8, stripped n t K).primeFactors.card < 16) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  exact stripped_subset_ge_seven hi hij hj (S:=range 8) (by exact fun _ h => h) hk hK
    (by simpa only [card_range] using hf)

theorem stripped_choose_ge_seven {n i j K : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hK : K < 1500000)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card < 16) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (stripped_choose_sixteen hij hj hbad hK)

theorem fewer_than_sixteen_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hf : (n.choose 8).primeFactors.card < 16) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (sixteen_prime_factors hij hj hbad)

end Erdos699
