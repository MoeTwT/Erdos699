module

public import Erdos699.EightSoloPrimeTests
public import Erdos699.EightSoloNoQuartic

/-!
# Prime support bounds from the strong marks

Each distinct point gives a separate prime at least eight. Every such prime
divides the binomial coefficients at both endpoints. Four further primes
survive removing the common part with 210^K for all K through 92899998,
even if the stripping is done separately on each of the eight entries.
-/

@[expose] public section
namespace Erdos699
open Finset Peaks Peaks.Eight CyclicEight

namespace Peaks.Eight.Solo
open ShortSpan Quartic025 Slots

set_option Elab.async false
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1000000000

variable {n j a b K m : ℕ}

theorem strong_le_marks (n j : ℕ) : strongCount n j ≤ markCount n j :=
  sum_le_sum fun _ _ => card_filter_le _ _

theorem strong_le_primes (hij : 8 < j) (hj : j ≤ n/2) :
    strongCount n j ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  (strong_le_marks n j).trans (markCount_le hij hj)

theorem strong_le_endpoints (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    strongCount n j ≤ ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter
      fun p => 8 ≤ p).card := by
  refine (strong_le_primes hij hj).trans (card_le_card ?_)
  intro p hm
  obtain ⟨hp,h8⟩ := mem_filter.mp hm
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hs (x : ℕ) (hx : 8 ≤ x) (he : n.choose x = n.choose j) : p ∣ x.choose 8 := by
    have h : p ∣ n.choose x * x.choose 8 := by
      rw [Nat.choose_mul hx]
      exact dvd_mul_of_dvd_left hd _
    apply (hp.dvd_mul.mp h).resolve_left
    rw [he]
    exact fun h => hbad ⟨p,hp,h8,Nat.dvd_gcd hd h⟩
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,
    Nat.dvd_gcd (hs j hij.le rfl) (hs (n-j) (by omega) (Nat.choose_symm (by omega))),
    (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hij.le)).ne'⟩,h8⟩

theorem strong_add_four_stripped (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hK : K ≤ 92899998) :
    strongCount n j + 4 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card := by
  have hs : Disjoint ((n.choose 8).primeFactors.filter fun p => 8 ≤ p) (indices 8) := by
    refine disjoint_left.mpr fun p hq hp => ?_
    exact (mem_filter.mp hq).2.not_gt (mem_range.mp (mem_filter.mp hp).1)
  rw [stripped_support (Nat.choose_pos (by omega)) (powers_survive hij hj hbad hr hK),
    card_union_of_disjoint hs,show (indices 8).card = 4 by decide +kernel]
  exact Nat.add_le_add_right (strong_le_primes hij hj) 4

theorem strong_add_four_multiple (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hK : K ≤ 92899998)
    (hm : 0 < m) (hd : ∀ t < 8, n-t ∣ 210^K*m) :
    strongCount n j + 4 ≤ m.primeFactors.card := by
  have he : n.choose 8 ∣ 210^K*m := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp hpe
    have hl := ((hp.pow_dvd_iff_le_factorization
      (Nat.choose_ne_zero (by omega : 8 ≤ n))).mp hpe).trans (short_valuation (by omega) hp)
    obtain ⟨t,ht,hpt⟩ := locate (by decide : 1 ≤ 8) n p
    exact (pow_dvd_pow p hl).trans (hpt.trans (hd t ht))
  have hn := Nat.choose_pos (by omega : 8 ≤ n)
  have hv : stripped (n.choose 8) 0 K ∣ m := stripped_dvd_of_dvd hn he
  exact (strong_add_four_stripped hij hj hbad hr hK).trans
    (card_le_card (Nat.primeFactors_mono hv hm.ne'))

theorem strong_add_four_range (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hK : K ≤ 92899998) :
    strongCount n j + 4 ≤ (∏ t ∈ range 8, stripped n t K).primeFactors.card := by
  refine strong_add_four_multiple hij hj hbad hr hK ?_ ?_
  · exact prod_pos fun t ht => stripped_pos (by have := mem_range.mp ht; omega)
  intro t ht
  have he : Nat.gcd (n-t) (210^K) * stripped n t K = n-t :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  exact he ▸ Nat.mul_dvd_mul (Nat.gcd_dvd_right (n-t) (210^K))
    (dvd_prod_of_mem (fun u => stripped n u K) (mem_range.mpr ht))

theorem nineteen_large (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    19 ≤ largeCount n j :=
  (nineteen_strong hij hj hbad hr).trans (sum_le_sum fun t _ => card_le_card (strong_to_large hij hj hbad t))

theorem nineteen_marks (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    19 ≤ markCount n j :=
  (nineteen_strong hij hj hbad hr).trans (strong_le_marks n j)

theorem nineteen_primes (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    19 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  (nineteen_strong hij hj hbad hr).trans (strong_le_primes hij hj)

theorem nineteen_endpoints (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    19 ≤ ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter
      fun p => 8 ≤ p).card :=
  (nineteen_strong hij hj hbad hr).trans (strong_le_endpoints hij hj hbad)

theorem twenty_three (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    23 ≤ (n.choose 8).primeFactors.card :=
  choose_add_four hij hj hbad (nineteen_primes hij hj hbad hr)

theorem stripped_twenty_three (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hK : K ≤ 92899998) :
    23 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card :=
  (Nat.add_le_add_right (nineteen_strong hij hj hbad hr) 4).trans
    (strong_add_four_stripped hij hj hbad hr hK)

theorem stripped_range_twenty_three (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hK : K ≤ 92899998) :
    23 ≤ (∏ t ∈ range 8, stripped n t K).primeFactors.card :=
  (Nat.add_le_add_right (nineteen_strong hij hj hbad hr) 4).trans
    (strong_add_four_range hij hj hbad hr hK)

theorem stripped_multiple_twenty_three (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hK : K ≤ 92899998)
    (hm : 0 < m) (hd : ∀ t < 8, n-t ∣ 210^K*m) :
    23 ≤ m.primeFactors.card :=
  (Nat.add_le_add_right (nineteen_strong hij hj hbad hr) 4).trans
    (strong_add_four_multiple hij hj hbad hr hK hm hd)

theorem mixed_nineteen (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hab : a+b ≤ 8) :
    19 - triangleLoss (a+b) ≤ (mixedPrimes n j a b).card :=
  Nat.sub_le_iff_le_add.mpr (by
    have := (nineteen_marks hij hj hbad hr).trans (mixed_marks hij hj hbad hab)
    omega)

theorem mixed_eighteen_of_seven (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hab : a+b = 7) :
    18 ≤ (mixedPrimes n j a b).card := by
  have h := mixed_nineteen hij hj hbad hr (by omega : a+b ≤ 8)
  rwa [hab,show triangleLoss 7 = 1 by decide] at h

end Peaks.Eight.Solo

namespace CyclicEight
open Peaks.Eight.Solo ShortSpan

set_option Elab.async false
set_option exponentiation.threshold 1000000000
variable {n i j a b K : ℕ}

theorem triple_nineteen_large (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000))
    (hf : ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card < 19) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (nineteen_primes hij hj hbad (triple_placement hr))

theorem triple_nineteen_marks (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000))
    (hf : markCount n j < 19) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (nineteen_marks hij hj hbad (triple_placement hr))

theorem triple_nineteen_endpoints (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000))
    (hf : ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter fun p => 8 ≤ p).card < 19) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (nineteen_endpoints hij hj hbad (triple_placement hr))

theorem triple_nineteen_mixed (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hab : a+b ≤ 8)
    (hf : (mixedPrimes n j a b).card < 19 - triangleLoss (a+b)) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (mixed_nineteen hij hj hbad (triple_placement hr) hab)

theorem triple_eighteen_split_seven (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hab : a+b = 7)
    (hf : (mixedPrimes n j a b).card < 18) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (mixed_eighteen_of_seven hij hj hbad (triple_placement hr) hab)

theorem triple_twenty_three (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000))
    (hf : (n.choose 8).primeFactors.card < 23) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (twenty_three hij hj hbad (triple_placement hr))

theorem triple_stripped_twenty_three (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hK : K ≤ 92899998)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card < 23) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (stripped_twenty_three hij hj hbad (triple_placement hr) hK)

theorem triple_range_twenty_three (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hK : K ≤ 92899998)
    (hf : (∏ t ∈ range 8, stripped n t K).primeFactors.card < 23) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (stripped_range_twenty_three hij hj hbad (triple_placement hr) hK)

theorem factors5102_twenty_three (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 5303125) (hf : (n.choose 8).primeFactors.card < 23) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_twenty_three hi hij hj (Or.inr (Or.inl hr)) hf

theorem stripped5102_twenty_three (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 5303125)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^92899998)).primeFactors.card < 23) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_stripped_twenty_three hi hij hj (Or.inr (Or.inl hr)) (by decide) hf

theorem factors2015_twenty_three (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 8419626) (hf : (n.choose 8).primeFactors.card < 23) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_twenty_three hi hij hj (Or.inl hr) hf

theorem stripped2015_twenty_three (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 8419626)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^92899998)).primeFactors.card < 23) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_stripped_twenty_three hi hij hj (Or.inl hr) (by decide) hf

theorem factors1025_twenty_three (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 1377) (hf : (n.choose 8).primeFactors.card < 23) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_twenty_three hi hij hj (Or.inr (Or.inr hr)) hf

theorem stripped1025_twenty_three (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 1377)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^92899998)).primeFactors.card < 23) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_stripped_twenty_three hi hij hj (Or.inr (Or.inr hr)) (by decide) hf

end CyclicEight
end Erdos699
