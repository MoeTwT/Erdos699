module

public import Erdos699.EightSoloEighteen
public import Erdos699.EightMarkTests
public import Erdos699.EightThreeClasses
import all Erdos699.EightResidualCarry

/-!
# Arithmetic tests from eighteen marks in the three placements

The four small prime powers survive stripping through K = 92899998.
The prime 7 uses all levels from 2 through 92900000. For the other
three primes it is enough to start at level 4. Each endpoint and
each split of seven can be tested separately.
-/

@[expose] public section
namespace Erdos699
open Finset Peaks Peaks.Eight CyclicEight

namespace Peaks.Eight.Solo
open ShortSpan

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

variable {n j a b K : ℕ}

theorem eighteen_endpoints (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    18 ≤ ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter
      fun p => 8 ≤ p).card := by
  refine (eighteen_primes hij hj hbad hr).trans (card_le_card ?_)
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

theorem mixed_eighteen (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hab : a+b ≤ 8) :
    18 - triangleLoss (a+b) ≤ (mixedPrimes n j a b).card := by
  have := (eighteen_marks hij hj hbad hr).trans (mixed_marks hij hj hbad hab)
  omega

theorem mixed_seventeen (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hab : a+b = 7) :
    17 ≤ (mixedPrimes n j a b).card := by
  have h := mixed_eighteen hij hj hbad hr (by omega : a+b ≤ 8)
  rwa [hab,show triangleLoss 7 = 1 by decide] at h

private theorem survives {p d u : ℕ} (hn : 8 ≤ n) (hp : p.Prime)
    (hu : 8 < p^(u+1)) (h : n % p^d < 8) (hk : K+1+u ≤ d) :
    p^(K+1) ∣ n.choose 8 := by
  apply (pow_dvd_pow p (show K+1 ≤ d-u by omega)).trans
  apply Residual.band_dvd hp hn
  intro r hr he
  have h8 := hu.trans_le (Nat.pow_le_pow_right hp.pos hr)
  rw [Nat.mod_eq_of_lt h8,← Nat.mod_mod_of_dvd n (pow_dvd_pow p he)]
  exact (Nat.mod_le _ _).trans_lt h

theorem powers_survive (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hK : K ≤ 92899998) :
    ∀ p ∈ indices 8, p^(K+1) ∣ n.choose 8 := by
  have hhigh : highPlacement (residues n 3) := by
    rcases hr with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (Or.inl h))
  have H := high_prime_residues (a:=92900002) (b:=92900002) (c:=92900002) (d:=92900000)
    hij hj hbad hhigh (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hlim : (residues n 3).LE ⟨7,7,7,7⟩ := by
    rcases hr with h|h|h <;> rw [h] <;> decide
  rw [← H] at hlim
  have hn : 8 ≤ n := by omega
  intro p hp
  rcases four_cases hp with rfl|rfl|rfl|rfl
  · exact survives (d:=92900002) (u:=3) hn (by decide) (by decide)
      (Nat.lt_succ_of_le hlim.1) (by omega)
  · exact survives (d:=92900002) (u:=3) hn (by decide) (by decide)
      (Nat.lt_succ_of_le hlim.2.1) (by omega)
  · exact survives (d:=92900002) (u:=3) hn (by decide) (by decide)
      (Nat.lt_succ_of_le hlim.2.2.1) (by omega)
  exact survives (d:=92900000) (u:=1) hn (by decide) (by decide)
    (Nat.lt_succ_of_le hlim.2.2.2) (by omega)

theorem stripped_twenty_two (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hK : K ≤ 92899998) :
    22 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card := by
  have hs : Disjoint ((n.choose 8).primeFactors.filter fun p => 8 ≤ p) (indices 8) := by
    refine disjoint_left.mpr fun p hq hp => ?_
    exact (mem_filter.mp hq).2.not_gt (mem_range.mp (mem_filter.mp hp).1)
  rw [stripped_support (Nat.choose_pos (by omega)) (powers_survive hij hj hbad hr hK),
    card_union_of_disjoint hs, show (indices 8).card = 4 by decide +kernel]
  exact Nat.add_le_add_right (eighteen_primes hij hj hbad hr) 4

theorem twenty_two (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    22 ≤ (n.choose 8).primeFactors.card :=
  choose_add_four hij hj hbad (eighteen_primes hij hj hbad hr)

end Peaks.Eight.Solo

namespace CyclicEight
open Peaks.Eight.Solo

variable {n i j a b K : ℕ}

theorem triple_marks_ge_seven (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hf : markCount n j < 18) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (eighteen_marks hij hj hbad (triple_placement hr))

theorem triple_large_ge_seven (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hf : ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card < 18) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (eighteen_primes hij hj hbad (triple_placement hr))

theorem triple_endpoints_ge_seven (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000))
    (hf : ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter fun p => 8 ≤ p).card < 18) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (eighteen_endpoints hij hj hbad (triple_placement hr))

theorem triple_mixed_ge_seven (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hab : a+b ≤ 8)
    (hf : (mixedPrimes n j a b).card < 18 - triangleLoss (a+b)) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (mixed_eighteen hij hj hbad (triple_placement hr) hab)

theorem triple_split_seven (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hab : a+b = 7)
    (hf : (mixedPrimes n j a b).card < 17) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (mixed_seventeen hij hj hbad (triple_placement hr) hab)

theorem triple_stripped_ge_seven (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hK : K ≤ 92899998)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card < 22) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (stripped_twenty_two hij hj hbad (triple_placement hr) hK)

theorem triple_factors_ge_seven (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hf : (n.choose 8).primeFactors.card < 22) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (twenty_two hij hj hbad (triple_placement hr))

theorem factors5102_ge_seven (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 5303125) (hf : (n.choose 8).primeFactors.card < 22) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_factors_ge_seven hi hij hj (Or.inr (Or.inl hr)) hf

end CyclicEight
end Erdos699
