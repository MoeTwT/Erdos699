module

public import Erdos699.EightLongConclusion
public import Erdos699.EightThirteenRoot
public import Erdos699.EightBalancePrime

/-!
# Twenty-four strong marks are necessary for placement 5102

The bound is uniform in both indices. The residue formulation at the end
also covers a first index other than eight by the existing reduction.
-/

@[expose] public section
namespace Erdos699
open Finset Peaks Peaks.Eight ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1500000

namespace Peaks.Eight.Quint
open Solo

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad h

theorem not_twenty_three_5102 : strongCount n j ≠ 23 :=
  fun hc => no_root_5102 hij hj hbad h (TwentyThree.root13 hij hj hbad h hc)

theorem twenty_four_strong_5102 : 24 ≤ strongCount n j :=
  Nat.lt_of_le_of_ne (twenty_three_strong hij hj hbad (Or.inr (Or.inl h)))
    (not_twenty_three_5102 hij hj hbad h).symm

theorem twenty_four_primes_5102 :
    24 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  (twenty_four_strong_5102 hij hj hbad h).trans (strong_le_primes hij hj)

theorem twenty_eight_5102 : 28 ≤ (n.choose 8).primeFactors.card :=
  choose_add_four hij hj hbad (twenty_four_primes_5102 hij hj hbad h)

theorem stripped_twenty_eight_5102 {K : ℕ} (hk : K ≤ 92899998) :
    28 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card :=
  (Nat.add_le_add_right (twenty_four_strong_5102 hij hj hbad h) 4).trans
    (strong_add_four_stripped hij hj hbad (Or.inr (Or.inl h)) hk)

theorem endpoints_twenty_four_5102 :
    24 ≤ ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter fun p => 8 ≤ p).card :=
  (twenty_four_strong_5102 hij hj hbad h).trans (strong_le_endpoints hij hj hbad)

theorem mixed_twenty_four_5102 {a b : ℕ} (hab : a+b ≤ 8) :
    24 - triangleLoss (a+b) ≤ (mixedPrimes n j a b).card :=
  Nat.sub_le_iff_le_add.mpr (((twenty_four_strong_5102 hij hj hbad h).trans
    (strong_le_marks n j)).trans (mixed_marks hij hj hbad hab))

end Peaks.Eight.Quint

namespace CyclicEight
open Peaks.Eight.Solo

variable {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 5303125)
include hr

theorem placement_5102 : residues n 3 = ⟨5,1,0,2⟩ := by
  unfold residues
  rw [← Nat.mod_mod_of_dvd n (by decide : 2^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 3^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 5^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 7^3 ∣ 9261000),hr]
  decide

include hi hij hj

theorem strong5102_twenty_four (hf : strongCount n j < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.twenty_four_strong_5102 hij hj hbad (placement_5102 hr))

theorem factors5102_twenty_eight (hf : (n.choose 8).primeFactors.card < 28) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.twenty_eight_5102 hij hj hbad (placement_5102 hr))

theorem stripped5102_twenty_eight {K : ℕ} (hk : K ≤ 92899998)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card < 28) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.stripped_twenty_eight_5102 hij hj hbad (placement_5102 hr) hk)

end CyclicEight
end Erdos699
