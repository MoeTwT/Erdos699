module

public import Erdos699.EightTwentyFive5102
public import Erdos699.EightBalanceTwin
public import Erdos699.EightClippedTwin

/-!
# At least twenty-six strong marks in placement 5102

The balanced row inequalities and the singleton exclusion force the counts
12245155 at equality in the old bound. Projected orders exclude this final
configuration, including both orientations of the central case.
-/

@[expose] public section
namespace Erdos699
open Finset Peaks Peaks.Eight ShortSpan

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

namespace Peaks.Eight.Quint
open Solo

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad h

theorem not_twenty_five_5102 : strongCount n j ≠ 25 := by
  intro hc
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ :=
    TwentyFive.Balance.twin_counts hij hj hbad h hc
  exact TwentyFive.Projected.Twin.reject hij hj hbad h hc.le h0 h1 h2 h3 h4 h5 h6 h7

theorem twenty_six_strong_5102 : 26 ≤ strongCount n j :=
  Nat.lt_of_le_of_ne (twenty_five_strong_5102 hij hj hbad h)
    (not_twenty_five_5102 hij hj hbad h).symm

theorem twenty_six_primes_5102 :
    26 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  (twenty_six_strong_5102 hij hj hbad h).trans (strong_le_primes hij hj)

theorem thirty_5102 : 30 ≤ (n.choose 8).primeFactors.card :=
  choose_add_four hij hj hbad (twenty_six_primes_5102 hij hj hbad h)

theorem stripped_thirty_5102 {K : ℕ} (hk : K ≤ 92899998) :
    30 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card :=
  (Nat.add_le_add_right (twenty_six_strong_5102 hij hj hbad h) 4).trans
    (strong_add_four_stripped hij hj hbad (Or.inr (Or.inl h)) hk)

theorem endpoints_twenty_six_5102 :
    26 ≤ ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter fun p => 8 ≤ p).card :=
  (twenty_six_strong_5102 hij hj hbad h).trans (strong_le_endpoints hij hj hbad)

theorem mixed_twenty_six_5102 {a b : ℕ} (hab : a+b ≤ 8) :
    26 - triangleLoss (a+b) ≤ (mixedPrimes n j a b).card :=
  Nat.sub_le_iff_le_add.mpr (((twenty_six_strong_5102 hij hj hbad h).trans
    (strong_le_marks n j)).trans (mixed_marks hij hj hbad hab))

end Peaks.Eight.Quint

namespace CyclicEight
open Peaks.Eight.Solo

variable {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 5303125)
include hr

include hi hij hj

theorem strong5102_twenty_six (hf : strongCount n j < 26) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.twenty_six_strong_5102 hij hj hbad (placement_5102 hr))

theorem factors5102_thirty (hf : (n.choose 8).primeFactors.card < 30) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.thirty_5102 hij hj hbad (placement_5102 hr))

theorem stripped5102_thirty {K : ℕ} (hk : K ≤ 92899998)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card < 30) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.stripped_thirty_5102 hij hj hbad (placement_5102 hr) hk)

end CyclicEight
end Erdos699
