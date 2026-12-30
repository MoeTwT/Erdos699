module

public import Erdos699.EightJetNarrow
public import Erdos699.EightLastTotals5102
public import Erdos699.EightJetFourRowTarget

/-! # At least twenty-seven strong marks in placement 5102 -/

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

theorem twenty_seven_strong_5102 : 27 ≤ strongCount n j :=
  TwentyFive.Balance.twenty_seven_of_rows hij hj hbad h
    (TwentyFive.Projected.FilledRows.first hij hj hbad h)
    (TwentyFive.Projected.FilledRows.fourth hij hj hbad h)
    (TwentyFive.Projected.Gaps.six_seven hij hj hbad h)
    (TwentyFive.Projected.Gaps.two_six hij hj hbad h)
    (TwentyFive.Projected.Gaps.rimTwoSeven hij hj hbad h)
    (TwentyFive.Projected.Gaps.rimFiveSeven hij hj hbad h)
    (TwentyFive.Projected.Gaps.no_sparse_four hij hj hbad h)

theorem not_twenty_six_5102 : strongCount n j ≠ 26 :=
  ne_of_gt (twenty_seven_strong_5102 hij hj hbad h)

theorem twenty_seven_primes_5102 :
    27 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  (twenty_seven_strong_5102 hij hj hbad h).trans (strong_le_primes hij hj)

theorem thirty_one_5102 : 31 ≤ (n.choose 8).primeFactors.card :=
  choose_add_four hij hj hbad (twenty_seven_primes_5102 hij hj hbad h)

theorem stripped_thirty_one_5102 {K : ℕ} (hk : K ≤ 92899998) :
    31 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card :=
  (Nat.add_le_add_right (twenty_seven_strong_5102 hij hj hbad h) 4).trans
    (strong_add_four_stripped hij hj hbad (Or.inr (Or.inl h)) hk)

theorem endpoints_twenty_seven_5102 :
    27 ≤ ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter fun p => 8 ≤ p).card :=
  (twenty_seven_strong_5102 hij hj hbad h).trans (strong_le_endpoints hij hj hbad)

theorem mixed_twenty_seven_5102 {a b : ℕ} (hab : a+b ≤ 8) :
    27 - triangleLoss (a+b) ≤ (mixedPrimes n j a b).card :=
  Nat.sub_le_iff_le_add.mpr (((twenty_seven_strong_5102 hij hj hbad h).trans
    (strong_le_marks n j)).trans (mixed_marks hij hj hbad hab))

end Peaks.Eight.Quint

namespace CyclicEight
open Peaks.Eight.Solo

variable {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 5303125)
include hr

include hi hij hj

theorem strong5102_twenty_seven (hf : strongCount n j < 27) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.twenty_seven_strong_5102 hij hj hbad (placement_5102 hr))

theorem factors5102_thirty_one (hf : (n.choose 8).primeFactors.card < 31) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.thirty_one_5102 hij hj hbad (placement_5102 hr))

theorem stripped5102_thirty_one {K : ℕ} (hk : K ≤ 92899998)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card < 31) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.stripped_thirty_one_5102 hij hj hbad (placement_5102 hr) hk)

end CyclicEight
end Erdos699
