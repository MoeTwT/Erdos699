module

public import Erdos699.EightSoloPrimeNineteen
public import Erdos699.EightQuintTwenty

/-!
# Prime tests from twenty strong marks

A failure in one of the three placements needs twenty distinct large
primes. All four small primes survive the specified stripping. The
contrapositives apply for every first index at least seven.
-/

@[expose] public section
namespace Erdos699
open Finset Peaks Peaks.Eight CyclicEight ShortSpan

set_option Elab.async false

namespace Peaks.Eight.Solo
open Quint

variable {n j a b K m : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
  (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
  (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem twenty_large : 20 ≤ Quartic025.largeCount n j :=
  (twenty_strong hij hj hbad hr).trans
    (sum_le_sum fun t _ => card_le_card (strong_to_large hij hj hbad t))

theorem twenty_marks : 20 ≤ markCount n j :=
  (twenty_strong hij hj hbad hr).trans (strong_le_marks n j)

theorem twenty_primes : 20 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  (twenty_strong hij hj hbad hr).trans (strong_le_primes hij hj)

theorem twenty_endpoints :
    20 ≤ ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter fun p => 8 ≤ p).card :=
  (twenty_strong hij hj hbad hr).trans (strong_le_endpoints hij hj hbad)

theorem twenty_four : 24 ≤ (n.choose 8).primeFactors.card :=
  choose_add_four hij hj hbad (twenty_primes hij hj hbad hr)

theorem stripped_twenty_four (hK : K ≤ 92899998) :
    24 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card :=
  (Nat.add_le_add_right (twenty_strong hij hj hbad hr) 4).trans
    (strong_add_four_stripped hij hj hbad hr hK)

theorem stripped_range_twenty_four (hK : K ≤ 92899998) :
    24 ≤ (∏ t ∈ range 8, stripped n t K).primeFactors.card :=
  (Nat.add_le_add_right (twenty_strong hij hj hbad hr) 4).trans
    (strong_add_four_range hij hj hbad hr hK)

theorem stripped_multiple_twenty_four (hK : K ≤ 92899998)
    (hm : 0 < m) (hd : ∀ t < 8, n-t ∣ 210^K*m) : 24 ≤ m.primeFactors.card :=
  (Nat.add_le_add_right (twenty_strong hij hj hbad hr) 4).trans
    (strong_add_four_multiple hij hj hbad hr hK hm hd)

theorem mixed_twenty (hab : a+b ≤ 8) :
    20 - triangleLoss (a+b) ≤ (mixedPrimes n j a b).card :=
  Nat.sub_le_iff_le_add.mpr ((twenty_marks hij hj hbad hr).trans (mixed_marks hij hj hbad hab))

theorem mixed_nineteen_of_seven (hab : a+b = 7) : 19 ≤ (mixedPrimes n j a b).card := by
  have h := mixed_twenty hij hj hbad hr (by omega : a+b ≤ 8)
  rwa [hab, show triangleLoss 7 = 1 by decide] at h

end Peaks.Eight.Solo

namespace CyclicEight
open Peaks.Eight.Solo

variable {n i j a b K m : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
include hi hij hj

section
variable (hr : InTriple (n % 9261000))
include hr

private theorem triple_test {u v : ℕ}
    (bound : 8 < j → j ≤ n/2 →
      (¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) →
      Three.placement (residues n 3) → u ≤ v) (hf : v < u) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (bound hij hj hbad (triple_placement hr))

theorem triple_twenty_strong (hf : strongCount n j < 20) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr Quint.twenty_strong hf

theorem triple_twenty_large_marks (hf : Quartic025.largeCount n j < 20) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr twenty_large hf

theorem triple_twenty_marks (hf : markCount n j < 20) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr twenty_marks hf

theorem triple_twenty_large (hf : ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card < 20) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr twenty_primes hf

theorem triple_twenty_endpoints
    (hf : ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter fun p => 8 ≤ p).card < 20) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr twenty_endpoints hf

theorem triple_twenty_mixed (hab : a+b ≤ 8)
    (hf : (mixedPrimes n j a b).card < 20 - triangleLoss (a+b)) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr (fun h g b r => mixed_twenty h g b r hab) hf

theorem triple_nineteen_split_seven (hab : a+b = 7) (hf : (mixedPrimes n j a b).card < 19) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr (fun h g b r => mixed_nineteen_of_seven h g b r hab) hf

theorem triple_twenty_four (hf : (n.choose 8).primeFactors.card < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr twenty_four hf

theorem triple_stripped_twenty_four (hK : K ≤ 92899998)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr (fun h g b r => stripped_twenty_four h g b r hK) hf

theorem triple_range_twenty_four (hK : K ≤ 92899998)
    (hf : (∏ t ∈ range 8, stripped n t K).primeFactors.card < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr (fun h g b r => stripped_range_twenty_four h g b r hK) hf

theorem triple_multiple_twenty_four (hK : K ≤ 92899998)
    (hm : 0 < m) (hd : ∀ t < 8, n-t ∣ 210^K*m) (hf : m.primeFactors.card < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_test hi hij hj hr (fun h g b r => stripped_multiple_twenty_four h g b r hK hm hd) hf

end

theorem factors5102_twenty_four (hr : n % 9261000 = 5303125)
    (hf : (n.choose 8).primeFactors.card < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_twenty_four hi hij hj (Or.inr (Or.inl hr)) hf

theorem stripped5102_twenty_four (hr : n % 9261000 = 5303125)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^92899998)).primeFactors.card < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_stripped_twenty_four hi hij hj (Or.inr (Or.inl hr)) le_rfl hf

theorem factors2015_twenty_four (hr : n % 9261000 = 8419626)
    (hf : (n.choose 8).primeFactors.card < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_twenty_four hi hij hj (Or.inl hr) hf

theorem stripped2015_twenty_four (hr : n % 9261000 = 8419626)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^92899998)).primeFactors.card < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_stripped_twenty_four hi hij hj (Or.inl hr) le_rfl hf

theorem factors1025_twenty_four (hr : n % 9261000 = 1377)
    (hf : (n.choose 8).primeFactors.card < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_twenty_four hi hij hj (Or.inr (Or.inr hr)) hf

theorem stripped1025_twenty_four (hr : n % 9261000 = 1377)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^92899998)).primeFactors.card < 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  triple_stripped_twenty_four hi hij hj (Or.inr (Or.inr hr)) le_rfl hf

end CyclicEight
end Erdos699
