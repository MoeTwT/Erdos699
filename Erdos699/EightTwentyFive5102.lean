module

public import Erdos699.EightTwentyFour5102
public import Erdos699.EightHighConclusion
public import Erdos699.EightHighRoot
public import Erdos699.EightHighImpossible

/-!
# Twenty-five strong marks are necessary for placement 5102

The bound is uniform in both indices. The residue formulation at the end
also covers a first index other than eight by the existing reduction.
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

theorem not_twenty_four_5102 : strongCount n j ≠ 24 := by
  intro hc
  obtain ⟨G,hg,hd,hb,hz⟩ := TwentyFour.root_twenty hij hj hbad h hc
  obtain ⟨F,μ,hf,hlo,_,_,hs,hm,hfree,hocc⟩ :=
    Geo.High.necessary hij hj hbad h hg hd
      (fun e => (hb e).trans (Nat.pow_le_pow_right (by decide) (by decide : 3825 ≤ 3840))) hz
  have hp : (points n j).card = 24 := (points_card n j).trans hc
  have ht : ∀ p ∈ points n j, p.1 < 8 ∧ p.2 ≤ p.1 := by
    intro p hmem
    obtain ⟨ha,hb'⟩ := mem_points.mp hmem
    exact ⟨ha,Quartic025.mark_le hij hj hbad ha (mem_filter.mp hb').1⟩
  exact Geo.high_impossible hf hlo hp ht hs hm hfree hocc

theorem twenty_five_strong_5102 : 25 ≤ strongCount n j :=
  Nat.lt_of_le_of_ne (twenty_four_strong_5102 hij hj hbad h)
    (not_twenty_four_5102 hij hj hbad h).symm

theorem twenty_five_primes_5102 :
    25 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  (twenty_five_strong_5102 hij hj hbad h).trans (strong_le_primes hij hj)

theorem twenty_nine_5102 : 29 ≤ (n.choose 8).primeFactors.card :=
  choose_add_four hij hj hbad (twenty_five_primes_5102 hij hj hbad h)

theorem stripped_twenty_nine_5102 {K : ℕ} (hk : K ≤ 92899998) :
    29 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card :=
  (Nat.add_le_add_right (twenty_five_strong_5102 hij hj hbad h) 4).trans
    (strong_add_four_stripped hij hj hbad (Or.inr (Or.inl h)) hk)

theorem endpoints_twenty_five_5102 :
    25 ≤ ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter fun p => 8 ≤ p).card :=
  (twenty_five_strong_5102 hij hj hbad h).trans (strong_le_endpoints hij hj hbad)

theorem mixed_twenty_five_5102 {a b : ℕ} (hab : a+b ≤ 8) :
    25 - triangleLoss (a+b) ≤ (mixedPrimes n j a b).card :=
  Nat.sub_le_iff_le_add.mpr (((twenty_five_strong_5102 hij hj hbad h).trans
    (strong_le_marks n j)).trans (mixed_marks hij hj hbad hab))

end Peaks.Eight.Quint

namespace CyclicEight
open Peaks.Eight.Solo

variable {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 5303125)
include hr

include hi hij hj

theorem strong5102_twenty_five (hf : strongCount n j < 25) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.twenty_five_strong_5102 hij hj hbad (placement_5102 hr))

theorem factors5102_twenty_nine (hf : (n.choose 8).primeFactors.card < 29) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.twenty_nine_5102 hij hj hbad (placement_5102 hr))

theorem stripped5102_twenty_nine {K : ℕ} (hk : K ≤ 92899998)
    (hf : (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card < 29) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (Quint.stripped_twenty_nine_5102 hij hj hbad (placement_5102 hr) hk)

end CyclicEight
end Erdos699
