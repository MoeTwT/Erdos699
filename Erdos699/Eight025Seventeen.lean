module

public import Erdos699.Eight025QuarticCount
public import Erdos699.Eight025QuarticAbsurd

/-!
# Seventeen distinct large primes for 5102, 2015 and 1025

The four unoccupied rows must supply thirteen distinct marks. This bound
does not depend on how many primes occur on the other four rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Conic025 ShortSpan Finset

theorem thirteen_free {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    13 ≤ (marks n j 3).card + (marks n j 4).card +
      (marks n j 6).card + (marks n j 7).card := by
  by_contra! h
  have hs := four_triples hij hj hbad hr (Nat.le_of_lt_succ h)
  obtain ⟨A,ha⟩ := hs 3 (by decide)
  obtain ⟨B,hb⟩ := hs 4 (by decide)
  obtain ⟨C,hc⟩ := hs 6 (by decide)
  obtain ⟨D,hd⟩ := hs 7 (by decide)
  exact quartic_absurd hij hj hbad hr ha hb hc hd

theorem seventeen_marks {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    17 ≤ markCount n j := by
  have h1 (t : ℕ) (ht : t < 8) : 1 ≤ (marks n j t).card :=
    one_mark hij hj hbad ht
  have ha := h1 0 (by decide)
  have hb := h1 1 (by decide)
  have hc := h1 2 (by decide)
  have hd := h1 5 (by decide)
  have h := thirteen_free hij hj hbad hr
  unfold markCount
  simp only [sum_range_succ,sum_range_zero]
  omega

theorem seventeen_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    17 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  (seventeen_marks hij hj hbad hr).trans (markCount_le hij hj)

end Erdos699.Peaks.Eight.Quartic025
