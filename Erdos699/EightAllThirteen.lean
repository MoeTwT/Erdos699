module

public import Erdos699.EightPairShort
public import Erdos699.EightPairTable
public import Erdos699.EightThirteenClasses
public import Erdos699.Eight025ConicRows
public import Erdos699.MixedFactors
import all Erdos699.MixedFactors

/-!
# Thirteen large primes for every placement at index eight

The 24 permutations of 0,1,2,3 saturate both axis estimates in the
twelve-prime case. The resulting four consecutive paired rows contradict
the second-difference identity.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset PairMass CyclicEight

set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 60000

private theorem initial_sum : ∀ w ∈ twelvePositions, 6 ≤ w.sum := by
  decide +kernel

theorem thirteen_unconditional {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    13 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  by_contra! h
  have hc : (primes n).card = 12 :=
    le_antisymm (Nat.le_of_lt_succ h) (twelve_large_primes hij hj hbad)
  obtain ⟨hw,hi⟩ := twelve_placement hij hj hbad hc.le
  have hs := short_axes hij hj hbad hc (initial_sum _ hw)
  change ({n%8,n%27,n%125,n%343} : Finset ℕ) = {0,1,2,3} at hi
  have one (t : ℕ) (hl : 4 ≤ t) (ht : t < 8) : HasPair n j t := by
    obtain ⟨hp,hsub⟩ := last_rows hij hj hbad hc hi hl ht
    have hf : t ∉ ({n%8,n%27,n%125,n%343} : Finset ℕ) := by
      rw [hi]
      simp only [mem_insert, mem_singleton]
      omega
    exact Conic025.short_labels hij hj hbad ht hf hp fun p hmem => hs p (hsub hmem)
  exact no_four_pairs hij hj hbad (one 4 le_rfl (by decide)) (one 5 (by decide) (by decide))
    (one 6 (by decide) (by decide)) (one 7 (by decide) (by decide))

/-- Every degree-eight split has the same thirteen large primes in common. -/
theorem mixed_thirteen {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hab : a+b = 8) :
    13 ≤ ((Nat.gcd (n.choose 8) (j.choose a * (n-j).choose b)).primeFactors.filter
      fun p => 8 ≤ p).card := by
  have hm := mixed_transfer (by omega : j ≤ n) (by omega : a ≤ j) (by omega : b ≤ n-j)
  rw [hab] at hm
  refine (thirteen_unconditional hij hj hbad).trans (card_le_card ?_)
  intro p hp
  obtain ⟨hp,h8⟩ := mem_filter.mp hp
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,
    Nat.dvd_gcd hd (transfer_large hbad hp h8 hd hm),
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)).ne'⟩,h8⟩

end Erdos699.Peaks.Eight
