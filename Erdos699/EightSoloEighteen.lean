module

public import Erdos699.EightSoloFour

/-!
# Excluding the seventeen-point case at index eight

In placements 5102, 2015 and 1025 every line through two distinct
grid points misses at least fourteen large marks. One vertical line
contains at least four, hence there are at least eighteen altogether.
No upper bound on the row or the second index enters these tests.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025 LineCover

set_option Elab.async false
variable {n j : ℕ}

theorem off_line (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {l : Line} (hl : valid l) :
    14 ≤ ∑ t ∈ range 8, ((largeMarks n j t).filter fun s => ¬hit t s l).card :=
  fourteen_off_line hij hj hbad hr (four_large hij hj hbad hr) hl

theorem line_bound (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {l : Line} (hl : valid l) :
    (∑ t ∈ range 8, ((largeMarks n j t).filter fun s => hit t s l).card) + 14 ≤ largeCount n j :=
  line_count_bound hij hj hbad hr (four_large hij hj hbad hr) hl

theorem eighteen_large (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 18 ≤ largeCount n j :=
  Quartic025.eighteen_large hij hj hbad hr (four_large hij hj hbad hr)

theorem eighteen_marks (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 18 ≤ markCount n j :=
  Quartic025.eighteen_marks hij hj hbad hr (four_large hij hj hbad hr)

theorem eighteen_primes (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    18 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  (eighteen_marks hij hj hbad hr).trans (markCount_le hij hj)

end Erdos699.Peaks.Eight.Solo
