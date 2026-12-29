module

public import Erdos699.EightProjectedDouble
public import Erdos699.EightProjectedCover
public import Erdos699.EightProjectedPeaks

/-!
# Three strong marks on a large row must be central

A pair of degree seventeen interpolation systems excludes the remaining
off-centre triples left by single-system projections.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Nine Slots Finset Solo ShortSpan TwentyThree Projected
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem six_triple (he : (rowPoints n j 6).card = 3) :
    strongMarks n j 6 = {2,3,4} := by
  have hu : 6 ∈ frees := by decide
  have hmax := (PeakBoundary.projected_peaks hij hj hbad hr).1
  rcases six_list hij hj hbad hr he with h|h|h
  · have hw := paired_bound hij hj hbad hr hu h
      ⟨[25, 20, 15, 19, 15, 8, 16, 9],[8, 7, 3, 3],[9, 6, 5, 3]⟩
      {(2,2),(3,1),(3,3),(4,0),(4,2)} (by decide +kernel) (by decide +kernel)
    exact (hmax.not_ge hw).elim
  · have hw := paired_bound hij hj hbad hr hu h
      ⟨[25, 20, 15, 19, 15, 8, 16, 9],[9, 6, 5, 3],[8, 7, 3, 3]⟩
      {(2,0),(3,0),(3,2),(4,2),(4,4)} (by decide +kernel) (by decide +kernel)
    exact (hmax.not_ge hw).elim
  · exact h

theorem seven_triple (he : (rowPoints n j 7).card = 3) :
    strongMarks n j 7 = {2,3,4} ∨ strongMarks n j 7 = {3,4,5} := by
  have hu : 7 ∈ frees := by decide
  have hmax := (PeakBoundary.projected_peaks hij hj hbad hr).2
  rcases seven_list hij hj hbad hr he with h|h|h
  · have hw := paired_bound hij hj hbad hr hu h
      ⟨[16, 14, 9, 13, 10, 4, 7, 13],[6, 5, 1, 2],[4, 2, 0, 1]⟩
      {(1,1),(2,0),(3,3),(4,2),(6,0)} (by decide +kernel) (by decide +kernel)
    exact (hmax.not_ge hw).elim
  · have hw := paired_bound hij hj hbad hr hu h
      ⟨[16, 14, 9, 13, 10, 4, 7, 13],[4, 2, 0, 1],[6, 5, 1, 2]⟩
      {(1,0),(2,2),(3,0),(4,2),(6,6)} (by decide +kernel) (by decide +kernel)
    exact (hmax.not_ge hw).elim
  · exact h

end Erdos699.Peaks.Eight.Quint.TwentyFive
