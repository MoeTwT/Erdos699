module

public import Erdos699.EightJetRimEndpoint
public import Erdos699.EightJetDirectNarrow
public import Erdos699.EightJetSevenForFour
public import Erdos699.EightTwentySeven5102

/-! # The three possible rows at twenty-seven strong marks in placement 5102 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def refinedRows (k : ℕ) : List Rows :=
  (lastRows k).filter fun q => decide
    ((q.r6 ≤ 4 → 7 ≤ q.r7) ∧ (q.r6 ≤ 6 → 5 ≤ q.r7) ∧
      (q.r2 ≤ 2 → q.r6 ≤ 5 → 6 ≤ q.r7))

theorem refined_sizes :
    [26,27,28,29,30,31,32,33,34,35,36].map (fun k => (refinedRows k).length) =
      [0,3,10,17,22,25,23,16,9,4,1] := by decide +kernel

theorem refined_rows_27 : refinedRows 27 =
    [⟨1,2,2,4,5,2,5,6⟩, ⟨1,2,2,4,5,2,6,5⟩, ⟨1,2,3,4,5,2,5,5⟩] := by decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem counts_in_refined : counts n j ∈ refinedRows (strongCount n j) := by
  have ha := Projected.Gaps.four_seven hij hj hbad hr
  have hb := Projected.Gaps.rimEndpointSeven hij hj hbad hr
  have hc := Projected.Gaps.six_on_seven hij hj hbad hr
  simp only [← rowPoints_card] at ha hb hc
  exact List.mem_filter.mpr ⟨counts_in_last hij hj hbad hr,decide_eq_true ⟨ha,hb,hc⟩⟩

theorem three_rows_at_27 (ht : strongCount n j = 27) :
    counts n j = ⟨1,2,2,4,5,2,5,6⟩ ∨ counts n j = ⟨1,2,2,4,5,2,6,5⟩ ∨
    counts n j = ⟨1,2,3,4,5,2,5,5⟩ := by
  have hc := counts_in_refined hij hj hbad hr
  rw [ht, refined_rows_27] at hc
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hc

/-- Each input concerns a single row vector and the unknown positions in it. -/
theorem twenty_eight_of_three
    (h2256 : (strongMarks n j 2).card ≤ 2 → (strongMarks n j 5).card ≤ 2 →
      (strongMarks n j 6).card ≤ 5 → (strongMarks n j 7).card ≤ 6 → False)
    (h2265 : (strongMarks n j 2).card ≤ 2 → (strongMarks n j 5).card ≤ 2 →
      (strongMarks n j 6).card ≤ 6 → (strongMarks n j 7).card ≤ 5 → False)
    (h3255 : (strongMarks n j 2).card ≤ 3 → (strongMarks n j 5).card ≤ 2 →
      (strongMarks n j 6).card ≤ 5 → (strongMarks n j 7).card ≤ 5 → False) :
    28 ≤ strongCount n j := by
  have hl := twenty_seven_strong_5102 hij hj hbad hr
  by_contra! hu
  have hh := three_rows_at_27 hij hj hbad hr (by omega)
  simp only [counts, Rows.mk.injEq, rowPoints_card] at hh
  rcases hh with h|h|h
  · exact h2256 (by omega) (by omega) (by omega) (by omega)
  · exact h2265 (by omega) (by omega) (by omega) (by omega)
  exact h3255 (by omega) (by omega) (by omega) (by omega)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
