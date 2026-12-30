module

public import Erdos699.EightFiveRows26

/-! # Row counts at every possible total for 5102 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

/-- Rows 0, 1, 3 and 4 are full. The remaining four counts determine the total. -/
def shapeRows (k : ℕ) : List Rows :=
  (List.range 2).flatMap fun a =>
  (List.range 5).flatMap fun b =>
  (List.range 4).flatMap fun c =>
  (List.range 5).flatMap fun d =>
  if 24 + a + b + c + d = k ∧ (c = 0 → 2 ≤ d) then
    [⟨1,2,2+a,4,5,2+b,4+c,4+d⟩]
  else []

private theorem build_shape {a b c d k : ℕ}
    (ha : 2 ≤ a) (ha' : a ≤ 3) (hb : 2 ≤ b) (hb' : b ≤ 6)
    (hc : 4 ≤ c) (hc' : c ≤ 7) (hd : 4 ≤ d) (hd' : d ≤ 8)
    (hl : c ≤ 4 → 6 ≤ d) (he : 12+a+b+c+d = k) :
    (⟨1,2,a,4,5,b,c,d⟩ : Rows) ∈ shapeRows k := by
  refine List.mem_flatMap.mpr ⟨a-2,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b-2,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨c-4,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨d-4,List.mem_range.mpr (by omega),?_⟩
  rw [ite_eq_left (by constructor <;> omega), Nat.add_sub_of_le ha, Nat.add_sub_of_le hb,
    Nat.add_sub_of_le hc, Nat.add_sub_of_le hd]
  exact List.mem_singleton_self _

theorem counts_in_shape {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    counts n j ∈ shapeRows (strongCount n j) := by
  have u (i : ℕ) (hi : i < 8) : (strongMarks n j i).card ≤ i+1 := by
    rw [← rowPoints_card]
    exact rowPoints_le hij hj hbad hi
  have h0 : (strongMarks n j 0).card = 1 := le_antisymm (u 0 (by decide))
    (strong_one hij hj hbad (Or.inr (Or.inl hr)) (by decide))
  have h3 := four_each hij hj hbad hr (by decide : 3 ∈ frees)
  have h6 := four_each hij hj hbad hr (by decide : 6 ∈ frees)
  have h7 := four_each hij hj hbad hr (by decide : 7 ∈ frees)
  simp only [rowPoints_card] at h3 h6 h7
  have h3' : (strongMarks n j 3).card = 4 := le_antisymm (u 3 (by decide)) h3
  simp only [counts, rowPoints_card, strongCount, sum_range_succ, sum_range_zero,
    Projected.FilledRows.first hij hj hbad hr, Projected.FilledRows.fourth hij hj hbad hr,
    card_range, h0, h3']
  exact build_shape (Projected.SingleRow.two_two hij hj hbad hr) (u 2 (by decide))
    (Projected.SingleRow.five_two hij hj hbad hr) (u 5 (by decide)) h6 (u 6 (by decide))
    h7 (u 7 (by decide)) (Projected.Gaps.six_seven hij hj hbad hr) (by omega)

theorem shape_sizes :
    [26,27,28,29,30,31,32,33,34,35,36].map (fun k => (shapeRows k).length) =
      [5,12,20,27,31,30,24,16,9,4,1] := by decide +kernel

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
