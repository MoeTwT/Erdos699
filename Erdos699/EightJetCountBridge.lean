module

public import Erdos699.EightMiddleRows26

/-! # Four rows that control the next strong-mark bound for 5102

The inputs are inequalities between row counts. Keeping these explicit
separates the counting argument from the interpolation certificates.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 5200000

/-- The four variable counts, in rows 2, 5, 6 and 7. -/
structure Constraints (a b c d : ℕ) : Prop where
  second : 2 ≤ a
  fifth : 2 ≤ b
  sixth : 4 ≤ c
  seventh : 4 ≤ d
  last : c ≤ 4 → 6 ≤ d
  first_gap : a ≤ 2 → 5 ≤ c
  second_gap : a ≤ 2 → c ≤ 6 → 5 ≤ d
  fifth_gap : b ≤ 2 → c ≤ 5 → 5 ≤ d

variable {a b c d : ℕ}

theorem Constraints.equality_or_fifteen (h : Constraints a b c d) :
    (a = 2 ∧ b = 2 ∧ c = 5 ∧ d = 5) ∨ 15 ≤ a + b + c + d := by
  obtain ⟨ha,hb,hc,hd,h1,h2,h3,h4⟩ := h
  by_cases ac : a ≤ 2
  · have := h2 ac
    by_cases cc : c ≤ 6
    · have := h3 ac cc
      omega
    omega
  by_cases cc : c ≤ 4
  · have := h1 cc
    omega
  by_cases hc' : c ≤ 5
  · by_cases hb' : b ≤ 2
    · have := h4 hb' hc'
      omega
    omega
  omega

/-- Under the two stronger last-row bounds, equality at 15 has just six shapes. -/
theorem Constraints.six_cases (h : Constraints a b c d)
    (hs : c ≤ 4 → 7 ≤ d) (ht : a ≤ 2 → 5 ≤ d) (he : a + b + c + d = 15)
    (hu : a ≤ 3) :
    (a = 2 ∧ b = 2 ∧ c = 5 ∧ d = 6) ∨
    (a = 2 ∧ b = 2 ∧ c = 6 ∧ d = 5) ∨
    (a = 2 ∧ b = 3 ∧ c = 5 ∧ d = 5) ∨
    (a = 3 ∧ b = 2 ∧ c = 5 ∧ d = 5) ∨
    (a = 3 ∧ b = 2 ∧ c = 6 ∧ d = 4) ∨
    (a = 3 ∧ b = 3 ∧ c = 5 ∧ d = 4) := by
  obtain ⟨ha,hb,hc,hd,_,h2,_,h4⟩ := h
  by_cases ac : a ≤ 2
  · have := h2 ac
    have := ht ac
    omega
  by_cases cc : c ≤ 4
  · have := hs cc
    omega
  by_cases hc' : c ≤ 5
  · by_cases hb' : b ≤ 2
    · have := h4 hb' hc'
      omega
    omega
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
