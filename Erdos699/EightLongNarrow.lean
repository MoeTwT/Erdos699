module

public import Erdos699.EightLongLimit
public import Erdos699.EightContactCases

/-!
# A single remaining order vector through degree thirteen

Here the bound on each coefficient of the prime is 2^2900.
All eight rows use the actual multiplicities of the equation.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Finset MvPolynomial ShortSpan Nine

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad h

theorem narrow (c : Equation n j 3000 F μ) (hb : F.totalDegree ≤ 13) :
    F.totalDegree = 12 ∧ FullRows (sectionOrder μ) 12 ∧
    sectionOrder μ 0 = 3 ∧ sectionOrder μ 1 = 4 ∧
    sectionOrder μ 2 = 4 ∧ sectionOrder μ 5 = 3 := by
  have he := limits5102 c hij hj hbad h
  have lo := c.lo
  have hd : F.totalDegree = 12 := by
    rcases (show F.totalDegree = 9 ∨ F.totalDegree = 10 ∨ F.totalDegree = 11 ∨
      F.totalDegree = 12 ∨ F.totalDegree = 13 by omega) with d|d|d|d|d
    · rw [d] at he
      exact he.weaken.degree9.elim
    · rw [d] at he
      exact he.weaken.degree10.elim
    · rw [d] at he
      exact he.degree11Strong.elim
    · exact d
    · rw [d] at he
      exact he.weaken.degree13.elim
  have hs := free_rows c hij hj hbad (Or.inr (Or.inl h))
  rw [hd] at hs he
  have hm := he.degree12Strong
  exact ⟨hd,hs,congrArg Quad.c hm,congrArg Quad.b hm,
    congrArg Quad.d hm,congrArg Quad.a hm⟩

theorem exclude_9_10 (c : Equation n j 4100 F μ) (hb : F.totalDegree ≤ 10) : False := by
  have he := limits5102 c hij hj hbad h
  have lo := c.lo
  rcases (show F.totalDegree = 9 ∨ F.totalDegree = 10 by omega) with d|d
  · rw [d] at he
    exact he.degree9
  rw [d] at he
  exact he.degree10

end Erdos699.Peaks.Eight.Quint.Geo
