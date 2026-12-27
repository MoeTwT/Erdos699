module

public import Erdos699.EightFourLocalTable
import Mathlib.Tactic.FinCases

/-!
# The three exceptional primes of the four-pole matrix

The close pairs of poles are {0,8} and {7,9} at two, {0,9} at three,
and {0,7} at seven. At isolated poles we use the integral bound.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial
set_option maxHeartbeats 1800000

variable {m : Fin 4 → ℕ} {n A : ℕ} {P : ℚ[X]}

theorem two_bound (hm : ∀ i, 0 < m i)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i))
    (hA : Bound 2 A (values n 2)) (u v : ℕ) :
    Bound 2 (min ((A:ℤ) + 3*(1-((m 0+m 2:ℕ):ℤ)+u)) (1-((m 1+m 3:ℕ):ℤ)+v))
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  refine table_bound hm hp V2 ![3,1,3,1] ![A,0,A,0] ![3,0,3,0] ![0,1,0,1]
    dist2 (by decide) ?_ (by decide) (by decide) ?_
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact values_nonneg 2 n 1
    · exact hA
    · exact values_nonneg 2 n 3
  · intro i
    fin_cases i <;> simp [V2, Fin.sum_univ_four] <;> omega

theorem three_bound (hm : ∀ i, 0 < m i)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i))
    (hA : Bound 3 A (values n 3)) (u v : ℕ) :
    Bound 3 (min ((A:ℤ) + 2*(1-((m 0+m 3:ℕ):ℤ)+u)) 0)
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  refine table_bound hm hp V3 ![2,0,0,2] ![A,0,0,A] ![2,0,0,2] ![0,0,0,0]
    dist3 (by decide) ?_ (by decide) (by decide) ?_
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact values_nonneg 3 n 1
    · exact values_nonneg 3 n 2
    · exact hA
  · intro i
    fin_cases i <;> simp [V3, Fin.sum_univ_four] <;> omega

theorem seven_bound (hm : ∀ i, 0 < m i)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i))
    (hA : Bound 7 A (values n 1)) (u v : ℕ) :
    Bound 7 (min ((A:ℤ) + (1-((m 0+m 1:ℕ):ℤ)+u)) 0)
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine table_bound hm hp V7 ![1,1,0,0] ![A,A,0,0] ![1,1,0,0] ![0,0,0,0]
    dist7 (by decide) ?_ (by decide) (by decide) ?_
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact hA
    · exact values_nonneg 7 n 2
    · exact values_nonneg 7 n 3
  · intro i
    fin_cases i <;> simp [V7, Fin.sum_univ_four] <;> omega

end Erdos699.Peaks.Eight.FourPoint.Local
