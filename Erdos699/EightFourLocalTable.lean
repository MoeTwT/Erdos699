module

public import Erdos699.EightFourLocalAway
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Distances and valuations for the four fixed poles
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Finset
set_option maxHeartbeats 1500000

variable {p n : ℕ} {m : Fin 4 → ℕ} {P : ℚ[X]}

theorem values_nonneg (p n : ℕ) (i : Fin 4) : Bound p 0 (values n i) := by
  have h (z : ℤ) : Bound p 0 z := Or.inr (by rw [padicValRat.of_int]; exact Int.natCast_nonneg _)
  fin_cases i
  · exact Or.inl rfl
  · simpa [values] using h ((n:ℤ)-1)
  · simpa [values] using h ((n:ℤ)-2)
  · simpa [values] using h n

private theorem penalty_eq (p : ℕ) (m : Fin 4 → ℕ) (i : Fin 4) :
    penalty p m i = ∑ j, (m j:ℤ) * padicValRat p (poles i - poles j) := by
  unfold penalty
  rw [sum_erase_eq_sub (mem_univ i)]
  simp

theorem table_bound [Fact p.Prime] {x : ℤ} {u v : ℕ}
    (hm : ∀ i, 0 < m i) (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i))
    (V : Fin 4 → Fin 4 → ℤ) (E L U T : Fin 4 → ℤ)
    (hv : ∀ i j, padicValRat p (poles i - poles j) = V i j)
    (he : ∀ i j, V i j ≤ E i)
    (hl : ∀ i, Bound p (L i) (values n i))
    (hu : ∀ i, U i ≤ E i ∧ (i = 0 ∨ U i ≤ V i 0))
    (ht : ∀ i, T i ≤ E i ∧ (i = 1 ∨ T i ≤ V i 1))
    (hx : ∀ i, x ≤ L i + (u*U i + v*T i) - (∑ j, (m j:ℤ)*V i j) - E i * ((m i:ℤ)-1)) :
    Bound p x (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  apply atInfinity_bound hm hp
  intro i
  have ha : Bound p (U i) (poles i) := by
    rcases (hu i).2 with rfl|h
    · exact Or.inl rfl
    · right
      rw [← hv, show poles 0 = 0 from rfl,sub_zero] at h
      exact h
  have hb : Bound p (T i) (poles i - 7) := by
    rcases (ht i).2 with rfl|h
    · exact Or.inl (sub_self _)
    · right
      rw [← hv] at h
      exact h
  refine ⟨E i,_,fun j _ => by rw [hv]; exact he i j,
    weighted_power (hl i) ha hb (hu i).1 (ht i).1,?_⟩
  rw [penalty_eq,Int.ofNat_sub (hm i),Nat.cast_one]
  simp only [hv]
  exact hx i

private theorem unit_val (p n : ℕ) (h : ¬p ∣ n) : padicValRat p n = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd h, Nat.cast_zero]

def V2 : Fin 4 → Fin 4 → ℤ := ![![0,0,3,0],![0,0,0,1],![3,0,0,0],![0,1,0,0]]
def V3 : Fin 4 → Fin 4 → ℤ := ![![0,0,0,2],![0,0,0,0],![0,0,0,0],![2,0,0,0]]
def V7 : Fin 4 → Fin 4 → ℤ := ![![0,1,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0]]

theorem dist2 (i j : Fin 4) : padicValRat 2 (poles i - poles j) = V2 i j := by
  have h2 : padicValRat 2 2 = 1 := by simpa using (padicValRat.self (by decide : 1 < 2))
  have h8 : padicValRat 2 8 = 3 := by
    rw [show (8:ℚ) = 2^3 by norm_num, padicValRat.pow, h2]; norm_num
  have h7 : padicValRat 2 7 = 0 := by simpa using unit_val 2 7 (by decide)
  have h9 : padicValRat 2 9 = 0 := by simpa using unit_val 2 9 (by decide)
  fin_cases i <;> fin_cases j <;> norm_num [poles,V2,h2,h7,h8,h9,padicValRat.neg]

theorem dist3 (i j : Fin 4) : padicValRat 3 (poles i - poles j) = V3 i j := by
  have h2 : padicValRat 3 2 = 0 := by simpa using unit_val 3 2 (by decide)
  have h7 : padicValRat 3 7 = 0 := by simpa using unit_val 3 7 (by decide)
  have h8 : padicValRat 3 8 = 0 := by simpa using unit_val 3 8 (by decide)
  have h9 : padicValRat 3 9 = 2 := by
    have h3 : padicValRat 3 3 = 1 := by simpa using (padicValRat.self (by decide : 1 < 3))
    rw [show (9:ℚ) = 3^2 by norm_num, padicValRat.pow, h3]; norm_num
  fin_cases i <;> fin_cases j <;> norm_num [poles,V3,h2,h7,h8,h9,padicValRat.neg]

theorem dist7 (i j : Fin 4) : padicValRat 7 (poles i - poles j) = V7 i j := by
  have h2 : padicValRat 7 2 = 0 := by simpa using unit_val 7 2 (by decide)
  have h7 : padicValRat 7 7 = 1 := by simpa using (padicValRat.self (by decide : 1 < 7))
  have h8 : padicValRat 7 8 = 0 := by simpa using unit_val 7 8 (by decide)
  have h9 : padicValRat 7 9 = 0 := by simpa using unit_val 7 9 (by decide)
  fin_cases i <;> fin_cases j <;> norm_num [poles,V7,h2,h7,h8,h9,padicValRat.neg]

end Erdos699.Peaks.Eight.FourPoint.Local
