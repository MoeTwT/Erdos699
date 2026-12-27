module

public import Erdos699.EightHkNumerator
public import Erdos699.EightFourLocalInput
import all Erdos699.EightFourLocalTable
import Mathlib.Tactic.FinCases

/-!
# Local bounds for every placement and all pole multiplicities

The pole at zero has prescribed value zero. The other three use the
actual shifted integers belonging to the primes 7, 2 and 3.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk
open Polynomial Finset Slots Nine FourPoint FourPoint.Local
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

variable {n p : ℕ} {w : Quad} {m : Fin 4 → ℕ} {P : ℚ[X]}

private theorem integral_target (p n : ℕ) (w : Quad) (i : Fin 4) :
    Bound p 0 (target n w i) := by
  right
  rw [target,padicValRat.of_nat]
  exact Int.natCast_nonneg _

private theorem atInfinity_bound [Fact p.Prime] {x : ℤ} (hm : ∀ i, 0 < m i)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i)) {Q : ℚ[X]}
    (h : ∀ i : Fin 4, ∃ e z : ℤ, (∀ j, j ≠ i → padicValRat p (poles i - poles j) ≤ e) ∧
      Weight p e z (taylor (poles i) (C (target n w i)*Q)) ∧
      x ≤ z - penalty p m i - e * ((m i - 1 : ℕ):ℤ)) :
    Bound p x (atInfinity (denominator poles m) P Q) := by
  obtain ⟨R, hd, hr, hs⟩ := sum_parts poles_injective hm hp Q
  rw [atInfinity_apply,hs]
  apply Bound.sum
  intro i _
  obtain ⟨e,z,he,hz,hval⟩ := h i
  have H := exact_away (m:=m) he
  exact (local_coefficient H.weight H.ne H.valuation hz (hr i) (hd i)).weaken hval

private theorem table_bound [Fact p.Prime] {x : ℤ} {u v : ℕ}
    (hm : ∀ i, 0 < m i) (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i))
    (V : Fin 4 → Fin 4 → ℤ) (E L U T : Fin 4 → ℤ)
    (hv : ∀ i j, padicValRat p (poles i - poles j) = V i j)
    (he : ∀ i j, V i j ≤ E i)
    (hl : ∀ i, Bound p (L i) (target n w i))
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

variable {A : ℕ}

theorem two_bound (hm : ∀ i, 0 < m i)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i))
    (hA : Bound 2 A (target n w 2)) (u v : ℕ) :
    Bound 2 (min ((A:ℤ) + 3*(1-((m 0+m 2:ℕ):ℤ)+u)) (1-((m 1+m 3:ℕ):ℤ)+v))
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  refine table_bound hm hp V2 ![3,1,3,1] ![A,0,A,0] ![3,0,3,0] ![0,1,0,1]
    dist2 (by decide) ?_ (by decide) (by decide) ?_
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact integral_target 2 n w 1
    · exact hA
    · exact integral_target 2 n w 3
  · intro i
    fin_cases i <;> simp [V2, Fin.sum_univ_four] <;> omega

theorem three_bound (hm : ∀ i, 0 < m i)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i))
    (hA : Bound 3 A (target n w 3)) (u v : ℕ) :
    Bound 3 (min ((A:ℤ) + 2*(1-((m 0+m 3:ℕ):ℤ)+u)) 0)
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  refine table_bound hm hp V3 ![2,0,0,2] ![A,0,0,A] ![2,0,0,2] ![0,0,0,0]
    dist3 (by decide) ?_ (by decide) (by decide) ?_
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact integral_target 3 n w 1
    · exact integral_target 3 n w 2
    · exact hA
  · intro i
    fin_cases i <;> simp [V3, Fin.sum_univ_four] <;> omega

theorem seven_bound (hm : ∀ i, 0 < m i)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i))
    (hA : Bound 7 A (target n w 1)) (u v : ℕ) :
    Bound 7 (min ((A:ℤ) + (1-((m 0+m 1:ℕ):ℤ)+u)) 0)
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine table_bound hm hp V7 ![1,1,0,0] ![A,A,0,0] ![1,1,0,0] ![0,0,0,0]
    dist7 (by decide) ?_ (by decide) (by decide) ?_
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact hA
    · exact integral_target 7 n w 2
    · exact integral_target 7 n w 3
  · intro i
    fin_cases i <;> simp [V7, Fin.sum_univ_four] <;> omega

theorem target_bounds (hin : JointSlots.Input n w) :
    Bound 2 (depth n 9 2) (target n w 2) ∧ Bound 3 (depth n 9 3) (target n w 3) ∧
    Bound 7 (depth n 9 7) (target n w 1) := by
  have h14 := hin.hn14
  have ha : w.a ≤ 7 := hin.small.1
  have hb : w.b ≤ 7 := hin.small.2.1
  have hd : w.d ≤ 7 := hin.small.2.2.2
  exact ⟨top_bound (n:=n) (x:=n-w.a) (p:=2) (by decide) (by omega) hin.h2,
    top_bound (n:=n) (x:=n-w.b) (p:=3) (by decide) (by omega) hin.h3,
    top_bound (n:=n) (x:=n-w.d) (p:=7) (by decide) (by omega) hin.h7⟩

end Erdos699.Peaks.Eight.Hk
