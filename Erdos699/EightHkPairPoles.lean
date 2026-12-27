module

public import Erdos699.EightHkPairParts
public import Erdos699.EightHkPoles
import all Erdos699.EightFourLocalTable
import Mathlib.Tactic.FinCases

/-!
# Local coefficients at the three active poles

There is no penalty for the distance to a point with order zero.
In particular, only the poles at zero and eight cost anything at two.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Pair
open Polynomial Finset Slots Nine FourPoint FourPoint.Local

set_option maxHeartbeats 3400000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

variable {n p : ℕ} {w : Quad} {m : Fin 4 → ℕ} {P : ℚ[X]}

private theorem exact_active [Fact p.Prime] {e : ℤ} {i : Fin 4} (he : ∀ j, j ≠ i → 0 < m j → padicValRat p (poles i - poles j) ≤ e) :
    Exact p (poles i) e (penalty p m i) (away poles m i) := by
  unfold penalty away
  apply Exact.prod
  intro j hj
  by_cases hm : 0 < m j
  · apply Exact.pow
    have hn : poles i - poles j ≠ 0 :=
      sub_ne_zero.mpr (poles_injective.ne (mem_erase.mp hj).1.symm)
    refine ⟨Weight.taylor_linear (Or.inr le_rfl) (he j (mem_erase.mp hj).1 hm),?_,?_⟩
    · simpa only [eval_sub,eval_X,eval_C] using hn
    · rw [eval_sub,eval_X,eval_C]
  · rw [Nat.eq_zero_of_not_pos hm, pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨by rw [taylor_one]; exact Weight.constant (Or.inr (by simp)) _,by simp,by simp⟩

private theorem integral_target (p n : ℕ) (w : Quad) (i : Fin 4) :
    Bound p 0 (target n w i) := by
  right
  rw [target,padicValRat.of_nat]
  exact Int.natCast_nonneg _

private theorem atInfinity_bound [Fact p.Prime] {x : ℤ} (hm : 0 < m 0)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i)) {Q : ℚ[X]}
    (h : ∀ i : Fin 4, 0 < m i → ∃ e z : ℤ, (∀ j, j ≠ i → 0 < m j → padicValRat p (poles i - poles j) ≤ e) ∧
      Weight p e z (taylor (poles i) (C (target n w i)*Q)) ∧
      x ≤ z - penalty p m i - e * ((m i - 1 : ℕ):ℤ)) :
    Bound p x (atInfinity (denominator poles m) P Q) := by
  obtain ⟨R, hd, hr, hs⟩ := sum_active poles_injective hm hp Q
  rw [atInfinity_apply,hs]
  apply Bound.sum
  intro i _
  rcases hd i with hi|hi
  · left
    rw [hi,coeff_zero]
  obtain ⟨e,z,he,hz,hval⟩ := h i (Nat.zero_lt_of_lt hi)
  have H := exact_active (m:=m) he
  exact (local_coefficient H.weight H.ne H.valuation hz (hr i) hi).weaken hval

private theorem table_bound [Fact p.Prime] {x : ℤ} {u v : ℕ}
    (hm : 0 < m 0) (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i))
    (V : Fin 4 → Fin 4 → ℤ) (E L U T : Fin 4 → ℤ)
    (hv : ∀ i j, padicValRat p (poles i - poles j) = V i j)
    (he : ∀ i j, 0 < m i → 0 < m j → V i j ≤ E i)
    (hl : ∀ i, Bound p (L i) (target n w i))
    (hu : ∀ i, U i ≤ E i ∧ (i = 0 ∨ U i ≤ V i 0))
    (ht : ∀ i, T i ≤ E i ∧ (i = 1 ∨ T i ≤ V i 1))
    (hx : ∀ i, 0 < m i → x ≤ L i + (u*U i + v*T i) - (∑ j, (m j:ℤ)*V i j) - E i * ((m i:ℤ)-1)) :
    Bound p x (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  apply atInfinity_bound hm hp
  intro i hmi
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
  refine ⟨E i,_,fun j _ hj => by rw [hv]; exact he i j hmi hj,
    weighted_power (hl i) ha hb (hu i).1 (ht i).1,?_⟩
  rw [penalty_eq,Int.ofNat_sub hmi,Nat.cast_one]
  simp only [hv]
  exact hx i hmi

variable {A : ℕ}

theorem two_bound (hm : 0 < m 0) (hodd : m 1 = 0 ∨ m 3 = 0)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i))
    (hA : Bound 2 A (target n w 2)) (u v : ℕ) :
    Bound 2 (min ((A:ℤ) + 3*(1-((m 0+m 2:ℕ):ℤ)+u)) 0)
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  refine table_bound hm hp V2 ![3,0,3,0] ![A,0,A,0] ![3,0,3,0] ![0,0,0,0]
    dist2 ?_ ?_ (by decide) (by decide) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [V2] at * <;> omega
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact integral_target 2 n w 1
    · exact hA
    · exact integral_target 2 n w 3
  · intro i hi
    fin_cases i <;> simp [V2, Fin.sum_univ_four] at * <;> omega

theorem three_bound (hm : 0 < m 0)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i))
    (hA : Bound 3 A (target n w 3)) (u v : ℕ) :
    Bound 3 (min ((A:ℤ) + 2*(1-((if m 3 = 0 then 0 else m 0 + m 3 : ℕ):ℤ)+u)) 0)
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  refine table_bound hm hp V3 ![2,0,0,2] ![A+2*((m 0:ℤ)+m 3),0,0,A] ![2,0,0,2] ![0,0,0,0]
    dist3 (fun i j _ _ => (by decide : ∀ i j, V3 i j ≤ ![2,0,0,2] i) i j) ?_ (by decide) (by decide) ?_
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact integral_target 3 n w 1
    · exact integral_target 3 n w 2
    · exact hA
  · intro i hi
    by_cases hz : m 3 = 0 <;> fin_cases i <;>
      simp [V3, Fin.sum_univ_four, hz] at * <;> omega

theorem seven_bound (hm : 0 < m 0)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i))
    (hA : Bound 7 A (target n w 1)) (u v : ℕ) :
    Bound 7 (min ((A:ℤ) + (1-((if m 1 = 0 then 0 else m 0 + m 1 : ℕ):ℤ)+u)) 0)
      (atInfinity (denominator poles m) P (X^u * (X-C 7)^v)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine table_bound hm hp V7 ![1,1,0,0] ![A+((m 0:ℤ)+m 1),A,0,0] ![1,1,0,0] ![0,0,0,0]
    dist7 (fun i j _ _ => (by decide : ∀ i j, V7 i j ≤ ![1,1,0,0] i) i j) ?_ (by decide) (by decide) ?_
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact hA
    · exact integral_target 7 n w 2
    · exact integral_target 7 n w 3
  · intro i hi
    by_cases hz : m 1 = 0 <;> fin_cases i <;>
      simp [V7, Fin.sum_univ_four, hz] at * <;> omega

end Erdos699.Peaks.Eight.Hk.Pair
