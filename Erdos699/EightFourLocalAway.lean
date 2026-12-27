module

public import Erdos699.EightFourParts
public import Erdos699.EightFourLocalCoeff
public import Erdos699.EightFourLocalHankel
import Mathlib.Tactic.Ring

/-!
# The local contribution from a pole

At a pole, the slope of a coefficient estimate only has to dominate
the valuations of the distances to the other three poles.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Finset
variable {p : ℕ} {x y z e : ℤ} {a c : ℚ} {A B : ℚ[X]}
set_option maxHeartbeats 2000000

theorem Weight.constant (hc : Bound p z c) (e : ℤ) : Weight p e z (C c) := by
  intro i
  cases i with
  | zero => simpa using hc
  | succ i => left; simp

structure Exact (p : ℕ) (a : ℚ) (e x : ℤ) (A : ℚ[X]) : Prop where
  weight : Weight p e x (taylor a A)
  ne : A.eval a ≠ 0
  valuation : padicValRat p (A.eval a) = x

variable [Fact p.Prime]

theorem Exact.mul (ha : Exact p a e x A) (hb : Exact p a e y B) : Exact p a e (x+y) (A*B) where
  weight := by rw [taylor_mul]; exact ha.weight.mul hb.weight
  ne := by rw [eval_mul]; exact mul_ne_zero ha.ne hb.ne
  valuation := by rw [eval_mul, padicValRat.mul ha.ne hb.ne, ha.valuation, hb.valuation]

theorem Exact.pow (ha : Exact p a e x A) (n : ℕ) : Exact p a e (n*x) (A^n) where
  weight := by rw [taylor_pow]; exact ha.weight.pow n
  ne := by rw [eval_pow]; exact pow_ne_zero _ ha.ne
  valuation := by rw [eval_pow,padicValRat.pow,ha.valuation]

theorem Exact.prod {s : Finset (Fin 4)} {f : Fin 4 → ℚ[X]} {v : Fin 4 → ℤ}
    (h : ∀ i ∈ s, Exact p a e (v i) (f i)) :
    Exact p a e (∑ i ∈ s, v i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,prod_empty]
    exact ⟨by rw [taylor_one]; exact Weight.constant (Or.inr (by simp)) _,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

variable {m : Fin 4 → ℕ} {P : ℚ[X]} {n : ℕ}

def penalty (p : ℕ) (m : Fin 4 → ℕ) (i : Fin 4) : ℤ :=
  ∑ j ∈ univ.erase i, (m j : ℤ) * padicValRat p (poles i - poles j)

theorem exact_away {i : Fin 4} (he : ∀ j, j ≠ i → padicValRat p (poles i - poles j) ≤ e) :
    Exact p (poles i) e (penalty p m i) (away poles m i) := by
  unfold penalty away
  apply Exact.prod
  intro j hj
  apply Exact.pow
  have hn : poles i - poles j ≠ 0 :=
    sub_ne_zero.mpr (poles_injective.ne (mem_erase.mp hj).1.symm)
  refine ⟨Weight.taylor_linear (Or.inr le_rfl) (he j (mem_erase.mp hj).1),?_,?_⟩
  · simpa only [eval_sub,eval_X,eval_C] using hn
  · rw [eval_sub,eval_X,eval_C]

theorem atInfinity_bound (hm : ∀ i, 0 < m i)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i)) {Q : ℚ[X]}
    (h : ∀ i : Fin 4, ∃ e z : ℤ, (∀ j, j ≠ i → padicValRat p (poles i - poles j) ≤ e) ∧
      Weight p e z (taylor (poles i) (C (values n i)*Q)) ∧
      x ≤ z - penalty p m i - e * ((m i - 1 : ℕ):ℤ)) :
    Bound p x (atInfinity (denominator poles m) P Q) := by
  obtain ⟨R, hd, hr, hs⟩ := sum_parts poles_injective hm hp Q
  rw [atInfinity_apply,hs]
  apply Bound.sum
  intro i _
  obtain ⟨e,z,he,hz,hval⟩ := h i
  have H := exact_away (m:=m) he
  exact (local_coefficient H.weight H.ne H.valuation hz (hr i) (hd i)).weaken hval

theorem weighted_power {u v : ℕ} (hc : Bound p z c)
    (hx : Bound p x a) (hy : Bound p y (a-7)) (he : x ≤ e) (hf : y ≤ e) :
    Weight p e (z + (u*x + v*y)) (taylor a (C c * (X^u * (X-C 7)^v))) := by
  rw [taylor_mul, taylor_C, taylor_mul, taylor_pow, taylor_pow]
  have h₁ : Weight p e x (taylor a X) := by
    simpa only [map_zero, sub_zero] using
      (Weight.taylor_linear (a:=a) (b:=0) (by simpa using hx) he)
  exact (Weight.constant hc _).mul ((h₁.pow u).mul ((Weight.taylor_linear hy hf).pow v))

end Erdos699.Peaks.Eight.FourPoint.Local
