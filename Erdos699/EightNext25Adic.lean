module

public import Erdos699.EightNext25Three
public import Erdos699.EightFourLocalInput
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Local estimates at 2 and 5 for the nodes 0, 125 and 128

At 2 the pair meeting zero has depth seven, and at 5 it has depth three.
The isolated pole gives an integral contribution in either case. The node
120 has order zero, so its distances never enter the slope condition.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Polynomial Finset Slots Nine FourPoint FourPoint.Local

set_option maxHeartbeats 2600000
set_option Elab.async false

variable {p n k : ℕ} {w : Quad} {m : Fin 4 → ℕ} {P : ℚ[X]} {c : Fin 4 → ℚ}

private theorem exact_active [Fact p.Prime] {i : Fin 4} {e : ℤ} {V : Fin 4 → ℤ}
    (hi : V i = 0)
    (hv : ∀ j, 0 < m j → padicValRat p (t25 i - t25 j) = V j)
    (he : ∀ j, 0 < m j → V j ≤ e) :
    Exact p (t25 i) e (∑ j, (m j:ℤ) * V j) (away t25 m i) := by
  have hs : ∑ j, (m j:ℤ) * V j = ∑ j ∈ univ.erase i, (m j:ℤ) * V j := by
    rw [sum_erase_eq_sub (mem_univ i), hi, mul_zero, sub_zero]
  rw [hs]
  unfold away
  apply Exact.prod
  intro j hj
  by_cases hm : 0 < m j
  · apply Exact.pow
    have hn : t25 i - t25 j ≠ 0 :=
      sub_ne_zero.mpr (t25_injective.ne (mem_erase.mp hj).1.symm)
    refine ⟨Weight.taylor_linear (Or.inr (hv j hm).ge) (he j hm), ?_, ?_⟩
    · simpa only [eval_sub, eval_X, eval_C] using hn
    · rw [eval_sub, eval_X, eval_C, hv j hm]
  · rw [Nat.eq_zero_of_not_pos hm, pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨by rw [taylor_one]; exact Weight.constant (Or.inr (by simp)) _, by simp, by simp⟩

private theorem moments [Fact p.Prime] {x : ℤ} {u v : ℕ}
    (hm : 0 < m 0) (hz : m 3 = 0)
    (hp : ∀ i, (X-C (t25 i))^(m i) ∣ P-C (c i))
    (V : Fin 4 → Fin 4 → ℤ) (E L : Fin 4 → ℤ)
    (hv : ∀ i j, i ≠ 3 → j ≠ 3 → padicValRat p (t25 i - t25 j) = V i j)
    (he : ∀ i, i ≠ 3 → 0 ≤ E i ∧ (i = 0 ∨ E i ≤ V i 0) ∧ ∀ j, j ≠ 3 → V i j ≤ E i)
    (hl : ∀ i, i ≠ 3 → Bound p (L i) (c i))
    (hx : ∀ i, i ≠ 3 →
      x ≤ L i + (u*E i + v*0) - (∑ j, (m j:ℤ)*V i j) - E i * ((m i:ℤ)-1)) :
    Bound p x (atInfinity (denominator t25 m) P (X^u * (X-C 7)^v)) := by
  obtain ⟨R, hd, hr, hs⟩ := Pair.sum_active t25_injective hm hp (X^u * (X-C 7)^v)
  rw [atInfinity_apply, hs]
  apply Bound.sum
  intro i _
  rcases hd i with hi|hi
  · left
    rw [hi, coeff_zero]
  have active (j : Fin 4) (hj : 0 < m j) : j ≠ 3 := fun h => by subst j; omega
  have hmi := Nat.zero_lt_of_lt hi
  have hi3 := active i hmi
  obtain ⟨he₀,he₁,he₂⟩ := he i hi3
  have hii : V i i = 0 := by rw [← hv i i hi3 hi3, sub_self]; simp
  have H := exact_active (m:=m) (p:=p) hii (fun j hj => hv i j hi3 (active j hj))
    (fun j hj => he₂ j (active j hj))
  have ha : Bound p (E i) (t25 i) := by
    rcases he₁ with rfl|hb
    · exact Or.inl rfl
    · right
      rw [← hv i 0 hi3 (by decide), show t25 0 = 0 from rfl, sub_zero] at hb
      exact hb
  have hb : Bound p 0 (t25 i - 7) := by
    have h (a : ℤ) : Bound p 0 a := Or.inr (by rw [padicValRat.of_int]; exact Int.natCast_nonneg _)
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, nodes25_cast] using
      h ((nodes25 i:ℤ)-7)
  apply (local_coefficient H.weight H.ne H.valuation
    (weighted_power (u:=u) (v:=v) (hl i hi3) ha hb le_rfl he₀) (hr i) hi).weaken
  rw [Int.ofNat_sub hmi, Nat.cast_one]
  exact hx i hi3

private def v2 : Fin 4 → Fin 4 → ℤ :=
  ![![0,0,7,0], ![0,0,0,0], ![7,0,0,0], ![0,0,0,0]]

private def v5 : Fin 4 → Fin 4 → ℤ :=
  ![![0,3,0,0], ![3,0,0,0], ![0,0,0,0], ![0,0,0,0]]

private theorem unit_val (p a : ℕ) (h : ¬ p ∣ a) : padicValRat p a = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd h, Nat.cast_zero]

private theorem dist2 (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) :
    padicValRat 2 (t25 i - t25 j) = v2 i j := by
  have h2 : padicValRat 2 2 = 1 := by simpa using padicValRat.self (by decide : 1 < 2)
  have h128 : padicValRat 2 128 = 7 := by
    rw [show (128:ℚ) = 2^7 by norm_num, padicValRat.pow, h2]
    norm_num
  have h125 : padicValRat 2 125 = 0 := by simpa using unit_val 2 125 (by decide)
  have h3 : padicValRat 2 3 = 0 := by simpa using unit_val 2 3 (by decide)
  fin_cases i <;> fin_cases j <;>
    first | exact (hi rfl).elim | exact (hj rfl).elim | norm_num [t25,v2,h3,h125,h128,padicValRat.neg]

private theorem dist5 (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) :
    padicValRat 5 (t25 i - t25 j) = v5 i j := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : padicValRat 5 5 = 1 := by simpa using padicValRat.self (by decide : 1 < 5)
  have h125 : padicValRat 5 125 = 3 := by
    rw [show (125:ℚ) = 5^3 by norm_num, padicValRat.pow, h5]
    norm_num
  have h128 : padicValRat 5 128 = 0 := by simpa using unit_val 5 128 (by decide)
  have h3 : padicValRat 5 3 = 0 := by simpa using unit_val 5 3 (by decide)
  fin_cases i <;> fin_cases j <;>
    first | exact (hi rfl).elim | exact (hj rfl).elim | norm_num [t25,v5,h3,h125,h128,padicValRat.neg]

theorem moments_two {A : ℕ} (hm : 0 < m 0) (hz : m 3 = 0)
    (hc : c 0 = 0) (h1 : Bound 2 0 (c 1)) (h2 : Bound 2 A (c 2))
    (hp : ∀ i, (X-C (t25 i))^(m i) ∣ P-C (c i)) (u v : ℕ) :
    Bound 2 (min ((A:ℤ) + 7*(1-((m 0+m 2:ℕ):ℤ)+u)) 0)
      (atInfinity (denominator t25 m) P (X^u * (X-C 7)^v)) := by
  refine moments hm hz hp v2 ![7,0,7,0] ![A,0,A,0] dist2 (by decide) ?_ ?_
  · intro i hi
    fin_cases i
    · exact Or.inl hc
    · exact h1
    · exact h2
    · exact (hi rfl).elim
  · intro i hi
    fin_cases i <;> simp [v2, Fin.sum_univ_four] at hi ⊢ <;> omega

theorem moments_five {A : ℕ} (hm : 0 < m 0) (hz : m 3 = 0)
    (hc : c 0 = 0) (h1 : Bound 5 A (c 1)) (h2 : Bound 5 0 (c 2))
    (hp : ∀ i, (X-C (t25 i))^(m i) ∣ P-C (c i)) (u v : ℕ) :
    Bound 5 (min ((A:ℤ) + 3*(1-((m 0+m 1:ℕ):ℤ)+u)) 0)
      (atInfinity (denominator t25 m) P (X^u * (X-C 7)^v)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine moments hm hz hp v5 ![3,3,0,0] ![A,A,0,0] dist5 (by decide) ?_ ?_
  · intro i hi
    fin_cases i
    · exact Or.inl hc
    · exact h1
    · exact h2
    · exact (hi rfl).elim
  · intro i hi
    fin_cases i <;> simp [v5, Fin.sum_univ_four] at hi ⊢ <;> omega

private theorem integral (p a : ℕ) : Bound p 0 a := by
  right
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _

theorem minor_two (hin : JointSlots.Input n w) (hm : 0 < m 0) (hz : m 3 = 0)
    (hc : c 0 = 0) (h1 : c 1 = ((n-w.c:ℕ):ℚ)) (h2 : c 2 = ((n-w.a:ℕ):ℚ))
    (hp : ∀ i, (X-C (t25 i))^(m i) ∣ P-C (c i)) {col : Fin k ↪ Fin (k+2)}
    (hn : ((hankel (denominator t25 m) P k).submatrix id col).det ≠ 0) :
    ∃ u : ℕ, u ≤ k ∧ (u:ℤ)*depth n 9 2 + ((7:ℕ):ℤ)*u*((u:ℤ)-(m 0+m 2:ℕ)) ≤
      padicValRat 2 ((hankel (denominator t25 m) P k).submatrix id col).det := by
  have h14 := hin.hn14
  have ha : w.a ≤ 7 := hin.small.1
  have hb : Bound 2 (depth n 9 2) (c 2) := by
    rw [h2]
    exact top_bound (n:=n) (p:=2) (by decide) (by omega) hin.h2
  exact hankel_single (p:=2) (e:=7) (A:=depth n 9 2) (s:=m 0+m 2)
    (moments_two hm hz hc (by rw [h1]; exact integral _ _) hb hp) hn

theorem minor_five (hin : JointSlots.Input n w) (hm : 0 < m 0) (hz : m 3 = 0)
    (hc : c 0 = 0) (h1 : c 1 = ((n-w.c:ℕ):ℚ)) (h2 : c 2 = ((n-w.a:ℕ):ℚ))
    (hp : ∀ i, (X-C (t25 i))^(m i) ∣ P-C (c i)) {col : Fin k ↪ Fin (k+2)}
    (hn : ((hankel (denominator t25 m) P k).submatrix id col).det ≠ 0) :
    ∃ u : ℕ, u ≤ k ∧ (u:ℤ)*depth n 9 5 + ((3:ℕ):ℤ)*u*((u:ℤ)-(m 0+m 1:ℕ)) ≤
      padicValRat 5 ((hankel (denominator t25 m) P k).submatrix id col).det := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h14 := hin.hn14
  have hc' : w.c ≤ 7 := hin.small.2.2.1
  have hb : Bound 5 (depth n 9 5) (c 1) := by
    rw [h1]
    exact top_bound (n:=n) (p:=5) (by decide) (by omega) hin.h5
  exact hankel_single (p:=5) (e:=3) (A:=depth n 9 5) (s:=m 0+m 1)
    (moments_five hm hz hc hb (by rw [h2]; exact integral _ _) hp) hn

end Erdos699.Peaks.Eight.Hk.Next25
