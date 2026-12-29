module

public import Erdos699.EightNext25Three
public import Erdos699.EightFourLocalInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three active Hankel poles with consecutive positive nodes

Only the first three orders contribute to the local interpolation problem.
Both positive poles may be composite. The factor chosen at one of them
does not occur in the distance to the other pole.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Polynomial Finset Slots Nine FourPoint FourPoint.Local

set_option maxHeartbeats 2600000
set_option Elab.async false

variable {p n k : ℕ} {w : Quad} {m : Fin 4 → ℕ} {P : ℚ[X]} {c : Fin 4 → ℚ}

structure Frame where
  nodes : Fin 4 → ℕ
  inj : Function.Injective nodes
  zero : nodes 0 = 0
  close : nodes 2 = nodes 1 + 1
  dist : ∀ i j, i ≠ j → (nodes i:ℤ) - nodes j ∣ 1071630000

def f35 : Frame where
  nodes := ![0,4374,4375,4410]
  inj := by unfold Function.Injective; decide +kernel
  zero := rfl
  close := rfl
  dist := by decide +kernel

def f57 : Frame where
  nodes := ![0,49,50,48]
  inj := by unfold Function.Injective; decide +kernel
  zero := rfl
  close := rfl
  dist := by decide +kernel

def Frame.point (f : Frame) (i : Fin 4) : ℚ := f.nodes i

theorem Frame.injective (f : Frame) : Function.Injective f.point :=
  fun _ _ he => f.inj (Nat.cast_injective (R:=ℚ) he)

variable {f : Frame}

private theorem exact_active [Fact p.Prime] {i : Fin 4} {e : ℤ} {V : Fin 4 → ℤ}
    (hi : V i = 0)
    (hv : ∀ j, 0 < m j → padicValRat p (f.point i - f.point j) = V j)
    (he : ∀ j, 0 < m j → V j ≤ e) :
    Exact p (f.point i) e (∑ j, (m j:ℤ) * V j) (away f.point m i) := by
  have hs : ∑ j, (m j:ℤ) * V j = ∑ j ∈ univ.erase i, (m j:ℤ) * V j := by
    rw [sum_erase_eq_sub (mem_univ i), hi, mul_zero, sub_zero]
  rw [hs]
  unfold away
  apply Exact.prod
  intro j hj
  by_cases hm : 0 < m j
  · apply Exact.pow
    have hn : f.point i - f.point j ≠ 0 :=
      sub_ne_zero.mpr (f.injective.ne (mem_erase.mp hj).1.symm)
    refine ⟨Weight.taylor_linear (Or.inr (hv j hm).ge) (he j hm), ?_, ?_⟩
    · simpa only [eval_sub, eval_X, eval_C] using hn
    · rw [eval_sub, eval_X, eval_C, hv j hm]
  · rw [Nat.eq_zero_of_not_pos hm, pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨by rw [taylor_one]; exact Weight.constant (Or.inr (by simp)) _, by simp, by simp⟩

private theorem moments [Fact p.Prime] {x : ℤ} {u v : ℕ}
    (hm : 0 < m 0) (hz : m 3 = 0)
    (hp : ∀ i, (X-C (f.point i))^(m i) ∣ P-C (c i))
    (V : Fin 4 → Fin 4 → ℤ) (E L : Fin 4 → ℤ)
    (hv : ∀ i j, i ≠ 3 → j ≠ 3 → padicValRat p (f.point i - f.point j) = V i j)
    (he : ∀ i, i ≠ 3 → 0 ≤ E i ∧ (i = 0 ∨ E i ≤ V i 0) ∧ ∀ j, j ≠ 3 → V i j ≤ E i)
    (hl : ∀ i, i ≠ 3 → Bound p (L i) (c i))
    (hx : ∀ i, i ≠ 3 →
      x ≤ L i + (u*E i + v*0) - (∑ j, (m j:ℤ)*V i j) - E i * ((m i:ℤ)-1)) :
    Bound p x (atInfinity (denominator f.point m) P (X^u * (X-C 7)^v)) := by
  obtain ⟨R, hd, hr, hs⟩ := Pair.sum_active f.injective hm hp (X^u * (X-C 7)^v)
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
  have ha : Bound p (E i) (f.point i) := by
    rcases he₁ with rfl|hb
    · exact Or.inl (by simp [Frame.point, f.zero])
    · right
      rw [← hv i 0 hi3 (by decide), show f.point 0 = 0 by simp [Frame.point, f.zero], sub_zero] at hb
      exact hb
  have hb : Bound p 0 (f.point i - 7) := by
    have h (a : ℤ) : Bound p 0 a := Or.inr (by rw [padicValRat.of_int]; exact Int.natCast_nonneg _)
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Frame.point] using
      h ((f.nodes i:ℤ)-7)
  apply (local_coefficient H.weight H.ne H.valuation
    (weighted_power (u:=u) (v:=v) (hl i hi3) ha hb le_rfl he₀) (hr i) hi).weaken
  rw [Int.ofNat_sub hmi, Nat.cast_one]
  exact hx i hi3

def paired (e : ℕ) (left : Bool) : Fin 4 → Fin 4 → ℤ :=
  if left then ![![0,e,0,0], ![e,0,0,0], ![0,0,0,0], ![0,0,0,0]]
  else ![![0,0,e,0], ![0,0,0,0], ![e,0,0,0], ![0,0,0,0]]

private theorem distances [Fact p.Prime] {e : ℕ} {left : Bool}
    (h₁ : padicValRat p (f.point 1) = if left then (e : ℤ) else 0)
    (h₂ : padicValRat p (f.point 2) = if left then 0 else (e : ℤ))
    (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) :
    padicValRat p (f.point i - f.point j) = paired e left i j := by
  have hx : f.point 0 = 0 := by simp [Frame.point, f.zero]
  have h21 : f.point 2 - f.point 1 = 1 := by simp [Frame.point, f.close]
  have h12 : f.point 1 - f.point 2 = -1 := by rw [← neg_sub, h21]
  cases left <;> fin_cases i <;> fin_cases j <;>
    first | exact (hi rfl).elim | exact (hj rfl).elim |
      simp [paired, hx, h₁, h₂, h21, h12, padicValRat.neg]

theorem minor [Fact p.Prime] {e A : ℕ} {left : Bool}
    (h₁ : padicValRat p (f.point 1) = if left then (e : ℤ) else 0)
    (h₂ : padicValRat p (f.point 2) = if left then 0 else (e : ℤ))
    (hm : 0 < m 0) (hz : m 3 = 0) (hc : c 0 = 0)
    (h1 : Bound p (if left then (A : ℤ) else 0) (c 1))
    (h2 : Bound p (if left then 0 else (A : ℤ)) (c 2))
    (hp : ∀ i, (X-C (f.point i))^(m i) ∣ P-C (c i)) {col : Fin k ↪ Fin (k+2)}
    (hn : ((hankel (denominator f.point m) P k).submatrix id col).det ≠ 0) :
    ∃ u : ℕ, u ≤ k ∧ (u:ℤ)*A + (e:ℤ)*u*((u:ℤ)-(m 0+m (if left then 1 else 2):ℕ)) ≤
      padicValRat p ((hankel (denominator f.point m) P k).submatrix id col).det := by
  apply hankel_single (p:=p) (e:=e) (A:=A) (s:=m 0+m (if left then 1 else 2)) _ hn
  intro u v
  refine moments hm hz hp (paired e left)
    (if left then ![e,e,0,0] else ![e,0,e,0])
    (if left then ![A,A,0,0] else ![A,0,A,0]) (distances h₁ h₂) ?_ ?_ ?_
  · intro i hi
    cases left <;> fin_cases i <;> simp [paired] at hi ⊢ <;>
      intro j hj <;> fin_cases j <;> simp at hj ⊢
  · intro i hi
    cases left <;> fin_cases i <;>
      first | exact Or.inl hc | exact h1 | exact h2 | exact (hi rfl).elim
  · intro i hi
    cases left <;> fin_cases i <;> simp [paired, Fin.sum_univ_four] at hi ⊢ <;>
      left <;> linarith

end Erdos699.Peaks.Eight.Hk.Neighbors
