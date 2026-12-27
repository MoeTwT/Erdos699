module

public import Erdos699.EightHkPairBudget
public import Erdos699.EightHkPairPoles
public import Erdos699.EightHkDenominator
import all Erdos699.EightHkLoss
import all Erdos699.EightHkSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Denominator of a minor supported at three poles

There is one quadratic contribution for each active prime. An absent
odd pole has effective pair size zero and hence costs nothing.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Pair
open Real Slots Nine Polynomial FourPoint FourPoint.Local

set_option maxHeartbeats 3400000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

variable {g : Parameters}

def activeTwo (p : Parameters) (a : ℕ) (s : ℝ) : ℝ :=
  s * (p.even * log 8 - p.h * ((a:ℝ)/1000000)) - p.k * log 8 * s^2

private theorem bound_even (p : Parameters) (a : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    1000000000 * activeTwo p a s ≤
      (Six2061.peak (p.even*2079441543 - (p.h*1000)*a) (p.k*2079441540) : ℝ) := by
  have hk := p.hk
  have hl : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_right Six2061.log_two_bounds.2
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.even) hs.1)
  have h₂ := mul_le_mul_of_nonneg_right Six2061.log_two_bounds.1
    (show 0 ≤ p.k*s^2 by positivity)
  have h₃ := Parameters.shifted hs (p.even*2079441543) 0 ((p.h*1000)*a) (p.k*2079441540) (by omega)
  rw [Nat.sub_zero] at h₃
  push_cast at h₃
  unfold activeTwo
  rw [hl]
  linarith only [h₁,h₂,h₃]

private theorem total_price (p : Parameters) (a b d : ℕ) {s t u : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    1000000000 * (activeTwo p a s + p.costThree b t + p.costSeven d u) ≤
      (pairPrice p.even p.three p.seven p.k p.h a b d : ℝ) := by
  have h := add_le_add (add_le_add (bound_even p a hs) (Parameters.bound_three p b ht))
    (Parameters.bound_seven p d hu)
  rw [mul_add,mul_add]
  unfold pairPrice
  simp only [Nat.cast_add]
  exact h

private theorem signed_even {R A a : ℕ} {q : ℚ} (hR : 0 < R)
    (ha : g.budget R a ≤ (A:ℝ)*log 2)
    (h : ∃ u : ℕ, u ≤ g.k*R ∧
      (u:ℤ)*A + ((3:ℕ):ℤ)*u*((u:ℤ)-(g.even*R:ℕ)) ≤ padicValRat 2 q) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, -(padicValRat 2 q : ℝ)*log 2 ≤ g.factor R * activeTwo g a s := by
  have hl : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
  simpa only [activeTwo,hl,Nat.cast_ofNat] using
    Parameters.signed_one (g:=g) (p:=2) (I:=g.even) (e:=3) hR (by decide) (by simpa using ha) h

private theorem cost_even {R A a : ℕ} {D P : ℚ[X]} {col : Fin (g.k*R) ↪ Fin (g.k*R+2)}
    (hR : 0 < R) (ha : g.budget R a ≤ (A:ℝ)*log 2) {s : ℕ}
    (hs : s=g.even*R)
    (hw : ∀ u v : ℕ, Bound 2 (min ((A:ℤ) + 3*(1-(s:ℤ)+u)) 0)
      (atInfinity D P (X^u * (X-C 7)^v)))
    (hn : ((hankel D P (g.k*R)).submatrix id col).det ≠ 0) :
    let q := ((hankel D P (g.k*R)).submatrix id col).det
    ∃ x ∈ Set.Icc (0:ℝ) 1, (q.den.factorization 2:ℝ)*log 2 ≤ g.factor R * activeTwo g a x := by
  subst s
  have h := signed_even hR ha (hankel_single (p:=2) (e:=3) (A:=A) (s:=g.even*R)
    (by simpa only [Nat.cast_ofNat] using hw) hn)
  simpa only [Nat.cast_ofNat] using denominator_of_signed (p:=2) (by decide)
    ((hankel D P (g.k*R)).submatrix id col).det (F:=fun x => g.factor R * activeTwo g a x)
    (by simp [activeTwo]) (by simpa only [Nat.cast_ofNat] using h)

theorem denominator_price {n R : ℕ} {P : ℚ[X]} {col : Fin (g.k*R) ↪ Fin (g.k*R+2)} {w : Quad} {m : Fin 4 → ℕ}
    (hin : JointSlots.Input n w) (hlog : g.h*(R:ℝ) ≤ log n) (hR : 0 < R)
    (hm : 0 < m 0) (he : m 0 + m 2 = g.even*R) (ho : m 1 = 0 ∨ m 3 = 0)
    (ht : (if m 3 = 0 then 0 else m 0 + m 3) = g.three*R)
    (hs : (if m 1 = 0 then 0 else m 0 + m 1) = g.seven*R)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i))
    (hn : ((hankel (denominator poles m) P (g.k*R)).submatrix id col).det ≠ 0)
    (hsupp : ((hankel (denominator poles m) P (g.k*R)).submatrix id col).det.den.primeFactors ⊆
      {2,3,7}) :
    let q := ((hankel (denominator poles m) P (g.k*R)).submatrix id col).det
    1000000000 * log (q.den:ℝ) ≤
      g.factor R * (pairPrice g.even g.three g.seven g.k g.h (levels n).a (levels n).b (levels n).d : ℝ) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by decide) hin.hn14
  obtain ⟨h₂,h₃,h₇⟩ := target_bounds hin
  have h2 := Parameters.depth_budget (g:=g) (p:=2) hn0 (by decide) hlog
  have h3 := Parameters.depth_budget (g:=g) (p:=3) hn0 (by decide) hlog
  have h7 := Parameters.depth_budget (g:=g) (p:=7) hn0 (by decide) hlog
  simp only [Nat.cast_ofNat] at h2 h3 h7
  obtain ⟨x,hx,hx'⟩ := cost_even hR h2 he (Pair.two_bound hm ho hp h₂) hn
  obtain ⟨y,hy,hy'⟩ := Parameters.cost_three hR h3 ht (Pair.three_bound hm hp h₃) hn
  obtain ⟨z,hz,hz'⟩ := Parameters.cost_seven hR h7 hs (Pair.seven_bound hm hp h₇) hn
  have h₁ := add_le_add (add_le_add hx' hy') hz'
  rw [← mul_add, ← mul_add, ← log_den hsupp] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1000000000)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (total_price g _ _ _ hx hy hz) (Parameters.factor_pos hR).le

end Erdos699.Peaks.Eight.Hk.Pair
