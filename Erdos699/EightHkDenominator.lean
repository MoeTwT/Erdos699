module

public import Erdos699.EightHkPoles
public import Erdos699.EightHkSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Whole denominator estimate for arbitrary pair sizes

The integer price is computed on the three lower exponents of the row.
The nonzero minor and the support of its denominator must be the same
ones that give the good-prime numerator estimate.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Parameters
open Real Slots Nine Polynomial FourPoint FourPoint.Local
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

variable {g : Parameters} {R A B E a b d : ℕ} {D P : ℚ[X]}
  {col : Fin (g.k*R) ↪ Fin (g.k*R+2)}

theorem cost_two (hR : 0 < R) (ha : g.budget R a ≤ (A:ℝ)*log 2) {s t : ℕ}
    (hs : s=g.even*R) (ht : t=g.odd*R)
    (hw : ∀ u v : ℕ, Bound 2 (min ((A:ℤ) + 3*(1-(s:ℤ)+u)) (1-(t:ℤ)+v))
      (atInfinity D P (X^u * (X-C 7)^v)))
    (hn : ((hankel D P (g.k*R)).submatrix id col).det ≠ 0) :
    let q := ((hankel D P (g.k*R)).submatrix id col).det
    ∃ x ∈ Set.Icc (0:ℝ) 1, (q.den.factorization 2:ℝ)*log 2 ≤ g.factor R * g.costTwo a x := by
  subst s t
  have h := signed_two hR ha (hankel_two hw hn)
  have hz : 0 ≤ g.factor R * g.costTwo a 0 := by
    apply mul_nonneg (factor_pos hR).le
    have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
    have hh := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).2 g.hkodd) h₂
    unfold costTwo
    linarith only [hh]
  simpa only [Nat.cast_ofNat] using denominator_of_signed (p:=2) (by decide)
    ((hankel D P (g.k*R)).submatrix id col).det (F:=fun x => g.factor R * g.costTwo a x) hz
    (by simpa only [Nat.cast_ofNat] using h)

theorem cost_three (hR : 0 < R) (hb : g.budget R b ≤ (B:ℝ)*log 3) {s : ℕ}
    (hs : s=g.three*R)
    (hw : ∀ u v : ℕ, Bound 3 (min ((B:ℤ) + 2*(1-(s:ℤ)+u)) 0)
      (atInfinity D P (X^u * (X-C 7)^v)))
    (hn : ((hankel D P (g.k*R)).submatrix id col).det ≠ 0) :
    let q := ((hankel D P (g.k*R)).submatrix id col).det
    ∃ x ∈ Set.Icc (0:ℝ) 1, (q.den.factorization 3:ℝ)*log 3 ≤ g.factor R * g.costThree b x := by
  subst s
  have h := signed_three hR hb (hankel_single (p:=3) (e:=2) (A:=B) (s:=g.three*R)
    (by simpa only [Nat.cast_ofNat] using hw) hn)
  simpa only [Nat.cast_ofNat] using denominator_of_signed (p:=3) (by decide)
    ((hankel D P (g.k*R)).submatrix id col).det (F:=fun x => g.factor R * g.costThree b x)
    (by simp [costThree]) (by simpa only [Nat.cast_ofNat] using h)

theorem cost_seven (hR : 0 < R) (hd : g.budget R d ≤ (E:ℝ)*log 7) {s : ℕ}
    (hs : s=g.seven*R)
    (hw : ∀ u v : ℕ, Bound 7 (min ((E:ℤ) + (1-(s:ℤ)+u)) 0)
      (atInfinity D P (X^u * (X-C 7)^v)))
    (hn : ((hankel D P (g.k*R)).submatrix id col).det ≠ 0) :
    let q := ((hankel D P (g.k*R)).submatrix id col).det
    ∃ x ∈ Set.Icc (0:ℝ) 1, (q.den.factorization 7:ℝ)*log 7 ≤ g.factor R * g.costSeven d x := by
  subst s
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := signed_seven hR hd (hankel_single (p:=7) (e:=1) (A:=E) (s:=g.seven*R)
    (by simpa only [Nat.cast_one, one_mul] using hw) hn)
  simpa only [Nat.cast_ofNat] using denominator_of_signed (p:=7) (by decide)
    ((hankel D P (g.k*R)).submatrix id col).det (F:=fun x => g.factor R * g.costSeven d x)
    (by simp [costSeven]) (by simpa only [Nat.cast_ofNat] using h)

theorem denominator_price {n : ℕ} {w : Quad} {m : Fin 4 → ℕ}
    (hin : JointSlots.Input n w) (hlog : g.h*(R:ℝ) ≤ log n) (hR : 0 < R)
    (hm : ∀ i, 0 < m i) (he : m 0 + m 2 = g.even*R) (ho : m 1 + m 3 = g.odd*R)
    (ht : m 0 + m 3 = g.three*R) (hs : m 0 + m 1 = g.seven*R)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i))
    (hn : ((hankel (denominator poles m) P (g.k*R)).submatrix id col).det ≠ 0)
    (hsupp : ((hankel (denominator poles m) P (g.k*R)).submatrix id col).det.den.primeFactors ⊆
      {2,3,7}) :
    let q := ((hankel (denominator poles m) P (g.k*R)).submatrix id col).det
    1000000000 * log (q.den:ℝ) ≤
      g.factor R * (g.price (levels n).a (levels n).b (levels n).d : ℝ) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by decide) hin.hn14
  obtain ⟨h₂,h₃,h₇⟩ := target_bounds hin
  have h2 := depth_budget (g:=g) (p:=2) hn0 (by decide) hlog
  have h3 := depth_budget (g:=g) (p:=3) hn0 (by decide) hlog
  have h7 := depth_budget (g:=g) (p:=7) hn0 (by decide) hlog
  simp only [Nat.cast_ofNat] at h2 h3 h7
  obtain ⟨x,hx,hx'⟩ := cost_two hR h2 he ho (Hk.two_bound hm hp h₂) hn
  obtain ⟨y,hy,hy'⟩ := cost_three hR h3 ht (Hk.three_bound hm hp h₃) hn
  obtain ⟨z,hz,hz'⟩ := cost_seven hR h7 hs (Hk.seven_bound hm hp h₇) hn
  have h₁ := add_le_add (add_le_add hx' hy') hz'
  rw [← mul_add, ← mul_add, ← log_den hsupp] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1000000000)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.bound _ _ _ hx hy hz) (factor_pos hR).le

end Erdos699.Peaks.Eight.Hk.Parameters
