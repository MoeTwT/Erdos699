module

public import Erdos699.EightNeighborCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Total cost for the consecutive poles 4374, 4375 and 49, 50

The contributions are added in prime order. For 49, 50, the fourth
dummy node introduces no denominator at three.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Polynomial Real Slots Nine FourPoint FourPoint.Local Next25
set_option maxHeartbeats 4000000
set_option Elab.async false

def price35 (I J k H b c : ℕ) : ℕ :=
  (I-k)*693147181 +
  Six2061.peak (I*7690286023 - (H*1000)*b) (k*7690286016) +
  Six2061.peak (J*6437751652 - (H*1000)*c) (k*6437751648) +
  (J-k)*1945910150

def price57 (I J k H d c : ℕ) : ℕ :=
  (J-k)*693147181 +
  Six2061.peak (J*3218875826 - (H*1000)*c) (k*3218875824) +
  Six2061.peak (I*3891820300 - (H*1000)*d) (k*3891820298)

theorem denominator_price35 {x y z k H n R : ℕ} {w : Quad} {P : ℚ[X]}
    {m : Fin 4 → ℕ} {col : Fin (k*R) ↪ Fin (k*R+2)}
    (hin : JointSlots.Input n w) (hk : 0 < k) (hR : 0 < R) (hlog : (H:ℝ)*R ≤ log n)
    (hm : 0 < m 0) (h₀ : m 0 = x*R) (h₁ : m 1 = y*R) (h₂ : m 2 = z*R) (h₃ : m 3 = 0)
    (hI : 2*k ≤ x+y) (hJ : 2*k ≤ x+z)
    (hp : ∀ i, (X-C (f35.point i))^(m i) ∣ P-C (target n w.b w i))
    (hq : ((hankel (denominator f35.point m) P (k*R)).submatrix id col).det ≠ 0)
    (hs : ((hankel (denominator f35.point m) P (k*R)).submatrix id col).det.den.primeFactors
      ⊆ {2,3,5,7}) :
    let q := ((hankel (denominator f35.point m) P (k*R)).submatrix id col).det
    1000000000 * log (q.den:ℝ) ≤ (k:ℝ)*R*R *
      (price35 (x+y) (x+z) k H (levels n).b (levels n).c:ℝ) := by
  intro q
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h14 := hin.hn14
  have hn : 0 < n := by omega
  have hc₀ : target n w.b w 0 = 0 := by simp [target,shifts]
  have hc₁ : Bound 3 (depth n 9 3) (target n w.b w 1) := by
    have hw : w.b ≤ 7 := hin.small.2.1
    exact top_bound (n:=n) (p:=3) (x:=n-w.b) (by decide) (by omega) hin.h3
  have hc₂ : Bound 5 (depth n 9 5) (target n w.b w 2) := by
    have hw : w.c ≤ 7 := hin.small.2.2.1
    exact top_bound (n:=n) (p:=5) (x:=n-w.c) (by decide) (by omega) hin.h5
  have hv₂ := minor (p:=2) (e:=1) (A:=0) (left:=true) (f:=f35)
    (valuation (a:=4374) (e:=1) (b:=2187) (by decide) (by decide) (by decide))
    (valuation (a:=4375) (e:=0) (b:=4375) (by decide) (by decide) (by decide))
    hm h₃ hc₀ (integral 2 (n-w.b)) (integral 2 (n-w.c)) hp hq
  change ∃ u : ℕ, u ≤ k*R ∧ (u:ℤ)*(0:ℕ) + ((1:ℕ):ℤ)*u*((u:ℤ)-(m 0+m 1:ℕ)) ≤
    padicValRat 2 q at hv₂
  rw [show m 0 + m 1 = (x+y)*R by rw [h₀,h₁,add_mul]] at hv₂
  have h2 := cost_extra (q:=q) (p:=2) (e:=1) (U:=693147181) (by decide) hI
    (by simpa using Six2061.log_two_bounds.2) hv₂
  have hv₃ := minor (p:=3) (e:=7) (A:=depth n 9 3) (left:=true) (f:=f35)
    (valuation (a:=4374) (e:=7) (b:=2) (by decide) (by decide) (by decide))
    (valuation (a:=4375) (e:=0) (b:=4375) (by decide) (by decide) (by decide))
    hm h₃ hc₀ hc₁ (integral 3 (n-w.c)) hp hq
  change ∃ u : ℕ, u ≤ k*R ∧ (u:ℤ)*(depth n 9 3:ℕ) + ((7:ℕ):ℤ)*u*((u:ℤ)-(m 0+m 1:ℕ)) ≤
    padicValRat 3 q at hv₃
  rw [show m 0 + m 1 = (x+y)*R by rw [h₀,h₁,add_mul]] at hv₃
  have h3 := cost_prime (q:=q) (p:=3) (e:=7) (I:=x+y) (L:=7690286016) (U:=7690286023)
    hn (by decide) hk hR hlog (by decide)
    (by push_cast; linarith only [Real.log_three_gt_d9])
    (by push_cast; linarith only [log_three_upper]) hv₃
  have hv₅ := minor (p:=5) (e:=4) (A:=depth n 9 5) (left:=false) (f:=f35)
    (valuation (a:=4374) (e:=0) (b:=4374) (by decide) (by decide) (by decide))
    (valuation (a:=4375) (e:=4) (b:=7) (by decide) (by decide) (by decide))
    hm h₃ hc₀ (integral 5 (n-w.b)) hc₂ hp hq
  change ∃ u : ℕ, u ≤ k*R ∧ (u:ℤ)*(depth n 9 5:ℕ) + ((4:ℕ):ℤ)*u*((u:ℤ)-(m 0+m 2:ℕ)) ≤
    padicValRat 5 q at hv₅
  rw [show m 0 + m 2 = (x+z)*R by rw [h₀,h₂,add_mul]] at hv₅
  have h5 := cost_prime (q:=q) (p:=5) (e:=4) (I:=x+z) (L:=6437751648) (U:=6437751652)
    hn (by decide) hk hR hlog (by decide)
    (by push_cast; linarith only [log_five_bounds.1])
    (by push_cast; linarith only [log_five_bounds.2]) hv₅
  have hv₇ := minor (p:=7) (e:=1) (A:=0) (left:=false) (f:=f35)
    (valuation (a:=4374) (e:=0) (b:=4374) (by decide) (by decide) (by decide))
    (valuation (a:=4375) (e:=1) (b:=625) (by decide) (by decide) (by decide))
    hm h₃ hc₀ (integral 7 (n-w.b)) (integral 7 (n-w.c)) hp hq
  change ∃ u : ℕ, u ≤ k*R ∧ (u:ℤ)*(0:ℕ) + ((1:ℕ):ℤ)*u*((u:ℤ)-(m 0+m 2:ℕ)) ≤
    padicValRat 7 q at hv₇
  rw [show m 0 + m 2 = (x+z)*R by rw [h₀,h₂,add_mul]] at hv₇
  have h7 := cost_extra (q:=q) (p:=7) (e:=1) (U:=1945910150) (by decide) hJ
    (by simpa using Six2061.log_seven_bounds.2) hv₇
  have he := add_le_add (add_le_add (add_le_add h2 h3) h5) h7
  simp only [Nat.cast_ofNat, ← mul_add] at he
  rw [log_den (q:=q) hs, price35]
  simp only [Nat.cast_add]
  exact he

theorem denominator_price57 {x y z k H n R : ℕ} {w : Quad} {P : ℚ[X]}
    {m : Fin 4 → ℕ} {col : Fin (k*R) ↪ Fin (k*R+2)}
    (hin : JointSlots.Input n w) (hk : 0 < k) (hR : 0 < R) (hlog : (H:ℝ)*R ≤ log n)
    (hm : 0 < m 0) (h₀ : m 0 = x*R) (h₁ : m 1 = y*R) (h₂ : m 2 = z*R) (h₃ : m 3 = 0)
    (hI : 2*k ≤ x+y) (hJ : 2*k ≤ x+z)
    (hp : ∀ i, (X-C (f57.point i))^(m i) ∣ P-C (target n w.d w i))
    (hq : ((hankel (denominator f57.point m) P (k*R)).submatrix id col).det ≠ 0)
    (hs : ((hankel (denominator f57.point m) P (k*R)).submatrix id col).det.den.primeFactors
      ⊆ {2,3,5,7}) :
    let q := ((hankel (denominator f57.point m) P (k*R)).submatrix id col).det
    1000000000 * log (q.den:ℝ) ≤ (k:ℝ)*R*R *
      (price57 (x+y) (x+z) k H (levels n).d (levels n).c:ℝ) := by
  intro q
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h14 := hin.hn14
  have hn : 0 < n := by omega
  have hc₀ : target n w.d w 0 = 0 := by simp [target,shifts]
  have hc₁ : Bound 7 (depth n 9 7) (target n w.d w 1) := by
    have hw : w.d ≤ 7 := hin.small.2.2.2
    exact top_bound (n:=n) (p:=7) (x:=n-w.d) (by decide) (by omega) hin.h7
  have hc₂ : Bound 5 (depth n 9 5) (target n w.d w 2) := by
    have hw : w.c ≤ 7 := hin.small.2.2.1
    exact top_bound (n:=n) (p:=5) (x:=n-w.c) (by decide) (by omega) hin.h5
  have hv₂ := minor (p:=2) (e:=1) (A:=0) (left:=false) (f:=f57)
    (valuation (a:=49) (e:=0) (b:=49) (by decide) (by decide) (by decide))
    (valuation (a:=50) (e:=1) (b:=25) (by decide) (by decide) (by decide))
    hm h₃ hc₀ (integral 2 (n-w.d)) (integral 2 (n-w.c)) hp hq
  change ∃ u : ℕ, u ≤ k*R ∧ (u:ℤ)*(0:ℕ) + ((1:ℕ):ℤ)*u*((u:ℤ)-(m 0+m 2:ℕ)) ≤
    padicValRat 2 q at hv₂
  rw [show m 0 + m 2 = (x+z)*R by rw [h₀,h₂,add_mul]] at hv₂
  have h2 := cost_extra (q:=q) (p:=2) (e:=1) (U:=693147181) (by decide) hJ
    (by simpa using Six2061.log_two_bounds.2) hv₂
  have hv₃ := minor (p:=3) (e:=0) (A:=0) (left:=true) (f:=f57)
    (valuation (a:=49) (e:=0) (b:=49) (by decide) (by decide) (by decide))
    (valuation (a:=50) (e:=0) (b:=50) (by decide) (by decide) (by decide))
    hm h₃ hc₀ (integral 3 (n-w.d)) (integral 3 (n-w.c)) hp hq
  change ∃ u : ℕ, u ≤ k*R ∧ (u:ℤ)*(0:ℕ) + ((0:ℕ):ℤ)*u*((u:ℤ)-(m 0+m 1:ℕ)) ≤
    padicValRat 3 q at hv₃
  rw [show m 0 + m 1 = (x+y)*R by rw [h₀,h₁,add_mul]] at hv₃
  have h3 := cost_extra (q:=q) (p:=3) (e:=0) (U:=0) (by decide) hI
    (by simp) hv₃
  have hv₅ := minor (p:=5) (e:=2) (A:=depth n 9 5) (left:=false) (f:=f57)
    (valuation (a:=49) (e:=0) (b:=49) (by decide) (by decide) (by decide))
    (valuation (a:=50) (e:=2) (b:=2) (by decide) (by decide) (by decide))
    hm h₃ hc₀ (integral 5 (n-w.d)) hc₂ hp hq
  change ∃ u : ℕ, u ≤ k*R ∧ (u:ℤ)*(depth n 9 5:ℕ) + ((2:ℕ):ℤ)*u*((u:ℤ)-(m 0+m 2:ℕ)) ≤
    padicValRat 5 q at hv₅
  rw [show m 0 + m 2 = (x+z)*R by rw [h₀,h₂,add_mul]] at hv₅
  have h5 := cost_prime (q:=q) (p:=5) (e:=2) (I:=x+z) (L:=3218875824) (U:=3218875826)
    hn (by decide) hk hR hlog (by decide)
    (by push_cast; linarith only [log_five_bounds.1])
    (by push_cast; linarith only [log_five_bounds.2]) hv₅
  have hv₇ := minor (p:=7) (e:=2) (A:=depth n 9 7) (left:=true) (f:=f57)
    (valuation (a:=49) (e:=2) (b:=1) (by decide) (by decide) (by decide))
    (valuation (a:=50) (e:=0) (b:=50) (by decide) (by decide) (by decide))
    hm h₃ hc₀ hc₁ (integral 7 (n-w.c)) hp hq
  change ∃ u : ℕ, u ≤ k*R ∧ (u:ℤ)*(depth n 9 7:ℕ) + ((2:ℕ):ℤ)*u*((u:ℤ)-(m 0+m 1:ℕ)) ≤
    padicValRat 7 q at hv₇
  rw [show m 0 + m 1 = (x+y)*R by rw [h₀,h₁,add_mul]] at hv₇
  have h7 := cost_prime (q:=q) (p:=7) (e:=2) (I:=x+y) (L:=3891820298) (U:=3891820300)
    hn (by decide) hk hR hlog (by decide)
    (by push_cast; linarith only [Six2061.log_seven_bounds.1])
    (by push_cast; linarith only [Six2061.log_seven_bounds.2]) hv₇
  have he := add_le_add (add_le_add (add_le_add h2 h3) h5) h7
  simp only [Nat.cast_ofNat, ← mul_add, Nat.mul_zero, Nat.cast_zero, add_zero] at he
  rw [log_den (q:=q) hs, price57]
  simp only [Nat.cast_add]
  exact he

end Erdos699.Peaks.Eight.Hk.Neighbors
