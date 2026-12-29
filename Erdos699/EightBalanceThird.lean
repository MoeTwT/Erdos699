module

public import Erdos699.EightBalanceScan
public import Erdos699.EightFiveDerivative
import all Erdos699.EightFiveInterpolation
import Mathlib.Tactic.Ring

/-!
# Interpolating the third anchor on row two

For W = (X-3)(X-4)(X-6)(X-7), 10080/W(2) = 252. The same scaled
quotient as on the other rows recovers the missing equation at X = 2.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Balance
open Finset MvPolynomial FiveScan

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem certificate_two : ∀ i ∈ range 6,
    252*(2:ℤ)^i - (840*3^i + (-840)*4^i + 420*6^i + (-168)*7^i) = q 2 i := by
  decide +kernel

private theorem quotient_two {F : Biv} (hF : F.totalDegree ≤ 5) (s : ℤ) :
    252 * eval ![2,s] F - (840 * eval ![3,s] F + (-840) * eval ![4,s] F +
      420 * eval ![6,s] F + (-168) * eval ![7,s] F) = quotient F 2 s := by
  simp only [eval_xy_sum,quotient,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have h := mem_indices.mp (support_le hF hd)
  rw [← certificate_two (d 0) (mem_range.mpr (by omega))]
  ring

theorem third_anchor {F : Biv} {K : ℤ} {A B C D : Roots} {u v : ℕ}
    (hF : F.totalDegree ≤ 5) (hk : K ≠ 0)
    (ha : ∀ y : ℤ, eval ![3,y] F = K * A.val y)
    (hb : ∀ y : ℤ, eval ![4,y] F = K * B.val y)
    (hc : ∀ y : ℤ, eval ![6,y] F = K * C.val y)
    (hd : ∀ y : ℤ, eval ![7,y] F = K * D.val y)
    (hz : eval ![0,0] F = 0) (hu : eval ![1,(u:ℤ)] F = 0)
    (hv : eval ![2,(v:ℤ)] F = 0)
    (hA : ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < A.labels.count s →
      (shiftAt ![3,(s:ℤ)] F).coeff d = 0)
    (hrep : 1 < A.labels.count (1+u)) : third A B C D u v := by
  have h0 : quotient F 0 0 = -(K * V0 A B C D 0) := by
    rw [← quotient_eval hF (by decide)]
    simp only [weights,Nat.cast_zero,hz,ha,hb,hc,hd,V0]
    ring
  have h1 : quotient F 1 u = -(K * V1 A B C D u) := by
    rw [← quotient_eval hF (by decide)]
    simp only [weights,Nat.cast_one,hu,ha,hb,hc,hd,V1]
    ring
  have h2 : quotient F 2 v = -(K * V2 A B C D v) := by
    rw [← quotient_two hF, hv,ha,hb,hc,hd,V2]
    ring
  let s := 1+u
  have hs : eval ![3,(s:ℤ)] F = 0 := by
    rw [← shiftAt_constant]
    apply hA
    simp only [zero_apply]
    exact Nat.zero_lt_of_lt hrep
  have hx : (shiftAt ![3,(s:ℤ)] F).coeff (expPair 1 0) = 0 := by
    apply hA
    simpa only [expPair_zero,expPair_one,Nat.add_zero] using hrep
  have h3 : quotient F 3 s = -(K * Vt A B C D 3 s) := by
    rw [← quotient_eval hF (by decide)]
    simp only [weights,Nat.cast_ofNat,hx,hs,hb,hc,hd,Vt,V3]
    ring
  have e2 : K * (V2 A B C D v - 2*V1 A B C D u + V0 A B C D 0) +
      ((v:ℤ)-2*u)*slope F = 0 := by
    have ht := affine_quotient hF 2 v u
    rw [Nat.cast_ofNat] at ht
    rw [← ht,h2,h1,h0]
    ring
  have e3 : K * (equation A B C D u (3,s)).1 +
      (equation A B C D u (3,s)).2 * slope F = 0 := by
    simp only [equation]
    rw [← affine_quotient hF 3 s u,h3,h1,h0]
    ring
  unfold third
  dsimp only
  apply mul_left_cancel₀ hk
  rw [← mul_assoc, ← mul_assoc K, eq_neg_of_add_eq_zero_left e3, eq_neg_of_add_eq_zero_left e2]
  unfold s
  ring

end Erdos699.Peaks.Eight.Quint.Balance
