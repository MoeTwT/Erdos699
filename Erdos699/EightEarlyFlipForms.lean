module

public import Erdos699.EightAPOdd
import all Erdos699.EightAPOddForms
import all Erdos699.SevenFourDet
import Mathlib.Tactic.LinearCombination

/-!
# Two positive half-integral parameters at odd seeds

Both upper parameters are positive. Their sum equals the sum of the
indices, so the two integral forms have the required order of contact.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Flip
open Polynomial Erdos699.Seven.Four
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem forms {s : OddSeed} (hs : s.good) {A B m k : ℕ}
    (hk : k ≤ A) (he : A+B+1 = m+k) :
    ∃ p q : ℤ, (p:ℚ) = (F (half A) (half B) m).eval (s.t:ℚ) ∧
      (q:ℚ) = (s.y:ℚ)^(2*(A-k)+1) * (F (half B) (half A) k).eval (s.t:ℚ) ∧
      (s.a:ℤ)^(s.e*(2*(A-k))+1) ∣ q ∧
      (s.b:ℤ)^(s.f*(m+k)+1) ∣ p+q ∧ (2:ℤ)^(s.g*(m+k)+1) ∣ p-q := by
  have hab : half A + half B = ((m+k : ℕ):ℚ) := by rw [half_sum,he]
  have hba : half B + half A = ((m+k : ℕ):ℚ) := by rw [add_comm,hab]
  have hf := F_integral (half_int A) hab (Nat.le_add_right m k)
  have hg := F_integral (half_int B) hba (Nat.le_add_left k m)
  have heq : half A - k = half (A-k) := by
    unfold half
    rw [Nat.cast_sub (by omega : k ≤ A)]
    ring
  have hd := match_order (u:=m+k+1) hab (by omega)
  rw [heq] at hd
  obtain ⟨z,hz⟩ := eval_at hd (coeff_int_sub hf (coeff_int_mul (H_int _ _) hg)) s.t
  obtain ⟨r,hr⟩ := eval_at (u:=0) (by rw [pow_zero]; exact one_dvd _) hg s.t
  rw [pow_zero,mul_one] at hr
  obtain ⟨h,hh,h2,hb⟩ := odd_root hs (A-k) (m+k)
  rw [eval_sub,eval_mul,← hh,← hr] at hz
  refine ⟨h*r+z*s.t^(m+k+1), s.y^(2*(A-k)+1)*r, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast
    rw [hz]
    ring
  · push_cast
    rw [hr]
  · have ha := hs.2.2.2.2.2.2.2.2.1
    have h1 := hs.2.2.2.2.2.1
    refine dvd_mul_of_dvd_left ((pow_dvd_pow _ ?_).trans (show (s.a:ℤ)^(s.e*(2*(A-k)+1)) ∣
      s.y^(2*(A-k)+1) by rw [pow_mul]; exact pow_dvd_pow_of_dvd ha _)) _
    rw [Nat.mul_succ]
    omega
  · rw [show h*r+z*s.t^(m+k+1)+s.y^(2*(A-k)+1)*r =
      (h+s.y^(2*(A-k)+1))*r + z*s.t^(m+k+1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_right (OddSeed.factor hs _).2 _)
  · rw [show h*r+z*s.t^(m+k+1)-s.y^(2*(A-k)+1)*r =
      (h-s.y^(2*(A-k)+1))*r + z*s.t^(m+k+1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h2 _)
      (dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans (OddSeed.factor hs _).1) _)

private theorem det_nonzero {y t : ℚ} (ht : 0 < t) (hy : y^2 = 1+4*t) {A B m k : ℕ} (he : A+B+1 = m+k+1) :
    (F (half A) (half B) (m+1)).eval t * (F (half B) (half A) (k+1)).eval t -
      y^2 * (F (half A) (half B) m).eval t * (F (half B) (half A) k).eval t ≠ 0 := by
  have hz : (det (half A) (half B) m k).eval (-1/4) ≠ 0 := by
    rw [det, eval_sub,eval_mul,eval_mul,eval_mul,F_root,F_root,
      show line.eval (-1/4) = 0 by norm_num [line],zero_mul,zero_mul,sub_zero]
    exact mul_ne_zero (half_ne _ _) (half_ne _ _)
  have hd := det_degree (half A) (half B) m k
  have ha : half A + half B = ((m+k+1 : ℕ):ℚ) := by
    rw [half_sum,he]
  suffices (det (half A) (half B) m k).eval t ≠ 0 by
    rwa [det,eval_sub,eval_mul,eval_mul,eval_mul,
      show line.eval t = y^2 by simp only [line,eval_add,eval_one,eval_mul,eval_C,eval_X,hy]] at this
  obtain ⟨q,hq⟩ := det_order ha
  rw [hq] at hz hd ⊢
  have hn : q ≠ 0 := by intro hf; simp [hf] at hz
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn, natDegree_X_pow] at hd
  have hc := eq_C_of_natDegree_le_zero (by omega : q.natDegree ≤ 0)
  rw [eval_mul,eval_pow,eval_X,hc,eval_C] at hz ⊢
  exact mul_ne_zero (by positivity) (right_ne_zero_of_mul hz)


theorem nonzero {y t : ℚ} (ht : 0 < t) (hy : y^2 = 1+4*t)
    {A B m k : ℕ} (hk : k+1 ≤ A) (he : A+B+1 = m+k+1) {c d : ℤ} (hd : d ≠ 0) :
    (d:ℚ) * (y^(2*(A-(k+1))+1) * (F (half B) (half A) (k+1)).eval t) -
      c * (F (half A) (half B) m).eval t ≠ 0 ∨
    (d:ℚ) * (y^(2*(A-k)+1) * (F (half B) (half A) k).eval t) -
      c * (F (half A) (half B) (m+1)).eval t ≠ 0 := by
  by_contra! h
  have h₁ := sub_eq_zero.mp h.1
  have h₂ := sub_eq_zero.mp h.2
  rw [show 2*(A-k)+1 = 2*(A-(k+1))+1+2 by omega,pow_add] at h₂
  apply det_nonzero ht hy he
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hy0 : y ≠ 0 := by intro e; rw [e] at hy; linarith
  apply mul_left_cancel₀ (show (d:ℚ)*y^(2*(A-(k+1))+1) ≠ 0 from mul_ne_zero hdq (pow_ne_zero _ hy0))
  linear_combination (F (half A) (half B) (m+1)).eval t * h₁ -
    (F (half A) (half B) m).eval t * h₂

end Erdos699.Peaks.Eight.AP.Flip
