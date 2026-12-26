module

public import Erdos699.SevenFourRoot
public import Erdos699.SevenFourMatch

/-!
# Simultaneous divisibility of the two integral values

At 20 the coefficient identity gives P ≡ hR modulo 20^(m+k+1).
The two square root choices for h then control Q−P and Q+P.
-/

@[expose] public section
namespace Erdos699.Seven.Four
open Polynomial

theorem integral {A B m k : ℕ} (he : A+B+1 = m+k) (hk : k ≤ A) :
    ∃ p q : ℤ, (p : ℚ) = P A B m ∧ (q : ℚ) = Q A B k ∧
      (4 : ℤ)^(m+k+1) ∣ q-p ∧ (5 : ℤ)^(m+k+1) ∣ q+p ∧ (9 : ℤ)^(2*A+1-2*k) ∣ q := by
  let u := m+k+1
  have hm : m ≤ A+B+1 := by omega
  have hr : k ≤ B+A+1 := by omega
  have hab : half A + half B = ((m+k : ℕ) : ℚ) := by rw [half_sum, he]
  have ha : half A - k = half (A-k) := by
    unfold half
    rw [Nat.cast_sub hk]
    ring
  have hd := match_order (u:=u+1) hab (by unfold u; omega)
  rw [ha] at hd
  obtain ⟨z,hz⟩ := eval_dvd hd
    (coeff_int_sub (F_int hm) (coeff_int_mul (H_int _ _) (F_int hr)))
  obtain ⟨r,hr'⟩ := eval_dvd (u:=0) (by rw [pow_zero]; exact one_dvd _) (F_int hr)
  rw [pow_zero, mul_one] at hr'
  obtain ⟨h,hh,h4,h5⟩ := H_mod (by unfold u; omega : 2 ≤ u) (A-k)
  rw [show 2*(A-k)+1 = 2*A+1-2*k by omega] at h4 h5
  rw [eval_sub, eval_mul, P_eval hm, ← hh, ← hr'] at hz
  let t : ℤ := 9^(2*A+1-2*k)
  let p := h*r+z*20^u
  refine ⟨p,t*r,?_,?_,?_,?_,dvd_mul_right _ _⟩
  · unfold p u
    push_cast
    rw [hz]
    ring
  · rw [← Q_eval hk B, ← hr']
    unfold t
    push_cast
    rfl
  · rw [show t*r-p = -((h-t)*r + z*20^u) by unfold p; ring]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left h4 _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : (4 : ℤ) ∣ 20) u) _))
  · rw [show t*r+p = (h+t)*r + z*20^u by unfold p; ring]
    exact dvd_add (dvd_mul_of_dvd_left h5 _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : (5 : ℤ) ∣ 20) u) _)

end Erdos699.Seven.Four
