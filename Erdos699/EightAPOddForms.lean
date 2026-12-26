module

public import Erdos699.EightAPOddRoot

/-!
# The two integral forms at an odd seed
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP
open Polynomial Erdos699.Seven.Four

private theorem F_integral {a b : ℚ} {N m : ℕ} (ha : IntBin a)
    (he : a+b=(N:ℚ)) (hm : m ≤ N) (i : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (F a b m).coeff i := by
  rw [F_coeff]
  split
  next h =>
    rw [he,← Nat.cast_sub (h.trans hm),Ring.choose_natCast]
    obtain ⟨z,hz⟩ := ha i
    exact ⟨z * ((N-i).choose (m-i) : ℤ), by push_cast; rw [hz]⟩
  · exact ⟨0,by simp⟩

theorem odd_forms {s : OddSeed} (hs : s.good) {A D m k : ℕ}
    (hD : 1 ≤ D) (he : A = m+k+D) :
    ∃ p q : ℤ, (p:ℚ) = (F (half A) (-half D) m).eval (s.t:ℚ) ∧
      (q:ℚ) = (s.y:ℚ)^(2*(A-k)+1) * (F (-half D) (half A) k).eval (s.t:ℚ) ∧
      (s.a:ℤ)^(s.e*(2*(A-k))+1) ∣ q ∧
      (s.b:ℤ)^(s.f*(m+k)+1) ∣ p+q ∧ (2:ℤ)^(s.g*(m+k)+1) ∣ p-q := by
  have hab : half A + -half D = ((m+k : ℕ):ℚ) := by unfold half; rw [he]; push_cast; ring
  have hba : -half D + half A = ((m+k : ℕ):ℚ) := by rw [add_comm,hab]
  have hf := F_integral (half_int A) hab (Nat.le_add_right m k)
  have hg := F_integral (neg_int hD) hba (Nat.le_add_left k m)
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

end Erdos699.Peaks.Eight.AP
