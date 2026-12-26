module

public import Erdos699.SevenFourDet
public import Erdos699.SevenFourIntegral
public import Erdos699.SevenFourSharp
public import Erdos699.SevenFourSharpQ

/-!
# Four-point forms with weighted binomial estimates

Both adjacent approximants satisfy the same rational bounds. Their
denominators are retained when passing to integer coefficients.
-/

@[expose] public section
namespace Erdos699.Seven.Four

def SharpForms (a b x y n r : ℕ) : Prop :=
  ∃ p q : ℤ, (4:ℤ)^((a+b)*r+1) ∣ q-p ∧ (5:ℤ)^((a+b)*r+1) ∣ q+p ∧
    (9:ℤ)^(2*(a-y)*r+1) ∣ q ∧ q - (↑n-1)*p ≠ 0 ∧
    (81^b * 9^(a-x) * 4^x)^r * p.natAbs ≤ 527 * (82^b * 13^a * 81^x)^r ∧
    ((y-1).choose b)^r * q.natAbs ≤ 10 * (83^a)^r

private theorem weight_floor {a x m r : ℕ} (hx : x ≤ a) (hm : m ≤ x*r+1) :
    (9 : ℚ)^((a-x)*r) * 4^(x*r+1) ≤ 9^(a*r+1-m) * 4^m := by
  have hx' := Nat.mul_le_mul_right r hx
  rw [Nat.sub_mul, show a*r+1-m = a*r-x*r + (x*r+1-m) by omega, pow_add (9 : ℚ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (4 : ℚ)^(x*r+1-m) * 4^m := by rw [← pow_add, Nat.sub_add_cancel hm]
    _ ≤ _ := by gcongr; norm_num

private theorem P_sharp_block {a b x r m : ℕ} (hx : x ≤ a) (hm : m ≤ x*r+1) :
    ((81 : ℚ)^b * 9^(a-x) * 4^x)^r * |P (a*r) (b*r-1) m| ≤
      527 * (82^b * 13^a * 81^x)^r := by
  have hm' : m ≤ a*r+1 := hm.trans (Nat.add_le_add_right (Nat.mul_le_mul_right r hx) _)
  have hs := P_sharp (B:=b*r-1) hm' (by decide : 4 ≤ 9)
  norm_num only [Nat.cast_ofNat, show (9:ℚ)+4 = 13 by norm_num] at hs
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℚ) < 4)
  calc
    _ = (81 : ℚ)^(b*r) * (9^((a-x)*r) * 4^(x*r+1) * |P (a*r) (b*r-1) m|) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ]
      ring
    _ ≤ (81 : ℚ)^(b*r) * (2 * (82/81)^(b*r-1) * 13^(a*r+1) * 81^m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right (weight_floor hx hm) (abs_nonneg _)).trans hs
    _ ≤ (81 : ℚ)^(b*r) * (2 * (82/81)^(b*r) * 13^(a*r+1) * 81^(x*r+1)) := by
      gcongr
      all_goals norm_num
    _ = (2106 : ℚ) * (82^b * 13^a * 81^x)^r := by
      rw [pow_succ (13 : ℚ), pow_succ (81 : ℚ), div_pow, mul_pow, mul_pow,
        ← pow_mul (82 : ℚ), ← pow_mul (13 : ℚ), ← pow_mul (81 : ℚ)]
      field_simp
      ring
    _ ≤ _ := by rw [← mul_assoc (4 : ℚ)]; gcongr; norm_num

private theorem Q_sharp_block {a b y r k : ℕ} (hb : 0 < b*r) (hy : 6*b+1 ≤ y)
    (hk : k ≤ a*r) (hk' : (y-1)*r ≤ k) :
    (((y-1).choose b : ℚ))^r * |Q (a*r) (b*r-1) k| ≤ 10 * (83^a)^r := by
  have ht : 6 * (b*r-1+1) ≤ k := by
    rw [Nat.sub_add_cancel hb, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right r (by omega : 6*b ≤ y-1)).trans hk'
  have hc : ((y-1).choose b : ℚ)^r ≤ k.choose (b*r-1+1) := by
    rw [Nat.sub_add_cancel hb]
    exact_mod_cast (choose_blocks (y-1) b r).trans (Nat.choose_le_choose (b*r) hk')
  refine (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans ((Q_sharp hk ht).trans ?_)
  rw [pow_succ (9:ℚ), pow_mul (9:ℚ), pow_succ (83/81:ℚ), ← pow_mul (83 : ℚ),
    show (9:ℚ)^2 = 81 by norm_num]
  calc
    _ = (9*(83/81):ℚ) * (81*(83/81))^(a*r) := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [show (81*(83/81):ℚ) = 83 by norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem abs_scaled {p : ℤ} {v : ℚ} {d t : ℕ}
    (hp : (p:ℚ) = v) (hv : d * |v| ≤ t) : d*p.natAbs ≤ t := by
  rw [← hp] at hv
  have hi : (d:ℤ)*|p| ≤ (t:ℤ) := by exact_mod_cast hv
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

private theorem finish_sharp {a b x y n r m k : ℕ}
    (hb : 0 < b*r) (hx : x ≤ a) (hy : 6*b+1 ≤ y)
    (he : a*r+(b*r-1)+1 = m+k) (hl : m+k = (a+b)*r)
    (hm : m ≤ x*r+1) (hk : k ≤ a*r) (hk' : k ≤ y*r) (hk₀ : (y-1)*r ≤ k)
    (hn : Q (a*r) (b*r-1) k - ((n:ℚ)-1)*P (a*r) (b*r-1) m ≠ 0) :
    SharpForms a b x y n r := by
  obtain ⟨p,q,hp,hq,h4,h5,h9⟩ := integral he hk
  rw [hl] at h4 h5
  refine ⟨p,q,h4,h5,(pow_dvd_pow _ ?_).trans h9,?_,abs_scaled hp ?_,abs_scaled hq ?_⟩
  · rw [mul_assoc, Nat.sub_mul]
    omega
  · rw [← hp, ← hq] at hn
    exact_mod_cast hn
  · push_cast
    exact P_sharp_block hx hm
  · push_cast
    exact Q_sharp_block hb hy hk hk₀

theorem sharp_forms {a b x y : ℕ} (hb : 0 < b) (he : a+b = x+y) (hx : x < a)
    (hy : y ≤ a) (hy' : 6*b+1 ≤ y) (n r : ℕ) (hr : 0 < r) : SharpForms a b x y n r := by
  have hb' := Nat.mul_pos hb hr
  have hy₁ := Nat.mul_le_mul_right r hy
  have hy₂ := Nat.mul_pos (by omega : 0 < y) hr
  have hxy : (a+b)*r = x*r + y*r := by rw [he, add_mul]
  have hu : a*r+(b*r-1)+1 = (a+b)*r := by rw [add_mul]; omega
  have hv : a*r+(b*r-1)+1 = x*r+(y*r-1+1) := by omega
  have hw := nonzero_pair (A:=a*r) (B:=b*r-1) (m:=x*r) (k:=y*r-1) hv (by omega) ((n:ℚ)-1)
  have hk : (y-1)*r ≤ y*r-1 := by rw [Nat.sub_mul, one_mul]; omega
  rcases hw with h | h
  · exact finish_sharp hb' hx.le hy' hv (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact finish_sharp (m:=x*r+1) (k:=y*r-1) hb' hx.le hy' (by omega) (by omega)
      le_rfl (by omega) (by omega) hk h

end Erdos699.Seven.Four
