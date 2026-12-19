module

public import Erdos699.CubicForm

/-!
# A cubic bound on divisors of the row at any prescribed residue

The three conics through (0,b), both labels at 1 and two labels at 2
have a product divisible by the cube of the common divisor of n and j-b.
-/

@[expose] public section
namespace Erdos699I3
namespace Conics

private def A (_n j : ℤ) := j*(j-1)
private def B (n j : ℤ) := (j-1)*(2*n-j-2)
private def C (n j : ℤ) := j*(n-j)
private def L (n : ℤ) := (n-1)*(n-2)
private def P (n j b : ℤ) := (b-1)*(b+2)*L n + 2*B n j
private def Q (n j b : ℤ) := b^2*L n + 2*C n j
private def R (n j b : ℤ) := b*(b-1)*L n - 2*A n j

private theorem divs {n j b D : ℤ} (hd : D ∣ n) (hb : D ∣ j-b)
    (h1 : n-1 ∣ 3*(j*(j-1))) (h2 : n-2 ∣ j*(j-1)*(j-2)) :
    D^3 ∣ P n j b * Q n j b * R n j b ∧
    (n-1)^3 ∣ 27*(P n j b * Q n j b * R n j b) ∧
    (n-2)^2 ∣ P n j b * Q n j b * R n j b := by
  have hc : n-1 ∣ 3*C n j := by
    unfold C
    rw [show 3*(j*(n-j)) = (n-1)*(3*j)-3*(j*(j-1)) by ring]
    exact dvd_sub (dvd_mul_right _ _) h1
  have he : n-1 ∣ 3*B n j := by
    unfold B
    rw [show 3*((j-1)*(2*n-j-2)) = (n-1)*(6*(j-1))-3*(j*(j-1)) by ring]
    exact dvd_sub (dvd_mul_right _ _) h1
  have hf : n-2 ∣ j*B n j := by
    unfold B
    rw [show j*((j-1)*(2*n-j-2)) = (n-2)*(2*j*(j-1))-j*(j-1)*(j-2) by ring]
    exact dvd_sub (dvd_mul_right _ _) h2
  have hg : n-2 ∣ (j-1)*C n j := by
    unfold C
    rw [show (j-1)*(j*(n-j)) = (n-2)*(j*(j-1))-j*(j-1)*(j-2) by ring]
    exact dvd_sub (dvd_mul_right _ _) h2
  constructor
  · obtain ⟨s,hs⟩ := hd
    obtain ⟨t,ht⟩ := hb
    have h : j = b+D*t := by omega
    have hp : D ∣ P n j b := by
      refine ⟨(b-1)*(b+2)*s*(n-3)+4*(j-1)*s-2*t*(j+b+1), ?_⟩
      unfold P L B
      rw [hs,h]; ring
    have hq : D ∣ Q n j b := by
      refine ⟨b^2*s*(n-3)+2*j*s-2*t*(j+b), ?_⟩
      unfold Q L C
      rw [hs,h]; ring
    have hr : D ∣ R n j b := by
      refine ⟨b*(b-1)*s*(n-3)-2*t*(j+b-1), ?_⟩
      unfold R L A
      rw [hs,h]; ring
    rw [pow_succ, sq]
    exact mul_dvd_mul (mul_dvd_mul hp hq) hr
  constructor
  · have hp : n-1 ∣ 3*P n j b := by
      unfold P L
      rw [mul_add, show 3*(2*B n j) = 2*(3*B n j) by ring]
      exact dvd_add (((dvd_mul_right _ _).mul_left _).mul_left _) (he.mul_left _)
    have hq : n-1 ∣ 3*Q n j b := by
      unfold Q L
      rw [mul_add, show 3*(2*C n j) = 2*(3*C n j) by ring]
      exact dvd_add (((dvd_mul_right _ _).mul_left _).mul_left _) (hc.mul_left _)
    have hr : n-1 ∣ 3*R n j b := by
      unfold R L A
      rw [mul_sub, show 3*(2*(j*(j-1))) = 2*(3*(j*(j-1))) by ring]
      exact dvd_sub (((dvd_mul_right _ _).mul_left _).mul_left _) (h1.mul_left _)
    convert mul_dvd_mul (mul_dvd_mul hp hq) hr using 1 <;> ring
  · have hBC : n-2 ∣ B n j*C n j := by
      rw [C, show B n j * (j*(n-j)) = (j*B n j)*(n-j) by ring]
      exact hf.mul_right _
    have hBA : n-2 ∣ B n j*A n j := by
      rw [A, show B n j * (j*(j-1)) = (j*B n j)*(j-1) by ring]
      exact hf.mul_right _
    have hCA : n-2 ∣ C n j*A n j := by
      rw [A, show C n j * (j*(j-1)) = ((j-1)*C n j)*j by ring]
      exact hg.mul_right _
    have hh : (n-2)^2 ∣ B n j*C n j*A n j := by
      convert mul_dvd_mul hf hg using 1 <;> simp only [A, sq]
      ring
    obtain ⟨a,ha⟩ := hBC
    obtain ⟨c,hc⟩ := hBA
    obtain ⟨d,hd⟩ := hCA
    obtain ⟨e,he⟩ := hh
    unfold P Q R L
    generalize (b-1)*(b+2) = u, b^2 = v, b*(b-1) = w
    refine ⟨u*v*w*(n-1)^3*(n-2)+2*(n-1)^2*(w*(u*C n j+v*B n j)-u*v*A n j)
      +4*(n-1)*(w*a-v*c-u*d)-8*e, ?_⟩
    linear_combination 4*(n-1)*(n-2)*(w*ha-v*hc-u*hd)-8*he

private theorem conic_bound {n j b : ℤ} (hj : 3 < j) (hn : 2*j ≤ n) :
    0 < |P n j b * Q n j b * R n j b| ∧
    |P n j b * Q n j b * R n j b| ≤ (2*(|b|+2)^2*n^2)^3 := by
  have hn0 : 0 < n := by omega
  have hL : 0 < L n := mul_pos (by omega) (by omega)
  have hA : 0 < A n j := mul_pos (by omega) (by omega)
  have hB : 0 < B n j := mul_pos (by omega) (by omega)
  have hC : 0 < C n j := mul_pos (by omega) (by omega)
  have hA' : A n j < L n := by
    unfold A L
    nlinarith [mul_nonneg (show 0 ≤ n-j-1 by omega) (show 0 ≤ n+j-2 by omega)]
  have hB' : B n j < L n := by
    unfold B L
    nlinarith [mul_pos (show 0 < n-j by omega) (show 0 < n-j-1 by omega)]
  have hC' : C n j ≤ n^2 := by
    unfold C; rw [sq]
    exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hL' : L n ≤ n^2 := by
    unfold L; nlinarith
  have hp : P n j b ≠ 0 := by
    unfold P
    by_cases h : (b-1)*(b+2) < 0
    · have ht : b = -1 ∨ b = 0 := by
        by_cases h : b ≤ -2
        · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show b-1 ≤ 0 by omega)
            (show b+2 ≤ 0 by omega)]
        by_cases h' : 1 ≤ b
        · nlinarith [mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ b+2 by omega)]
        omega
      rcases ht with rfl|rfl <;> linarith
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (not_lt.mp h) hL.le) (by omega))
  have hq : Q n j b ≠ 0 := by
    unfold Q
    exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hL.le) (by omega))
  have hr : R n j b ≠ 0 := by
    unfold R
    by_cases h : b=0 ∨ b=1
    · rcases h with rfl|rfl <;> linarith
    have hh : 2 ≤ b*(b-1) := by
      by_cases ht : b ≤ -1
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show b+1 ≤ 0 by omega)
          (show b-2 ≤ 0 by omega)]
      nlinarith [mul_nonneg (show 0 ≤ b+1 by omega) (show 0 ≤ b-2 by omega)]
    linarith [mul_le_mul_of_nonneg_right hh hL.le]
  refine ⟨abs_pos.mpr (mul_ne_zero (mul_ne_zero hp hq) hr), ?_⟩
  have aux (x y v : ℤ) (hx : |x| ≤ |b|+2) (hy : |y| ≤ |b|+2)
      (hv : |v| ≤ n^2) :
      |x*y*L n + 2*v| ≤ 2*(|b|+2)^2*n^2 := by
    have hh : |x*y*L n| ≤ (|b|+2)^2*n^2 := by
      rw [abs_mul, abs_mul, abs_of_pos hL, sq (|b|+2)]
      gcongr
    have ht : 2 ≤ (|b|+2)^2 := by nlinarith [abs_nonneg b]
    have hv' : |2*v| ≤ 2*n^2 := by rw [abs_mul, abs_of_pos (by decide : (0:ℤ)<2)]; gcongr
    linarith [abs_add_le (x*y*L n) (2*v), mul_le_mul_of_nonneg_right ht (sq_nonneg n)]
  have hb := abs_nonneg b
  have hbn := neg_le_abs b
  have hbp := le_abs_self b
  have p := aux (b-1) (b+2) (B n j) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
    (by rw [abs_of_pos hB]; omega)
  have q := aux b b (C n j) (by omega) (by omega) (by rwa [abs_of_pos hC])
  have r := aux b (b-1) (-A n j) (by omega) (abs_le.mpr (by omega))
    (by rw [abs_neg, abs_of_pos hA]; omega)
  rw [abs_mul, abs_mul, pow_succ, sq (2*(|b|+2)^2*n^2)]
  unfold P Q R
  rw [sq b, sub_eq_add_neg _ (2*A n j), ← mul_neg]
  exact mul_le_mul (mul_le_mul p q (abs_nonneg _) (by positivity)) r (abs_nonneg _) (by positivity)

theorem bound {n j b D : ℤ} (hj : 3 < j) (hn : 2*j ≤ n) (hd0 : 0 ≤ D)
    (hd : D ∣ n) (hb : D ∣ j-b) (he : 4 ∣ n)
    (h1 : n-1 ∣ 3*(j*(j-1))) (h2 : n-2 ∣ j*(j-1)*(j-2)) :
    D^3 ≤ 27648*(|b|+2)^6*n := by
  have hn0 : 0 < n := by omega
  obtain ⟨hD,hM,hZ⟩ := divs hd hb h1 h2
  obtain ⟨k,hk⟩ := hd
  obtain ⟨t,ht⟩ := he
  have cm : IsCoprime D (n-1) := ⟨k,-1,by rw [hk]; ring⟩
  have cz : IsCoprime D (2*t-1) :=
    ⟨k*t,-(2*t+1),by rw [show k*t*D = n*t by rw [hk]; ring,ht]; ring⟩
  have mz : IsCoprime (n-1) (2*t-1) := ⟨1,-2,by rw [ht]; ring⟩
  let y := P n j b * Q n j b * R n j b
  have hZ' : (2*t-1)^2 ∣ y := dvd_trans
    (pow_dvd_pow_of_dvd (show 2*t-1 ∣ n-2 from ⟨2,by rw [ht]; ring⟩) 2) hZ
  have hdm : D^3*(n-1)^3 ∣ 27*y := cm.pow.mul_dvd (hD.mul_left _) hM
  have hcop : IsCoprime (D^3*(n-1)^3) ((2*t-1)^2) := cz.pow.mul_left mz.pow
  have htot := hcop.mul_dvd hdm (hZ'.mul_left 27)
  obtain ⟨hp,hb'⟩ := conic_bound (b := b) hj hn
  have hval : D^3*(n-1)^3*(2*t-1)^2 ≤ 27*|y| := by
    apply Int.le_of_dvd (mul_pos (by decide : (0:ℤ)<27) hp)
    rw [← abs_of_pos (by decide : (0:ℤ)<27), ← abs_mul]
    exact (dvd_abs _ _).mpr htot
  have hpos1 : 0 ≤ n-1 := by omega
  have hpos2 : 0 ≤ 2*t-1 := by omega
  have hlow : n^5 ≤ 128*(n-1)^3*(2*t-1)^2 := by
    calc
      n^5 = n^3*n^2 := by ring
      _ ≤ (2*(n-1))^3*(4*(2*t-1))^2 := by gcongr <;> omega
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < n^5)
  calc
    _ ≤ D^3*(128*(n-1)^3*(2*t-1)^2) := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = 128*(D^3*(n-1)^3*(2*t-1)^2) := by ring
    _ ≤ 128*(27*|y|) := by gcongr
    _ ≤ 128*(27*(2*(|b|+2)^2*n^2)^3) := by gcongr
    _ = _ := by ring

end Conics

/-- An effective cubic constraint for the distance to any multiple of a
divisor D of the row. -/
theorem i3_divisor_cubic {n j D : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hD : D ∣ n) (z : ℕ) :
    D^3 ≤ 27648*(Nat.dist j (z*D)+2)^6*n := by
  obtain ⟨he,_,h1,h2⟩ := i3_constraints hj hjn hg
  have h3 := (Nat.dvd_mul_left (n-2) (n-1)).trans h2
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega, show 1 ≤ j by omega]
    at hj hjn he h1 h3 hD ⊢
  have hh : (D:ℤ) ∣ (j:ℤ)-(j-z*(D:ℤ)) := ⟨z,by ring⟩
  rw [Form.dist_cast, Nat.cast_mul]
  exact Conics.bound hj hjn (by positivity) hD hh he h1 h3

end Erdos699I3
