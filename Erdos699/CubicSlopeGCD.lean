module

public import Erdos699.CubicForm

/-!
# A common factor of the row and the denominator in the cubic estimate

Two values of the integral cubic on the reduced lattice determine its
constant and linear coefficients in the shift. The remaining coefficients
exhibit an extra factor gcd(N,w) at every denominator w.
-/

@[expose] public section

namespace Erdos699I3
namespace Form

variable {n j : ℕ}

/-- The lattice quotient at denominator w is a multiple of gcd(N,w). -/
theorem lattice_gcd (m : Model n j) (w : ℕ) (z : ℤ) :
    (m.N.gcd w : ℤ) * (m.N : ℤ)^2 ∣ m.form (w*m.J - z*m.N) w := by
  obtain ⟨a,ha⟩ := lattice m 1 0
  obtain ⟨b,hb⟩ := lattice m 1 1
  have hdw : (m.N.gcd w : ℤ) ∣ (w : ℤ) := by exact_mod_cast Nat.gcd_dvd_right m.N w
  have hdN : (m.N.gcd w : ℤ) ∣ (m.N : ℤ) := by exact_mod_cast Nat.gcd_dvd_left m.N w
  let C : ℤ := (w : ℤ)^2*a + w*z*(b-a) + 9*m.J*z*(z-w) + 3*w*z*m.N
  obtain ⟨v,hv⟩ := dvd_sub (hdw.mul_right C) (hdN.mul_right (3*z^3))
  refine ⟨v, ?_⟩
  unfold Model.form at ha hb ⊢
  unfold C at hv
  linear_combination ((w:ℤ)^3-(w:ℤ)^2*z)*ha + (w:ℤ)^2*z*hb + (m.N:ℤ)^2*hv

private theorem gcd_upper (m : Model n j) (w : ℕ) (hn : 0 < n) :
    n.gcd (w*j) ≤ m.G * m.N.gcd w := by
  have hd := Nat.gcd_dvd_left n (w*j)
  have h₁ : n.gcd (w*j) ∣ w*m.G := by
    rw [m.gcd, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (hd.trans (Nat.dvd_mul_left n w)) (Nat.gcd_dvd_right _ _)
  have h₂ : n.gcd (w*j) ∣ m.G*m.N := m.row ▸ hd
  have he : n.gcd (w*j) ∣ m.G*m.N.gcd w := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd h₂ (by rwa [Nat.mul_comm w m.G] at h₁)
  have h0 : 0 < m.G * m.N := m.row ▸ hn
  have hG : 0 < m.G := Nat.pos_of_mul_pos_right h0
  have hN : 0 < m.N := Nat.pos_of_mul_pos_left h0
  exact Nat.le_of_dvd (Nat.mul_pos hG (Nat.gcd_pos_of_pos_left w hN)) he

/-- Scale back from the reduced row to the original row. -/
private theorem factor_value_bound (m : Model n j) (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (w : ℕ) (z : ℤ) (hw : (w : ℤ) ≠ 0) :
    let r := (w : ℤ)*j-z*n
    (m.G : ℤ)*m.N.gcd w*n^2 ≤ |3*r*(r^2 - (m.G : ℤ)^2*m.X*w^2) + (m.G : ℤ)^3*m.q*w^3| := by
  let x : ℤ := w*m.J - z*m.N
  have hne := nonzero m hj hjn hg x w hw
  have hh : (m.N.gcd w : ℤ) * (m.N : ℤ)^2 ≤ |m.form x w| :=
    Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr (lattice_gcd m w z))
  have hn : (n : ℤ) = m.G * (m.N : ℤ) := by exact_mod_cast m.row
  have hj' : (j : ℤ) = m.G * (m.J : ℤ) := by exact_mod_cast m.col
  have hs := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℤ) ≤ (m.G : ℤ)^3)
  rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m.G : ℤ)^3), ← abs_mul] at hs
  dsimp only
  rw [hn, hj']
  rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m.G : ℤ)^3)] at hs
  convert hs using 1
  · ring
  · congr 1; unfold Model.form x; ring

private theorem factor_estimate {n G D X q w r : ℤ} (hw : 0 < w)
    (hG : 0 ≤ G) (hx : 0 ≤ X) (hq : 0 ≤ q) (ht : G^2 * X < n) (hs : q * G < 3 * X)
    (hv : G*D*n^2 ≤ |3*r*(r^2 - G^2*X*w^2) + G^3*q*w^3|) :
    G*D*n^2 < 3 * |r| * max (|r|^2) (n*w^2) + 3*n*w^3 := by
  have hb : |r^2-G^2*X*w^2| ≤ max (|r|^2) (n*w^2) := by
    rw [sq_abs]
    apply abs_sub_le_iff.mpr
    constructor
    · exact (sub_le_self _ (by positivity)).trans (le_max_left _ _)
    · exact (sub_le_self _ (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right ht.le (sq_nonneg w)).trans (le_max_right _ _))
  have hsq : G^3*q < 3*n := by
    linarith only [mul_le_mul_of_nonneg_left hs.le (sq_nonneg G), ht]
  apply lt_of_le_of_lt (hv.trans (abs_add_le _ _))
  rw [abs_mul (3*r), abs_mul 3 r, abs_of_pos (by decide : (0 : ℤ) < 3),
    abs_of_nonneg (show 0 ≤ G^3*q*w^3 by positivity)]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_lt_mul_of_pos_right hsq (by positivity))

end Form

/-- A rational separation estimate valid for every nonzero denominator,
without an upper cutoff on the denominator or the numerator. -/
theorem i3_all_slopes_gcd {n j w : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hw : 1 ≤ w) (z : ℕ) :
    let r := Nat.dist (w*j) (z*n)
    n.gcd (w*j) * n^2 < 3*r*max (r^2) (n*w^2) + 3*n*w^3 := by
  obtain ⟨m⟩ := Form.exists_model hj hjn hg
  have hv := Form.factor_value_bound m hj hjn hg w z (by omega)
  have ht : (m.G : ℤ)^2*m.X < n := by exact_mod_cast m.top
  have hs : (m.q : ℤ)*m.G < 3*m.X := by exact_mod_cast m.small
  have h := Form.factor_estimate (by omega : 0 < (w : ℤ))
    (by positivity) (by positivity) (by positivity) ht hs hv
  dsimp only
  apply lt_of_le_of_lt (Nat.mul_le_mul_right (n^2) (Form.gcd_upper m w (by omega)))
  zify
  rw [Form.dist_cast, Nat.cast_mul, Nat.cast_mul]
  exact h

/-- A column cannot be too close to any multiple of a large divisor of the row. -/
theorem i3_divisor_slope {n j D : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hD : D ∣ n) (z : ℕ) :
    let r := Nat.dist j (z*D)
    D^2 < 3*r*max (r^2) n + 3*n := by
  obtain ⟨w, hw⟩ := hD
  have hn : 0 < n := by omega
  have hw' : 1 ≤ w := Nat.pos_of_mul_pos_left (hw ▸ hn : 0 < D*w)
  have h := i3_all_slopes_gcd hj hjn hg hw' z
  have hd : w ≤ n.gcd (w*j) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn)
      (Nat.dvd_gcd (by rw [hw]; exact Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
  dsimp only at h ⊢
  have hr : Nat.dist (w*j) (z*n) = w*Nat.dist j (z*D) := by
    rw [show z*n = w*(z*D) by rw [hw]; ring, Nat.dist_mul_left]
  let r := Nat.dist j (z*D)
  have hm : max ((w*r)^2) (n*w^2) = w^2*max (r^2) n := by
    rw [mul_pow, Nat.mul_comm n, Nat.mul_max_mul_left]
  apply Nat.lt_of_mul_lt_mul_left (a := w^3)
  calc
    w^3*D^2 = w*n^2 := by rw [hw]; ring
    _ ≤ n.gcd (w*j)*n^2 := Nat.mul_le_mul_right _ hd
    _ < _ := h
    _ = w^3*(3*r*max (r^2) n+3*n) := by rw [hr,hm]; unfold r; ring

/-- In particular, any divisor of n meeting a neighboring column has square
less than 6n. -/
theorem i3_divisor_unit_strip {n j D z : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hD : D ∣ n) (hr : Nat.dist j (z*D) ≤ 1) : D^2 < 6*n := by
  have h := i3_divisor_slope hj hjn hg hD z
  dsimp only at h
  have h₁ := Nat.pow_le_pow_left hr 2
  rw [one_pow] at h₁
  rw [max_eq_right (show (Nat.dist j (z*D))^2 ≤ n by omega)] at h
  linarith only [h, Nat.mul_le_mul_right n hr]

end Erdos699I3
