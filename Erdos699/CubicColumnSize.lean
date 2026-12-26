module

public import Erdos699.CubicEdge

/-!
# Height of the polynomial in the difference of two columns

The three large factors are bounded by max(r²,3n). In the range
r² ≤ 3n the divisibility would force an absolute bound on n.
-/

@[expose] public section
namespace Erdos699I3

private lemma column_scale {n : ℤ} (hn : 4 < n) :
    n^8 < 256 * (n-2)^8 := by
  have hl := pow_lt_pow_left₀ (show n < 2*(n-2) by omega) (by omega)
    (by decide : (8:ℕ) ≠ 0)
  rw [mul_pow] at hl
  exact hl

private lemma column_height {n r u : ℤ} (hr : 1 < r) (hrn : 2*r ≤ n)
    (hu : r^2 ≤ u) (hv : 3*n ≤ u) :
    |r^3 * (r^2-1)^2 * (r^2-r-2*(n-1)) * (r^2+r-2*(n-1)) *
      (r^2-3*(n-1)-1)^2| ≤ r^7 * u^2 * |r^2-3*(n-1)-1|^2 := by
  have hr0 : 0 < r := by omega
  have hr2 : 1 < r^2 := by nlinarith
  have hu0 : 0 < u := by omega
  have h₁ : |r^2-1| ≤ r^2 := abs_le.mpr (by constructor <;> omega)
  have h₂ : |r^2-r-2*(n-1)| ≤ u := abs_le.mpr (by constructor <;> omega)
  have h₃ : |r^2+r-2*(n-1)| ≤ u := abs_le.mpr (by constructor <;> omega)
  simp only [abs_mul, abs_pow, abs_of_pos hr0]
  calc
    _ ≤ r^3 * (r^2)^2 * u * u * |r^2-3*(n-1)-1|^2 := by gcongr
    _ = _ := by ring

private lemma column_large {n r : ℤ} (hn : 10^20 < n) (hr : 1 < r)
    (he : n^8 < 256 * (r^7 * (max (r^2) (3*n))^4)) : 3*n < r^2 := by
  have hn0 : 0 < n := by omega
  have hr0 : 0 < r := by omega
  by_contra! h
  rw [max_eq_right h] at he
  have h₁ : r^7 ≤ (3*n)^3 * r := by
    have hd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg r) h 3) hr0.le
    convert hd using 1
    ring
  have h₂ : n < 559872 * r := by
    have hh := he.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by decide : (0:ℤ) ≤ 256))
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ n^7)
    linarith only [hh]
  have hs := (pow_lt_pow_left₀ h₂ hn0.le (by decide : (2:ℕ) ≠ 0)).trans_le
    (show (559872*r)^2 ≤ 559872^2*(3*n) by rw [mul_pow]; gcongr)
  nlinarith only [hs, mul_pos hn0 (show 0 < n-10^20 by omega)]

/-- Reserve the final quadratic factor to absorb the replacement of n−2 by n. -/
private lemma shrink {n r : ℤ} (hn : 4 < n) (hr : 1 < r) (hrn : 2*r ≤ n)
    (hl : 3*n < r^2) : n^4 * |r^2-3*(n-1)-1| < (n-2)^4 * r^2 := by
  have hn0 : 0 < n := by omega
  have hr0 : 0 < r := by omega
  rw [abs_of_pos (by omega : 0 < r^2-3*(n-1)-1)]
  have ha : n^4 - (n-2)^4 < 8*n^3 := by
    nlinarith only [sq_nonneg (n-1), hn]
  have hb : 8*r^2 ≤ 2*n^2 := by
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ 2*r by omega) hrn 2]
  have hc := mul_lt_mul_of_pos_right ha (show 0 < r^2 by positivity)
  have hd := mul_le_mul_of_nonneg_right hb (show 0 ≤ n^3 by positivity)
  have he := mul_pos (show 0 < n-2 by omega) (show 0 < n^4 by positivity)
  linarith only [hc,hd,he]

set_option maxHeartbeats 1200000 in
theorem column_size {n r : ℤ} (hn : 10^20 < n) (h4 : 4 ∣ n) (hr : 1 < r)
    (hrn : 2*r ≤ n) (hp : r*(r+1) ≠ 2*(n-1)) (hm : r*(r-1) ≠ 2*(n-1))
    (hd : (n-1)^5 * (n-2)^3 ∣ (r^3 * (r^2-1)^2 * (r^2-r-2*(n-1)) *
      (r^2+r-2*(n-1)) * (r^2-3*(n-1)-1)^2)) : n^8 < r^15 := by
  have hr0 : r ≠ 0 := by omega
  have h₁ : r^2-1 ≠ 0 := by nlinarith
  have h₂ : r^2-r-2*(n-1) ≠ 0 := by intro h; apply hm; linarith
  have h₃ : r^2+r-2*(n-1) ≠ 0 := by intro h; apply hp; linarith
  have h₄ : r^2-3*(n-1)-1 ≠ 0 := by
    have hs : r^2 % 4 = 0 ∨ r^2 % 4 = 1 := by
      rw [sq, Int.mul_emod]
      have ht := Int.emod_nonneg r (by decide : (4:ℤ) ≠ 0)
      have hu := Int.emod_lt_of_pos r (by decide : (0:ℤ) < 4)
      interval_cases r%4 <;> decide
    omega
  have hnz : (r^3 * (r^2-1)^2 * (r^2-r-2*(n-1)) *
      (r^2+r-2*(n-1)) * (r^2-3*(n-1)-1)^2) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ hr0) (pow_ne_zero _ h₁)) h₂) h₃) (pow_ne_zero _ h₄)
  have hlo := Int.le_of_dvd (abs_pos.mpr hnz) ((dvd_abs _ _).mpr hd)
  have hm : 0 < n-2 := by omega
  have hn0 : 0 < n := by omega
  have hrp : 0 < r := by omega
  have hh : (n-2)^8 ≤ (n-1)^5 * (n-2)^3 := by
    rw [show 8 = 5+3 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (by omega) 5) (by positivity)
  have hi := hh.trans (hlo.trans (column_height hr hrn (le_max_left (r^2) (3*n))
    (le_max_right _ _)))
  have ht : 3*n < r^2 := by
    have hv : |r^2-3*(n-1)-1| ≤ max (r^2) (3*n) := by
      apply abs_le.mpr
      have := le_max_left (r^2) (3*n)
      have := le_max_right (r^2) (3*n)
      have := sq_nonneg r
      constructor <;> omega
    apply column_large hn hr
    apply (column_scale (by omega : 4 < n)).trans_le
    apply mul_le_mul_of_nonneg_left _ (by decide)
    apply hi.trans
    rw [show (max (r^2) (3*n))^4 = (max (r^2) (3*n))^2 * (max (r^2) (3*n))^2 by ring,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv 2) (by positivity)
  rw [max_eq_left ht.le] at hi
  have h₅ := shrink (by omega) hr hrn ht
  have h₆ := pow_lt_pow_left₀ h₅ (by positivity) (by decide : (2:ℕ) ≠ 0)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (n-2)^8 by positivity)
  calc
    _ ≤ n^8 * (r^7 * (r^2)^2 * |r^2-3*(n-1)-1|^2) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = r^11 * (n^4 * |r^2-3*(n-1)-1|)^2 := by ring
    _ < r^11 * ((n-2)^4*r^2)^2 := mul_lt_mul_of_pos_left h₆ (by positivity)
    _ = _ := by ring

end Erdos699I3
