module

public import Erdos699.CubicEdge

/-!
# Divisibility of the column gap polynomial

For the difference r of two columns, the two sets of congruences give a
factor of n - 1 in r(r² - 1). The cubic congruences give a factor of
n - 2 in r(r² - 1)(r² - 4). Regrouping the same polynomial in two ways
then gives five copies of the first divisor and three of the second.
-/

@[expose] public section
namespace Erdos699I3

def columnPoly (n r : ℤ) : ℤ :=
  r^3 * (r^2 - 1)^2 * (r^2 - r - 2*(n-1)) * (r^2 + r - 2*(n-1)) *
    (r^2 - 3*(n-1) - 1)^2

private lemma gap_cubic {m j k : ℤ}
    (hj : m ∣ 3*(j*(j-1))) (hk : m ∣ 3*(k*(k-1)))
    (uj : m ∣ j*(j-1)*(j-2)) (uk : m ∣ k*(k-1)*(k-2)) :
    m ∣ (k-j)*((k-j)^2-1) := by
  rw [show (k-j)*((k-j)^2-1) =
      (k*(k-1)*(k-2) - j*(j-1)*(j-2)) +
      (3*(k*(k-1))*(1-j) - 3*(j*(j-1))*(1-k)) by ring]
  exact dvd_add (dvd_sub uk uj) (dvd_sub (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_left hj _))

private lemma gap_quintic {m j k : ℤ}
    (hj : m ∣ j*(j-1)*(j-2)) (hk : m ∣ k*(k-1)*(k-2)) :
    m ∣ (k-j)*((k-j)^2-1)*((k-j)^2-4) := by
  rw [show (k-j)*((k-j)^2-1)*((k-j)^2-4) =
      k*(k-1)*(k-2)*(k^2-5*j*k+10*j^2+3*k-15*j+2) -
      j*(j-1)*(j-2)*(j^2-5*k*j+10*k^2+3*j-15*k+2) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_left hj _)

private lemma fifth_factor {n r : ℤ} (h : n-1 ∣ r*(r^2-1)) :
    (n-1)^5 ∣ columnPoly n r := by
  let A := r^2 - r - 2*(n-1)
  let B := r^2 + r - 2*(n-1)
  let C := r^2 - 3*(n-1) - 1
  have ha : n-1 ∣ (r+1)*A := by
    rw [show (r+1)*A = r*(r^2-1) - (n-1)*(2*(r+1)) by unfold A; ring]
    exact dvd_sub h (dvd_mul_right _ _)
  have hb : n-1 ∣ (r-1)*B := by
    rw [show (r-1)*B = r*(r^2-1) - (n-1)*(2*(r-1)) by unfold B; ring]
    exact dvd_sub h (dvd_mul_right _ _)
  have hc : n-1 ∣ r*C := by
    rw [show r*C = r*(r^2-1) - (n-1)*(3*r) by unfold C; ring]
    exact dvd_sub h (dvd_mul_right _ _)
  change (n-1)^5 ∣ (r^3*(r^2-1)^2*A*B*C^2)
  rw [show (n-1)^5 = (n-1)*(n-1)^2*((n-1)*(n-1)) by ring,
      show (r^3*(r^2-1)^2*A*B*C^2) =
        r*(r^2-1) * (r*C)^2 * ((r+1)*A * ((r-1)*B)) by ring]
  exact mul_dvd_mul (mul_dvd_mul h (pow_dvd_pow_of_dvd hc 2)) (mul_dvd_mul ha hb)

private lemma third_factor {n r : ℤ} (h : n-2 ∣ r*(r^2-1)*(r^2-4)) :
    (n-2)^3 ∣ columnPoly n r := by
  let A := r^2 - r - 2*(n-1)
  let B := r^2 + r - 2*(n-1)
  let C := r^2 - 3*(n-1) - 1
  have hab : n-2 ∣ r*A*B := by
    rw [show r*A*B = r*(r^2-1)*(r^2-4) + (n-2)*(4*r*(n-r^2)) by unfold A B; ring]
    exact dvd_add h (dvd_mul_right _ _)
  have hc : n-2 ∣ r*(r^2-1)*C := by
    rw [show r*(r^2-1)*C = r*(r^2-1)*(r^2-4) - (n-2)*(3*r*(r^2-1)) by unfold C; ring]
    exact dvd_sub h (dvd_mul_right _ _)
  change (n-2)^3 ∣ r^3*(r^2-1)^2*A*B*C^2
  rw [show (n-2)^3 = (n-2)^2*(n-2) by ring,
      show r^3*(r^2-1)^2*A*B*C^2 = (r*(r^2-1)*C)^2 * (r*A*B) by ring]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hc 2) hab

theorem column_dvd {n j k : ℤ}
    (hj : n-1 ∣ 3*(j*(j-1))) (hk : n-1 ∣ 3*(k*(k-1)))
    (uj : (n-1)*(n-2) ∣ j*(j-1)*(j-2)) (uk : (n-1)*(n-2) ∣ k*(k-1)*(k-2)) :
    (n-1)^5 * (n-2)^3 ∣ columnPoly n (k-j) := by
  have hp : IsCoprime (n-1) (n-2) := ⟨1, -1, by ring⟩
  have h₁ := dvd_mul_right (n-1) (n-2)
  have h₂ := dvd_mul_left (n-2) (n-1)
  exact hp.pow.mul_dvd (fifth_factor (gap_cubic hj hk (h₁.trans uj) (h₁.trans uk)))
    (third_factor (gap_quintic (h₂.trans uj) (h₂.trans uk)))

end Erdos699I3
