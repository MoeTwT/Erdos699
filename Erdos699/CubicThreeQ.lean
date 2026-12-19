module

public import Erdos699.CubicForm

/-!
# The missing factor of three in the cubic equation

The two divisibilities at the original column force a factor of three
in the normalized coordinate q, even when the gcd is divisible by three.
-/

@[expose] public section
namespace Erdos699I3
namespace Cover

private theorem three_q_int {n j G N J X q : ℤ}
    (hn : n = G * N) (hj : j = G * J) (hbig : 2 < n)
    (h1 : n - 1 ∣ 3 * (j * (j - 1)))
    (h2 : (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2))
    (hl : 3 * J * (N - J) = (G * N - 1) * X)
    (hr : 2 * X * (N - 2 * J) = (G * N - 2) * q) : 3 ∣ q := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  have ht : j * (n - j) * (n - 2 * j) = (n - 1) * (n - 2) * (2 * b - a + j) := by
    linear_combination 2 * hb - (n - 2) * ha
  have he : (n - 1) * (n - 2) * q = 6 * J * (N - J) * (N - 2 * J) := by
    rw [hn]
    linear_combination -2 * (N - 2 * J) * hl - (G * N - 1) * hr
  have hx : 3 ∣ G ^ 3 * q := by
    refine ⟨2 * (2 * b - a + j), ?_⟩
    apply mul_left_cancel₀ (show (n - 1) * (n - 2) ≠ 0 by
      exact mul_ne_zero (by omega) (by omega))
    rw [hn,hj] at ht
    rw [hn] at he ⊢
    rw [hj]
    linear_combination G ^ 3 * he + 6 * ht
  rcases Int.prime_three.dvd_mul.mp hx with h | h
  · have hd := Int.prime_three.dvd_of_dvd_pow h
    have hn3 : 3 ∣ n := hn ▸ hd.mul_right _
    have hu : 3 ∣ (n - 1) * (n - 2) * q := ⟨2 * J * (N - J) * (N - 2 * J), by
      linarith only [he]⟩
    rcases Int.prime_three.dvd_mul.mp hu with h' | h'
    · rcases Int.prime_three.dvd_mul.mp h' with h' | h' <;> omega
    exact h'
  exact h

/-- Coordinate version, directly usable with `i3_cover_coordinates`. -/
theorem three_dvd_q {n j G N J K X q : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hn : n = G * N) (hcol : j = G * J) (hN : N = J + K) (hjk : J < K)
    (hx : 3 * (J * K) = (n - 1) * X) (hq : X * (K - J) = (n - 2) / 2 * q) :
    3 ∣ q := by
  obtain ⟨h4, _, h1, h2⟩ := i3_constraints hj hjn hg
  have hr : 2 * X * (K - J) = (n - 2) * q := by
    rw [mul_assoc, hq, ← mul_assoc, show 2 * ((n - 2) / 2) = n - 2 by omega]
  zify [hjk.le,show 2 ≤ n by omega,show 1 ≤ n by omega,show 2 ≤ j by omega,
    show 1 ≤ j by omega] at hn hcol hx hr h1 h2 ⊢
  apply three_q_int (N := N) (X := X) hn hcol (by omega) h1 h2
  · rw [← hn,show (N : ℤ) - J = K by omega]
    linarith only [hx]
  · rw [← hn,show (N : ℤ) - 2 * J = K - (J : ℤ) by omega]
    exact hr

end Cover

theorem Form.three_dvd_q {n j : ℕ} (m : Form.Model n j)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    3 ∣ m.q := by
  obtain ⟨_, _, h1, h2⟩ := i3_constraints hj hjn hg
  zify [show 2 ≤ n by omega,show 1 ≤ n by omega,show 2 ≤ j by omega,
    show 1 ≤ j by omega] at h1 h2 ⊢
  exact Cover.three_q_int (by exact_mod_cast m.row) (by exact_mod_cast m.col)
    (by omega) h1 h2 m.left m.right

end Erdos699I3
