module

public import Erdos699.CubicEvenSlope
public import Erdos699.CubicThreeSextic

/-!
# A nine-elevenths estimate at one third

The slope polynomial at (m,b) = (3,1) factors into two pieces. The
preceding files exclude both pieces with no row cutoff. Only the size
estimate for a nonzero value needs a lower bound on the row.
-/

@[expose] public section
namespace Erdos699I3
namespace ThirdCurve

private def cubic (x z : ℤ) : ℤ :=
  x^3 - 3*x^2 - 24*x*z - 33*x - 64*z^2 - 56*z + 35

private def sextic (x z : ℤ) : ℤ :=
  x^6 - 12*x^5*z - 6*x^5 - 48*x^4*z - 57*x^4 + 232*x^3*z^2 + 608*x^3*z +
    268*x^3 + 1200*x^2*z^3 + 2712*x^2*z^2 + 2472*x^2*z + 879*x^2 -
    5472*x*z^4 - 7296*x*z^3 - 648*x*z^2 - 1620*x*z - 2310*x -
    17280*z^5 - 79136*z^4 - 110768*z^3 - 50808*z^2 - 1400*z + 1225

open EvenSlope in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma factor (x z : ℤ) :
    eval terms 3 1 x z = cubic x z ^ 2 * sextic x z := by
  norm_num [eval, terms, Term.eval, Term.base, hom, cubic, sextic]
  ring

private lemma factors (n j : ℤ) :
    cubic (6*j-2*n-1) (n-2) = -8 * thirdCurve n j ∧
    sextic (6*j-2*n-1) (n-2) = 64 * form (n-1) j (n-1) (3*j) := by
  constructor
  · unfold cubic thirdCurve
    ring
  · unfold sextic form
    ring

/-- Neither factor can vanish under the cubic constraints. -/
theorem value_ne {n j : ℤ} (hn : 2 < n)
    (h1 : n-1 ∣ 3*(j*(j-1))) (h2 : (n-1)*(n-2) ∣ j*(j-1)*(j-2))
    (hc : thirdCurve n j ≠ 0) :
    EvenSlope.eval EvenSlope.terms 3 (3-2) (2*3*j-2*(n-1)-3) (n-2) ≠ 0 := by
  obtain ⟨ha, hb⟩ := factors n j
  rw [show 2*3*j-2*(n-1)-3 = 6*j-2*n-1 by ring, show (3:ℤ)-2 = 1 by norm_num,
    factor, ha, hb]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by decide) hc))
    (mul_ne_zero (by decide) (sextic_ne hn h1 h2))

end ThirdCurve

/-- In a bad cubic pair the distance from the one-third line exceeds
a constant times the nine-elevenths power of the row. -/
theorem i3_third_slope {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hn : 2 ^ 307 ≤ n) :
    n ^ 9 < 2 ^ 67 * (Nat.dist (3*j) n) ^ 11 := by
  obtain ⟨_, hlt, h1, h2⟩ := i3_constraints hj hjn hg
  have hc := i3_not_third_curve hj hjn hg
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega, show 1 ≤ j by omega]
    at hj hlt hn h1 h2 ⊢
  rw [EvenSlope.cast_dist, Nat.cast_mul, Nat.cast_ofNat]
  have hne := ThirdCurve.value_ne (by omega : 2 < (n : ℤ)) h1 h2 hc
  have ht := (dvd_mul_left ((n : ℤ)-2) (n-1)).trans h2
  have h := EvenSlope.value_bound (m := 3) (a := 2) hj hlt h1 ht
    (by decide) (by decide) (by decide) (by omega) hne
  rw [show (2:ℤ)*3*j-2*n = 2*(3*j-(n:ℤ)) by ring, abs_mul, abs_of_pos (by decide : (0:ℤ)<2)] at h
  linarith only [h, show (0:ℤ) ≤ |3*j-(n:ℤ)|^11 by positivity]

end Erdos699I3
