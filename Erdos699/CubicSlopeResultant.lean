module

public import Erdos699.CubicSlopeAux

/-!
# The resultant of the two slope equations

A linear combination eliminates the square of S. After substitution in
the first equation the remaining form splits into linear factors.
-/

@[expose] public section
namespace Erdos699I3.SlopeElim

private def W (m b : ℤ) : ℤ := 108*b^2-5*m^2
private def Z (m b : ℤ) : ℤ := 1296*b^6-1188*b^4*m^2+296*b^2*m^4-20*m^6

private lemma linear {m b x D : ℤ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hD : 2 ≤ D)
    (h5 : 5*b ≠ m) (ha : A m b x D = 0) (hc : B m b x D = 0) :
    W m b * S m b x D = 24*b^2*Z m b*D^3*(D-1)^2 := by
  have hn : -24*b^2*(5*b-m)*(5*b+m)*D^3*(D-1)^2 ≠ 0 := by
    have h : 5*b-m ≠ 0 := by omega
    have hp : 0 < 5*b+m := by omega
    have hb' : 0 < b := by omega
    have hD' : 0 < D := by omega
    have hd : 0 < D-1 := by omega
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by
      exact mul_ne_zero (by decide) (pow_ne_zero _ hb'.ne')) h) hp.ne')
        (pow_ne_zero _ hD'.ne')) (pow_ne_zero _ hd.ne')
  apply mul_left_cancel₀ hn
  unfold A A₀ B₀ at ha
  unfold B L₀ K₀ at hc
  unfold W Z
  linear_combination hc - 3*ha

private lemma resultant (m b : ℤ) :
    Z m b ^ 2 + 3*A₀ m b*W m b*Z m b - 4*B₀ m b*W m b^2 =
    11664*b^4*(4*b^2-m^2)^2*(9*b^2-m^2)*(25*b^2-9*m^2) := by
  unfold Z W A₀ B₀
  ring

/-- Only slopes 1/4, 1/3, 1/5 and 2/5 remain after the two equations.
The center was removed by the hypothesis b > 0. -/
theorem exceptional {m b x D : ℤ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hD : 2 ≤ D)
    (ha : A m b x D = 0) (hc : B m b x D = 0) :
    2*b = m ∨ 3*b = m ∨ 5*b = m ∨ 5*b = 3*m := by
  by_cases h5 : 5*b = m
  · exact Or.inr (Or.inr (.inl h5))
  have hl := linear hm hb hD h5 ha hc
  have hz : Z m b ^ 2 + 3*A₀ m b*W m b*Z m b - 4*B₀ m b*W m b^2 = 0 := by
    have hb' : 0 < b := by omega
    have hD' : 0 < D := by omega
    have hd : 0 < D-1 := by omega
    apply mul_left_cancel₀ (show (576:ℤ)*b^4*D^6*(D-1)^4 ≠ 0 by positivity)
    unfold A at ha
    linear_combination W m b ^ 2 * ha - (W m b * S m b x D +
      24*b^2*Z m b*D^3*(D-1)^2 + 72*b^2*A₀ m b*W m b*D^3*(D-1)^2)*hl
  rw [resultant, show 4*b^2-m^2=(2*b-m)*(2*b+m) by ring,
    show 9*b^2-m^2=(3*b-m)*(3*b+m) by ring,
    show 25*b^2-9*m^2=(5*b-3*m)*(5*b+3*m) by ring] at hz
  simp only [mul_eq_zero, pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0),
    pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)] at hz
  omega

/-- The one-fifth line leaves only the quotient 432 in the unscaled coordinates. -/
theorem fifth_one {x D : ℤ} (hD : 2 ≤ D)
    (ha : A 5 3 x D = 0) (hc : B 5 3 x D = 0) :
    S 5 3 x D = -64*432*D^3*(D-1)^2 := by
  have h := linear (by decide : (1:ℤ) ≤ 5) (by decide : (1:ℤ) ≤ 3)
    hD (by decide) ha hc
  unfold W Z at h
  linarith only [h]

/-- The two-fifths line leaves only the quotients 63 and -1152. -/
theorem fifth_two {x D : ℤ} (ha : A 5 1 x D = 0) :
    S 5 1 x D = -64*63*D^3*(D-1)^2 ∨ S 5 1 x D = -64*(-1152)*D^3*(D-1)^2 := by
  have h : (S 5 1 x D - (-64*63*D^3*(D-1)^2)) *
      (S 5 1 x D - (-64*(-1152)*D^3*(D-1)^2)) = 0 := by
    unfold A A₀ B₀ at ha
    linear_combination ha
  simpa only [mul_eq_zero, sub_eq_zero] using h

end Erdos699I3.SlopeElim
