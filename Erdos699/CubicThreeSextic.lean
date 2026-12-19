module

public import Erdos699.CubicThreeCurve

/-!
# The sextic at one third

In the 31-term rational-slope polynomial, setting (m,b) = (3,1)
leaves a cubic squared times a sextic. The two divisibility conditions
on n-1,n-2 exclude the sextic, even without using the odd part of n.
-/

@[expose] public section
namespace Erdos699I3.ThirdCurve

/-- A homogeneous form in the last two variables. The sextic is
`form (n-1) j (n-1) (3*j)`. -/
def form (d j t k : ℤ) : ℤ :=
  7 * (d-1)^2 * t^4 + 3 * k * t^3 * (-12*d^2 - 132*d + 144) +
    3 * k^2 * t^2 * (25*d^2 + 82*d + 1) +
    k^3 * t * (-80*d^2 - 163*d - 81) +
    3 * k^4 * (3*j^2 - 12*j*d - 6*j + 15*d^2 + 21*d + 3)

private lemma label {d j t k : ℤ} (h : 3 ∣ k ∨ 3 ∣ d)
    (hf : form d j t k = 0) : 3 ∣ d-1 ∨ 3 ∣ t := by
  have hkd : 3 ∣ k*d := h.elim (fun hk => hk.mul_right _) (fun hd => hd.mul_left _)
  obtain ⟨v, hv⟩ := hkd
  have hl : 3 ∣ (d-1)^2 * t^4 := by
    refine ⟨-2*(d-1)^2*t^4 - k*t^3*(-12*d^2-132*d+144) - k^2*t^2*(25*d^2+82*d+1)
      - v*k^2*t*(-80*d-163) + 27*k^3*t - k^4*(3*j^2-12*j*d-6*j+15*d^2+21*d+3), ?_⟩
    unfold form at hf
    linear_combination hf - k^2*t*(-80*d-163)*hv
  exact (Int.prime_three.dvd_mul.mp hl).imp Int.prime_three.dvd_of_dvd_pow
    Int.prime_three.dvd_of_dvd_pow

set_option maxHeartbeats 600000 in
private lemma second {d j k : ℤ} (hd : 1 < d) (hk : j*(j-1)*(j-2) = (d-1)*k)
    (hf : form d j d (3*j) = 0) : ¬ 3 ∣ d-1 := by
  let z := d - 1
  let A := 7*z^3 + (28-108*j)*z^2 + (675*j^2-1728*j-2160*k+42)*z +
    (-1566*j^2 + 3645*j*k-216*j+54*k+28)
  let B := -972*j^2*k + 1197*j^2 + 1215*j*k - 1476*j + 243*k^2 - 234*k
  let Q := -2160*z^3+54*z^2+729*z*k-702*z+729*j^3+j^2*(-2916*z-2187)+
    j*(3645*z^2+3645*z+1458)
  have hh : (d-1)*A + 3*B + 7 = 0 := by
    apply mul_left_cancel₀ (show (d-1)^2 ≠ 0 by exact pow_ne_zero _ (by omega))
    unfold form at hf
    unfold A B z
    linear_combination hf - Q*hk
  intro hx
  have h7 : 3 ∣ (7 : ℤ) := by
    rw [show (7 : ℤ) = -((d-1)*A + 3*B) by omega]
    exact dvd_neg.mpr (dvd_add (hx.mul_right _) (dvd_mul_right _ _))
  exact (by decide : ¬ 3 ∣ (7 : ℤ)) h7

private lemma first {d j k : ℤ} (hd : 1 < d) (hk : 3*(j*(j-1)) = d*k)
    (hf : form d j d (3*j) = 0) (hd' : 3 ∣ d) : 3 ∣ j-1 := by
  have hs : form d j (d*(j-1)) (3*j*(j-1)) = form d j d (3*j) * (j-1)^4 := by
    unfold form
    ring
  rw [mul_assoc (3 : ℤ) j (j-1), hk, hf, zero_mul] at hs
  have he : form d j (j-1) k = 0 := by
    apply mul_left_cancel₀ (show d^4 ≠ 0 by exact pow_ne_zero _ (by omega))
    unfold form at *
    linear_combination hs
  exact (label (.inr hd') he).resolve_left (by omega)

private def L (d j s : ℤ) : ℤ :=
  d*(7*d-108*j+675*s-14) + 3*(-720*j*s-171*j+1215*s^2+18*s) + 7

private def M (j s : ℤ) : ℤ :=
  -j*(s+1) + 3*(-36*j*s^2+36*j*s+17*j+9*s^3-9*s^2-9*s)

private lemma noSquare {L M j s v : ℤ} (hL : L ≡ 1 [ZMOD 3])
    (hM : M ≡ -(s+1) [ZMOD 3]) (hj : j ≡ 1 [ZMOD 3])
    (hv : v^2 = M^2 - 4*L*(j*(s^2-s-1))) : False := by
  have h := (hM.pow 2).sub (((hL.mul_left 4).mul (hj.mul_right (s^2-s-1))))
  rw [← hv] at h
  have h2 : (-(s+1))^2 - 4*1*(1*(s^2-s-1)) ≡ 2 [ZMOD 3] := by
    exact Int.modEq_iff_dvd.mpr ⟨s^2-2*s-1, by ring⟩
  have ha := h.trans h2
  have hr : v ≡ 0 [ZMOD 3] ∨ v ≡ 1 [ZMOD 3] ∨ v ≡ 2 [ZMOD 3] := by
    unfold Int.ModEq
    omega
  rcases hr with hr | hr | hr
  · exact (by decide : ¬ (0 : ℤ)^2 ≡ 2 [ZMOD 3]) ((hr.pow 2).symm.trans ha)
  · exact (by decide : ¬ (1 : ℤ)^2 ≡ 2 [ZMOD 3]) ((hr.pow 2).symm.trans ha)
  · exact (by decide : ¬ (2 : ℤ)^2 ≡ 2 [ZMOD 3]) ((hr.pow 2).symm.trans ha)

set_option maxHeartbeats 800000 in
private lemma discriminant {d j s : ℤ} (hd : 1 < d) (hd' : 3 ∣ d) (hj : 3 ∣ j-1)
    (hs : j*(j-1) = d*s) (hf : form d j d (3*j) = 0) : False := by
  let Q := 225*d^4 + 405*d^3*(3*s) + 18*d^3 + 27*d^2*(3*s)^2 - 81*d^2*(3*s) -
    243*d^2 + 243*j^4 + j^3*(-972*d-243) + j^2*(1215*d^2+81*d*(3*s)+729*d) +
    j*(-720*d^3-324*d^2*(3*s)-252*d^2)
  have he : d^2*L d j s + 27*d*M j s + 729*j*(s^2-s-1) = 0 := by
    apply mul_left_cancel₀ (show d^2 ≠ 0 by exact pow_ne_zero _ (by omega))
    unfold form at hf
    unfold L M
    linear_combination hf - 3*Q*hs
  have hsq : (2*L d j s*d + 27*M j s)^2 =
      27^2*(M j s ^ 2 - 4*L d j s*(j*(s^2-s-1))) := by
    linear_combination 4 * L d j s * he
  obtain ⟨v, hv⟩ := (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    (show (27 : ℤ)^2 ∣ (2*L d j s*d+27*M j s)^2 from ⟨_, hsq⟩)
  have hh : v^2 = M j s ^ 2 - 4*L d j s*(j*(s^2-s-1)) := by
    rw [hv, mul_pow] at hsq
    exact mul_left_cancel₀ (by decide : (27 : ℤ)^2 ≠ 0) hsq
  have hl : L d j s ≡ 1 [ZMOD 3] := by
    obtain ⟨t, ht⟩ := hd'
    refine Int.modEq_iff_dvd.mpr ⟨-t*(7*d-108*j+675*s-14) -
      (-720*j*s-171*j+1215*s^2+18*s)-2, ?_⟩
    unfold L
    linear_combination -(7*d-108*j+675*s-14)*ht
  have hm : M j s ≡ -(s+1) [ZMOD 3] := by
    obtain ⟨t, ht⟩ := hj
    refine Int.modEq_iff_dvd.mpr ⟨t*(s+1) - (-36*j*s^2+36*j*s+17*j+9*s^3-9*s^2-9*s), ?_⟩
    unfold M
    linear_combination (s+1)*ht
  exact noSquare hl hm (Int.modEq_iff_dvd.mpr (by omega)) hh

/-- There is no zero of the sextic under the two neighboring constraints. -/
theorem sextic_ne {n j : ℤ} (hn : 2 < n) (h1 : n-1 ∣ 3*(j*(j-1)))
    (h2 : (n-1)*(n-2) ∣ j*(j-1)*(j-2)) : form (n-1) j (n-1) (3*j) ≠ 0 := by
  intro hf
  obtain ⟨k, hk⟩ := h1
  obtain ⟨u, hu⟩ := h2
  have hn2 := second (by omega : 1 < n-1) (k := (n-1)*u) (j := j)
    (by linear_combination hu) hf
  have hd : 3 ∣ n-1 := (label (.inl (dvd_mul_right _ _)) hf).resolve_left hn2
  have hj := first (by omega : 1 < n-1) hk hf hd
  have hku : k*(j-2) = 3*(n-2)*u := by
    apply mul_left_cancel₀ (show n-1 ≠ 0 by omega)
    linear_combination 3*hu - (j-2)*hk
  have hh : 3 ∣ k*(j-2) := by rw [hku]; exact (dvd_mul_right _ _).mul_right _
  obtain ⟨s, hs⟩ := (Int.prime_three.dvd_mul.mp hh).resolve_right (by omega)
  exact discriminant (s := s) (by omega : 1 < n-1) hd hj (by
    rw [hs] at hk
    apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
    linear_combination hk) hf

end Erdos699I3.ThirdCurve
