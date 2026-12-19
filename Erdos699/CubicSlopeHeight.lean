module

public import Erdos699.CubicSlopeTables

/-!
# Height comparison for the two cancellation identities

Every monomial of residual degree l and row degree k satisfies
4(l-2)+5k ≤ 49, except for l = 14 and k = 0. For l = 0 or 1 a
lower bound for the residual gives the corresponding comparison.
-/

@[expose] public section
namespace Erdos699I3.SlopeElim
open EvenSlope
set_option exponentiation.threshold 1024

private def Shape (l k : ℕ) : Prop :=
  (l = 0 ∧ k ≤ 11) ∨ (l = 1 ∧ k ≤ 10) ∨ (l = 14 ∧ k = 0) ∨
  (2 ≤ l ∧ l ≤ 13 ∧ 4*(l-2)+5*k ≤ 49)

private def Rated (t : Term) : Prop :=
  2*(t.coeffs.length-1)+2*t.e+2*t.j = 14 ∧ Shape (2*t.j+t.e) t.i

private lemma ta_shape : ∀ t ∈ ta, Rated t := by unfold Rated Shape; decide +kernel
private lemma tb_shape : ∀ t ∈ tb, Rated t := by unfold Rated Shape; decide +kernel
private lemma ta_sum : total ta ≤ 2^31 := by decide +kernel
private lemma tb_sum : total tb ≤ 2^31 := by decide +kernel

private lemma norm_nonneg (cs : List ℤ) : 0 ≤ normCoeffs cs := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih => exact add_nonneg (abs_nonneg c) ih

private lemma hom_bound {m b : ℤ} (hb : |b| ≤ m) (cs : List ℤ) :
    |hom cs (b ^ 2) (m ^ 2)| ≤ normCoeffs cs * (m ^ 2) ^ (cs.length - 1) := by
  have hm : 0 ≤ m := (abs_nonneg b).trans hb
  have hp : |b ^ 2| ≤ m ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  induction cs with
  | nil => simp [hom, normCoeffs]
  | cons c cs ih =>
    cases cs with
    | nil => simp [hom, normCoeffs]
    | cons a cs =>
      rw [hom, normCoeffs]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg m)]
      have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp
        (a :: cs).length) (abs_nonneg c)
      have hw := add_le_add ha (mul_le_mul_of_nonneg_left ih (sq_nonneg m))
      apply hw.trans
      simp only [List.length_cons, Nat.add_sub_cancel, pow_succ]
      exact le_of_eq (by ring)

private lemma mono {m X D : ℤ} (hm : 1 ≤ m) (hD : 1 ≤ D) (hX : m ≤ X)
    (hc : 2^210*m^60 ≤ D) (hlow : D^2 ≤ 8*X^3) (hhigh : 2^42*m*X^11 ≤ D^9)
    {l k : ℕ} (hs : Shape l k) :
    2^42 * (m^(14-l)*X^l*D^k) ≤ X^2*D^10 := by
  have hm0 : 0 < m := by omega
  have hX0 : 0 < X := by omega
  have hD0 : 0 < D := by omega
  have hp : X^11 ≤ D^9 := (le_mul_of_one_le_left (by positivity : 0 ≤ X^11)
    (show 1 ≤ 2^42*m by omega)).trans hhigh
  rcases hs with ⟨rfl,hk⟩ | ⟨rfl,hk⟩ | ⟨rfl,rfl⟩ | ⟨hl,hu,hk⟩
  · have hw : 2^42*m^14*D ≤ X^2 := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (sq_nonneg X)
      have hu : 2^132*m^42 ≤ D := le_trans (by gcongr <;> norm_num) hc
      linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ D^3),
        pow_le_pow_left₀ (sq_nonneg D) hlow 2]
    calc
      _ ≤ 2^42*(m^(14-0)*X^(0:ℕ)*D^11) := by gcongr
      _ = (2^42*m^14*D)*D^10 := by norm_num; ring
      _ ≤ _ := by gcongr
  · have hw : 2^42*m^13 ≤ X := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hX0.le
      have hu : 2^129*m^39 ≤ D := le_trans (by gcongr <;> norm_num) hc
      have hv : D ≤ D^2 := by simpa using pow_le_pow_right₀ hD (by decide : (1:ℕ) ≤ 2)
      linarith only [hu, hlow, hv]
    calc
      _ = (2^42*m^13)*X*D^k := by norm_num; ring
      _ ≤ X*X*D^10 := by gcongr
      _ = _ := by ring
  · have hx : X ≤ D := by
      apply le_of_pow_le_pow_left₀ (by decide : (11:ℕ) ≠ 0) hD0.le
      exact hp.trans (pow_le_pow_right₀ hD (by decide))
    have ha : 2^42*X^11 ≤ D^9 :=
      (mul_le_mul_of_nonneg_right (by omega : (2:ℤ)^42 ≤ 2^42*m) (by positivity)).trans hhigh
    calc
      _ = X^2 * ((2^42*X^11)*X) := by norm_num; ring
      _ ≤ X^2 * (D^9*D) := by gcongr
      _ = _ := by ring
  · let r := l-2
    let v := 110-(9*r+11*k)
    have hv : 9*r+11*k ≤ 110 := by unfold r; omega
    have hw : 11-r ≤ 5*v := by unfold v r; omega
    have hr : r ≤ 11 := by unfold r; omega
    have hm1 : 1 ≤ 2^42*m^12 := by
      have hh : 0 < m^12 := by positivity
      omega
    have hm5 : (2^42*m^12)^5 ≤ D := by convert hc using 1; ring
    have hm' : (2^42*m^12)^(11-r) ≤ D^v := by
      calc
        _ ≤ (2^42*m^12)^(5*v) := pow_le_pow_right₀ hm1 hw
        _ = ((2^42*m^12)^5)^v := pow_mul _ _ _
        _ ≤ _ := by gcongr
    have he : X^l = X^2 * X^r := by unfold r; rw [← pow_add, Nat.add_sub_of_le hl]
    have hh : 2^42*m^(14-l) * X^r * D^k ≤ D^10 := by
      apply le_of_pow_le_pow_left₀ (by decide : (11:ℕ) ≠ 0) (by positivity)
      calc
        _ = (2^42)^(11-r+r) * m^(12*(11-r)+r) * X^(11*r) * D^(11*k) := by
          rw [Nat.sub_add_cancel hr, show 12*(11-r)+r = (14-l)*11 by unfold r; omega]
          ring
        _ = (2^42*m^12)^(11-r) * (2^42*m*X^11)^r * D^(11*k) := by ring
        _ ≤ D^v * (D^9)^r * D^(11*k) := by gcongr
        _ = D^(v+(9*r+11*k)) := by ring
        _ = _ := by unfold v; rw [Nat.sub_add_cancel hv]; ring
    calc
      _ = X^2 * (2^42*m^(14-l)*X^r*D^k) := by rw [he]; ring
      _ ≤ _ := by gcongr

private lemma bound {t : Term} (ht : Rated t) {m b x D : ℤ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hb : |b| ≤ m) (hX : m ≤ |x|)
    (hc : 2^210*m^60 ≤ D) (hlow : D^2 ≤ 8*|x|^3) (hhigh : 2^42*m*|x|^11 ≤ D^9) :
    2^42 * |t.base m b x * D^t.i| ≤ normCoeffs t.coeffs * (|x|^2 * D^10) := by
  have hm0 : 0 < m := by omega
  have hD0 : 0 < D := by omega
  have hu : |x^2-m^2| ≤ |x|^2 := by
    have h := pow_le_pow_left₀ hm0.le hX 2
    rw [sq_abs] at h ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_self _ (sq_nonneg _)
  have hv : |b*x| ≤ m*|x| := by rw [abs_mul]; gcongr
  have ha := hom_bound hb t.coeffs
  have hw := mul_le_mul
    (mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg _) hv t.e)
      (by positivity) (mul_nonneg (norm_nonneg _) (by positivity)))
      (pow_le_pow_left₀ (abs_nonneg _) hu t.j) (by positivity)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (by positivity)))
    (le_refl (D^t.i)) (by positivity) (by
      exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
        (by positivity)) (by positivity))
  have he : 14 - (2*t.j+t.e) = 2*(t.coeffs.length-1) + t.e := by
    have := ht.1
    omega
  have hh := mul_le_mul_of_nonneg_left (mono hm hD hX hc hlow hhigh ht.2)
    (norm_nonneg t.coeffs)
  unfold Term.base
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_of_pos hD0]
  rw [he] at hh
  apply (mul_le_mul_of_nonneg_left hw (by decide : (0:ℤ) ≤ 2^42)).trans
  convert hh using 1
  ring

private lemma bound_sum {ts : List Term} (ht : ∀ t ∈ ts, Rated t) {m b x D : ℤ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hb : |b| ≤ m) (hX : m ≤ |x|)
    (hc : 2^210*m^60 ≤ D) (hlow : D^2 ≤ 8*|x|^3) (hhigh : 2^42*m*|x|^11 ≤ D^9) :
    2^42 * |value ts m b x D| ≤ total ts * (|x|^2 * D^10) := by
  induction ts with
  | nil => simp [value, total]
  | cons t ts ih =>
    have hh := bound (ht t (by simp)) hm hD hb hX hc hlow hhigh
    have hi := ih (fun t h => ht t (by simp [h]))
    rw [show value (t :: ts) m b x D = t.base m b x * D^t.i + value ts m b x D by
      simp [value], total]
    linarith only [hh, hi, abs_add_le (t.base m b x * D^t.i) (value ts m b x D)]

private lemma force {ts : List Term} (ht : ∀ t ∈ ts, Rated t) (hs : total ts ≤ 2^31)
    {m b x D : ℤ} (hm : 1 ≤ m) (hD : 2 ≤ D) (hb : |b| ≤ m) (hX : m ≤ |x|)
    (hc : 2^210*m^60 ≤ D) (hlow : D^2 ≤ 8*|x|^3) (hhigh : 2^42*m*|x|^11 ≤ D^9)
    (hd : x^2*D^6*(D-1)^4 ∣ 729*value ts m b x D) : value ts m b x D = 0 := by
  by_contra hne
  have hD0 : 0 < D := by omega
  have hh := bound_sum ht hm (by omega) hb hX hc hlow hhigh
  have hh' := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ |x|^2*D^10)
  have hp : 0 < |729*value ts m b x D| := abs_pos.mpr (mul_ne_zero (by decide) hne)
  have hw := Int.le_of_dvd hp ((dvd_abs _ _).mpr hd)
  have hm0 : 0 < m := by omega
  have ht0 : 0 < m^60 := by positivity
  have h8 : 8 ≤ D := by omega
  have hd4 : D^4 ≤ 2*(D-1)^4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 7*D) (by omega : 7*D ≤ 8*(D-1)) 4
    linarith only [h, show 0 ≤ (D-1)^4 by positivity]
  have hc' : |x|^2*D^10 ≤ 2*(x^2*D^6*(D-1)^4) := by
    rw [sq_abs]
    calc
      _ = x^2*D^6*D^4 := by ring
      _ ≤ x^2*D^6*(2*(D-1)^4) := by gcongr
      _ = _ := by ring
  rw [abs_mul, abs_of_pos (by decide : (0:ℤ)<729)] at hp hw
  linarith only [hh, hh', hp, hw, hc']

/-- A zero of the large polynomial forces both smaller equations. -/
theorem equations {m b x D : ℤ}
    (hm : 1 ≤ m) (hD : 2 ≤ D) (hb : |b| ≤ m) (hX : m ≤ |x|)
    (hc : 2^210*m^60 ≤ D) (hlow : D^2 ≤ 8*|x|^3) (hhigh : 2^42*m*|x|^11 ≤ D^9)
    (hd : D^3*(D-1)^2 ∣ 27*S m b x D) (hr : R m b x D = 0) :
    A m b x D = 0 ∧ B m b x D = 0 := by
  obtain ⟨r,hr'⟩ := hd
  have hx : x ≠ 0 := fun he => by rw [he, abs_zero] at hX; omega
  have he : value ta m b x D = x^2*A m b x D := by rw [eval_a, H, hr]; ring
  have ha : A m b x D = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [mul_zero, ← he]
    apply force ta_shape ta_sum hm hD hb hX hc hlow hhigh
    rw [he]
    refine ⟨r^2 + 1944*b^2*A₀ m b*r - 1679616*b^4*B₀ m b, ?_⟩
    unfold A
    linear_combination x^2*(27*S m b x D + D^3*(D-1)^2*r +
      1944*b^2*A₀ m b*D^3*(D-1)^2)*hr'
  refine ⟨ha, ?_⟩
  have he' : value tb m b x D = x^2*B m b x D := by rw [eval_b, H, hr, ha]; ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [mul_zero, ← he']
  apply force tb_shape tb_sum hm hD hb hX hc hlow hhigh
  rw [he']
  refine ⟨3*r^2 - 648*b^2*L₀ m b*r + 419904*b^4*K₀ m b, ?_⟩
  unfold B
  linear_combination x^2*(3*(27*S m b x D + D^3*(D-1)^2*r) -
    648*b^2*L₀ m b*D^3*(D-1)^2)*hr'

end Erdos699I3.SlopeElim
