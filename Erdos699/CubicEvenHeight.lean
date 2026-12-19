module

public import Erdos699.CubicEvenPoly

/-!
# Size estimate for the polynomial at an even denominator

A term of degree `l = 2j + e` in the residual is bounded by its coefficient
norm times `m^(12-l) X^l n^k`, with `k = i + 6 - j`.
All terms except the twelfth power satisfy `4l + 5k ≤ 49` and `l ≤ 11`.
For the twelfth power we use `X ≤ mn`. The proof works throughout in ℤ.
-/

@[expose] public section
namespace Erdos699I3.EvenSlope

private def normCoeffs : List ℤ → ℤ
  | [] => 0
  | c :: cs => |c| + normCoeffs cs

private def total : List Term → ℤ
  | [] => 0
  | t :: ts => normCoeffs t.coeffs + total ts

private def Good (t : Term) : Prop :=
  t.j ≤ 6 ∧ 2 * (t.coeffs.length - 1) + 2 * t.e + 2 * t.j = 12 ∧
    ((2 * t.j + t.e ≤ 11 ∧ 4 * (2 * t.j + t.e) + 5 * (t.i + (6 - t.j)) ≤ 49) ∨
      (2 * t.j + t.e = 12 ∧ t.i + (6 - t.j) = 0))

private lemma norm_nonneg (cs : List ℤ) : 0 ≤ normCoeffs cs := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih => exact add_nonneg (abs_nonneg c) ih

private lemma total_nonneg (ts : List Term) : 0 ≤ total ts := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (norm_nonneg _) ih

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

private def monomial (t : Term) (m n X : ℤ) : ℤ :=
  m ^ (12 - (2 * t.j + t.e)) * X ^ (2 * t.j + t.e) * n ^ (t.i + (6 - t.j))

private lemma term_bound {m n b x z X : ℤ} {t : Term}
    (ht : Good t) (hb : |b| ≤ m) (hm : m ≤ X) (hx : |x| ≤ X)
    (hz : 0 ≤ z) (hzn : 1 + z ≤ n) :
    |t.eval m b x z| ≤ normCoeffs t.coeffs * monomial t m n X := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hb
  have hX : 0 ≤ X := hm0.trans hm
  have hn : 0 ≤ n := by omega
  have hu : |x ^ 2 - m ^ 2| ≤ X ^ 2 := by
    have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hx2
    have hm2 := pow_le_pow_left₀ hm0 hm 2
    rw [abs_le]
    constructor <;> linarith [sq_nonneg x, sq_nonneg m]
  have hmx : |b * x| ≤ m * X := by
    rw [abs_mul]
    exact mul_le_mul hb hx (abs_nonneg _) hm0
  have ha := hom_bound hb t.coeffs
  have hw := mul_le_mul
    (mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg _) hmx t.e)
      (by positivity) (mul_nonneg (norm_nonneg _) (by positivity)))
      (pow_le_pow_left₀ (abs_nonneg _) hu t.j) (by positivity)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (by positivity)))
    (mul_le_mul (pow_le_pow_left₀ hz (show z ≤ n by omega) t.i)
      (pow_le_pow_left₀ (by omega) hzn (6 - t.j)) (by positivity) (by positivity))
    (by positivity) (mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (by positivity)) (by positivity))
  unfold Term.eval Term.base
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul (z ^ t.i), abs_pow, abs_pow,
    abs_of_nonneg hz, abs_of_nonneg (show 0 ≤ 1 + z by omega)]
  apply hw.trans
  have hdeg : 12 - (2 * t.j + t.e) = 2 * (t.coeffs.length - 1) + t.e := by
    have := ht.2.1
    omega
  unfold monomial
  rw [hdeg]
  exact le_of_eq (by ring)

private lemma scaleBound {m n X B : ℤ} {l k : ℕ}
    (hm : 0 ≤ m) (hn : 1 ≤ n) (hx : 0 ≤ X) (hB : X ^ 5 ≤ B)
    (hB' : m ^ 5 * n ^ 4 ≤ B) (hl : l ≤ 11) (hk : 4 * l + 5 * k ≤ 49) :
    (m ^ (12 - l) * X ^ l * n ^ k) ^ 5 ≤ m ^ 5 * B ^ 11 * n ^ 5 := by
  have hn0 : 0 ≤ n := by omega
  have hb0 : 0 ≤ B := le_trans (by positivity) hB
  calc
    _ = m ^ (5 * (12 - l)) * X ^ (5 * l) * n ^ (5 * k) := by ring
    _ ≤ m ^ (5 * (12 - l)) * X ^ (5 * l) * n ^ (4 * (11 - l) + 5) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega)) (by positivity)
    _ = m ^ 5 * (X ^ 5) ^ l * (m ^ 5 * n ^ 4) ^ (11 - l) * n ^ 5 := by
      rw [show 5 * (12 - l) = 5 + 5 * (11 - l) by omega]
      ring
    _ ≤ m ^ 5 * B ^ l * B ^ (11 - l) * n ^ 5 := by gcongr
    _ = _ := by rw [mul_assoc (m ^ 5), ← pow_add, Nat.add_sub_of_le hl]

private lemma monomial_bound {m n X B : ℤ} {t : Term} (ht : Good t)
    (hm : 0 ≤ m) (hn : 1 ≤ n) (hx : 0 ≤ X) (hX : X ≤ m * n) (hB : X ^ 5 ≤ B)
    (hB' : m ^ 5 * n ^ 4 ≤ B) :
    monomial t m n X ^ 5 ≤ m ^ 5 * B ^ 11 * n ^ 5 := by
  unfold monomial
  rcases ht.2.2 with ⟨hl, hk⟩ | ⟨hl, hk⟩
  · exact scaleBound hm hn hx hB hB' hl hk
  · rw [hl, hk]
    have hu := scaleBound hm hn hx hB hB' (by decide : 11 ≤ 11) (by decide : 4 * 11 + 5 * 1 ≤ 49)
    apply le_trans _ hu
    apply pow_le_pow_left₀ (by positivity)
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hX (show 0 ≤ X ^ 11 by positivity)]

private lemma eval_bound {ts : List Term} {m n b x z X B : ℤ} (ht : ∀ t ∈ ts, Good t)
    (hb : |b| ≤ m) (hm : m ≤ X) (hx : |x| ≤ X) (hz : 0 ≤ z) (hzn : 1 + z ≤ n)
    (hX : X ≤ m * n) (hB : X ^ 5 ≤ B) (hB' : m ^ 5 * n ^ 4 ≤ B) :
    ∃ W : ℤ, 0 ≤ W ∧ |eval ts m b x z| ≤ total ts * W ∧
      W ^ 5 ≤ m ^ 5 * B ^ 11 * n ^ 5 := by
  have hm0 := (abs_nonneg b).trans hb
  have hx0 := hm0.trans hm
  have hn0 : 0 < n := by omega
  have hb0 : 0 ≤ B := le_trans (by positivity) hB
  induction ts with
  | nil =>
    refine ⟨0, le_rfl, by simp [eval, total], ?_⟩
    rw [zero_pow (by decide)]
    positivity
  | cons t ts ih =>
    obtain ⟨W, hw, he, hu⟩ := ih (fun t h => ht t (by simp [h]))
    let M := monomial t m n X
    have hm' : 0 ≤ M := by unfold M monomial; positivity
    refine ⟨max M W, le_max_of_le_right hw, ?_, ?_⟩
    · rw [show eval (t :: ts) m b x z = t.eval m b x z + eval ts m b x z by simp [eval],
        total, add_mul]
      apply (abs_add_le _ _).trans
      have hh := term_bound (ht t (by simp)) hb hm hx hz hzn
      exact add_le_add
        (hh.trans (mul_le_mul_of_nonneg_left (le_max_left M W) (norm_nonneg _)))
        (he.trans (mul_le_mul_of_nonneg_left (le_max_right M W) (total_nonneg _)))
    · rcases le_total M W with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h]
        exact monomial_bound (ht t (by simp)) hm0 (by omega) hx0 hX hB hB'

private lemma terms_good : ∀ t ∈ terms, Good t := by
  unfold Good
  decide +kernel

private lemma terms_total : total terms = 3784149 := by decide +kernel

/-- The nonzero polynomial bounds the row or the distance from the slope. -/
theorem poly_height {m n b x z X : ℤ} (hn : 4 ≤ n) (hz : z = n - 2)
    (hb : |b| ≤ m) (hm : m ≤ X) (hx : |x| ≤ X) (hX : X ≤ m * n)
    (hd : (1 + z) ^ 6 * z ^ 4 ∣ 3 ^ 6 * eval terms m b x z)
    (he : eval terms m b x z ≠ 0) :
    n ≤ 2 ^ 210 * m ^ 60 ∨ n ^ 9 ≤ 2 ^ 42 * m * X ^ 11 := by
  have hm0 := (abs_nonneg b).trans hb
  have hx0 := hm0.trans hm
  have hn0 : 0 < n := by omega
  have hz0 : 0 < z := by omega
  let B := max (X ^ 5) (m ^ 5 * n ^ 4)
  obtain ⟨W, hw, hW, hW'⟩ := eval_bound terms_good hb hm hx hz0.le (by omega)
    hX (le_max_left (X ^ 5) (m ^ 5 * n ^ 4)) (le_max_right _ _)
  rw [terms_total] at hW
  have hp : 0 < |3 ^ 6 * eval terms m b x z| :=
    abs_pos.mpr (mul_ne_zero (by decide) he)
  have h := Int.le_of_dvd hp ((dvd_abs _ _).mpr hd)
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3 ^ 6)] at h
  have hs : n ^ 10 ≤ 2 ^ 10 * ((1 + z) ^ 6 * z ^ 4) := by
    calc
      n ^ 10 = n ^ 6 * n ^ 4 := by ring
      _ ≤ (2 * (1 + z)) ^ 6 * (2 * z) ^ 4 := by gcongr <;> omega
      _ = _ := by ring
  have hr : n ^ 10 ≤ 2 ^ 42 * W := by linarith only [hW, h, hs, hw]
  have ht : n ^ 45 ≤ 2 ^ 210 * m ^ 5 * B ^ 11 := by
    apply le_of_mul_le_mul_right _ (show 0 < n ^ 5 by positivity)
    unfold B
    linarith only [pow_le_pow_left₀ (by positivity) hr 5, hW']
  unfold B at ht
  rcases le_total (X ^ 5) (m ^ 5 * n ^ 4) with hq | hq
  · left
    rw [max_eq_right hq] at ht
    apply le_of_mul_le_mul_right _ (show 0 < n ^ 44 by positivity)
    linarith only [ht]
  · right
    rw [max_eq_left hq] at ht
    by_contra! hlt
    have hu := pow_lt_pow_left₀ hlt (by positivity) (by decide : (5 : ℕ) ≠ 0)
    linarith only [ht, hu]

end Erdos699I3.EvenSlope
