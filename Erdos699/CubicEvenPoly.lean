module

public import Erdos699.CubicValuation

/-!
# A polynomial for rational slopes with even denominator

Put `x = 2m j - a(n-1) - m`, `b = m-a`, `z = n-2`, `u = x²-m²`.
The polynomial below is a sum of terms

  H(b²,m²) (bx)^e u^j (1+z)^(6-j) z^i.

Here H is homogeneous of degree `6-j-e`; its coefficients are listed in
descending powers of the first variable. This representation gives the
factor `(n-1)^6` after multiplication by `3^6`. The first four coefficients
in z account for the factor `(n-2)^4`.
-/

@[expose] public section
namespace Erdos699I3.EvenSlope

structure Term where
  i : ℕ
  j : ℕ
  e : ℕ
  coeffs : List ℤ

def hom : List ℤ → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | c :: cs, r, s => c * r ^ cs.length + s * hom cs r s

def Term.base (t : Term) (m b x : ℤ) : ℤ :=
  hom t.coeffs (b ^ 2) (m ^ 2) * (b * x) ^ t.e * (x ^ 2 - m ^ 2) ^ t.j

def Term.eval (t : Term) (m b x z : ℤ) : ℤ :=
  t.base m b x * (z ^ t.i * (1 + z) ^ (6 - t.j))

def Term.jet (t : Term) (l : ℕ) : ℤ :=
  if t.i ≤ l then ((6 - t.j).choose (l - t.i) : ℤ) else 0

def terms : List Term :=
  [⟨0, 0, 0, [1, 50, -129, -4, 271, -270, 81]⟩,
   ⟨0, 0, 1, [-12, -60, 360, -600, 420, -108]⟩,
   ⟨0, 1, 0, [66, 270, -1260, 1500, -630, 54]⟩,
   ⟨0, 1, 1, [-220, 336, 312, -752, 324]⟩,
   ⟨0, 2, 0, [495, -588, -390, 564, -81]⟩,
   ⟨0, 2, 1, [-792, 1656, -936, 72]⟩,
   ⟨0, 3, 0, [924, -1380, 468, -12]⟩,
   ⟨0, 3, 1, [-792, 1040, -248]⟩,
   ⟨0, 4, 0, [495, -390, 31]⟩,
   ⟨0, 4, 1, [-220, 100]⟩,
   ⟨0, 5, 0, [66, -10]⟩,
   ⟨0, 5, 1, [-12]⟩,
   ⟨0, 6, 0, [1]⟩,
   ⟨1, 0, 0, [380, 8572, -29760, 34264, -15652, 2412, -216]⟩,
   ⟨1, 0, 1, [-3360, 1504, 15648, -22368, 8576, 0]⟩,
   ⟨1, 1, 0, [13200, -5184, -27840, 18432, 1392, 0]⟩,
   ⟨1, 1, 1, [-29920, 64704, -40224, 6016, -576]⟩,
   ⟨1, 2, 0, [43560, -63336, 21768, -2136, 144]⟩,
   ⟨1, 2, 1, [-41184, 46944, -6144, 384]⟩,
   ⟨1, 3, 0, [25872, -14304, 432, -64]⟩,
   ⟨1, 3, 1, [-9504, 1024, -64]⟩,
   ⟨1, 4, 0, [1980, 12, 8]⟩,
   ⟨2, 0, 0, [-6992, -34960, 107760, -85728, 23120, -3344, 144]⟩,
   ⟨2, 0, 1, [39744, -105536, 77952, 1920, -14272, 192]⟩,
   ⟨2, 1, 0, [-81312, 133008, -22416, -29040, -144, -96]⟩,
   ⟨2, 1, 1, [95040, -101760, 2304, 4480, -64]⟩,
   ⟨2, 2, 0, [-23760, -32720, 13600, 880, 16]⟩,
   ⟨2, 3, 0, [19008, -2736, -144, 0]⟩,
   ⟨3, 0, 0, [-98496, 290688, -319104, 161280, -35520, 1152, 0]⟩,
   ⟨3, 0, 1, [248832, -366336, 134400, -17664, 768, 0]⟩,
   ⟨3, 1, 0, [-228096, 118080, -43712, 6592, -320, 0]⟩]

def eval (ts : List Term) (m b x z : ℤ) : ℤ :=
  (ts.map fun t => t.eval m b x z).sum

def coeff (ts : List Term) (m b x : ℤ) (l : ℕ) : ℤ :=
  (ts.map fun t => t.base m b x * t.jet l).sum

def cubic (m b x : ℤ) : ℤ := (x - b) * ((x - b) ^ 2 - 4 * m ^ 2)

private lemma jetExpansion {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 6) (z : ℤ) :
    let c := fun l : ℕ => if i ≤ l then (j.choose (l - i) : ℤ) else 0
    z ^ 4 ∣ z ^ i * (1 + z) ^ j - (c 0 + z * c 1 + z ^ 2 * c 2 + z ^ 3 * c 3) := by
  dsimp only
  interval_cases i <;> interval_cases j <;> norm_num [Nat.choose] <;> ring_nf
  all_goals
    repeat' first
      | exact dvd_zero _
      | exact dvd_refl _
      | apply dvd_add
      | apply dvd_mul_of_dvd_left
      | exact pow_dvd_pow _ (by decide)

private lemma fourthExpansion {ts : List Term} (ht : ∀ t ∈ ts, t.i ≤ 3) (m b x z : ℤ) :
    z ^ 4 ∣ eval ts m b x z - (coeff ts m b x 0 + z * coeff ts m b x 1 +
      z ^ 2 * coeff ts m b x 2 + z ^ 3 * coeff ts m b x 3) := by
  induction ts with
  | nil => simp [eval, coeff]
  | cons t ts ih =>
    have h := jetExpansion (ht t (by simp)) (show 6 - t.j ≤ 6 by omega) z
    have hs := ih (fun t h => ht t (by simp [h]))
    convert dvd_add (h.mul_left (t.base m b x)) hs using 1
    simp only [eval, coeff, List.map_cons, List.sum_cons, Term.eval, Term.jet]
    ring

private lemma firstDivisor {ts : List Term} (ht : ∀ t ∈ ts, t.j ≤ 6)
    {m b x z : ℤ} (h : 1 + z ∣ 3 * (x ^ 2 - m ^ 2)) :
    (1 + z) ^ 6 ∣ 3 ^ 6 * eval ts m b x z := by
  induction ts with
  | nil => simp [eval]
  | cons t ts ih =>
    have hj := ht t (by simp)
    have h₁ : (1 + z) ^ 6 ∣ 3 ^ 6 * t.eval m b x z := by
      obtain ⟨u, hu⟩ := h
      refine ⟨hom t.coeffs (b ^ 2) (m ^ 2) * (b * x) ^ t.e * z ^ t.i *
        u ^ t.j * 3 ^ (6 - t.j), ?_⟩
      have hq := congrArg (fun v : ℤ => v ^ t.j) hu
      rw [mul_pow, mul_pow] at hq
      unfold Term.eval Term.base
      rw [show 3 ^ 6 = (3 : ℤ) ^ t.j * 3 ^ (6 - t.j) by
        rw [← pow_add, Nat.add_sub_of_le hj],
        show (1 + z) ^ 6 = (1 + z) ^ t.j * (1 + z) ^ (6 - t.j) by
          rw [← pow_add, Nat.add_sub_of_le hj]]
      linear_combination hom t.coeffs (b ^ 2) (m ^ 2) * (b * x) ^ t.e * z ^ t.i *
        3 ^ (6 - t.j) * (1 + z) ^ (6 - t.j) * hq
    rw [show eval (t :: ts) m b x z = t.eval m b x z + eval ts m b x z by simp [eval], mul_add]
    exact dvd_add h₁ (ih (fun t h => ht t (by simp [h])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma coeff0 (m b x : ℤ) :
    coeff terms m b x 0 = cubic m b x ^ 4 := by
  norm_num [terms, coeff, Term.base, Term.jet, hom, Nat.choose, cubic]
  ring

private def factor1 (m b x : ℤ) : ℤ :=
  -386 * b ^ 3 - 42 * b ^ 2 * x + 26 * b * m ^ 2 - 12 * b * x ^ 2 - 10 * m ^ 2 * x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma coeff1 (m b x : ℤ) :
    coeff terms m b x 1 = cubic m b x ^ 3 * factor1 m b x := by
  norm_num [terms, coeff, Term.base, Term.jet, hom, Nat.choose, cubic, factor1]
  ring

private def factor2 (m b x : ℤ) : ℤ :=
  -4697 * b ^ 6 - 8778 * b ^ 5 * x - 5702 * b ^ 4 * m ^ 2 + 3135 * b ^ 4 * x ^ 2
      + 5216 * b ^ 3 * m ^ 2 * x - 220 * b ^ 3 * x ^ 3 + 463 * b ^ 2 * m ^ 4 + 234 * b ^ 2 * m ^ 2 * x ^ 2
      - 254 * b * m ^ 4 * x + 100 * b * m ^ 2 * x ^ 3 - 40 * m ^ 6 + 47 * m ^ 4 * x ^ 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma coeff2 (m b x : ℤ) :
    coeff terms m b x 2 = cubic m b x ^ 2 * factor2 m b x := by
  norm_num [terms, coeff, Term.base, Term.jet, hom, Nat.choose, cubic, factor2]
  ring

private def factor3 (m b x : ℤ) : ℤ :=
  134728 * b ^ 9 - 32472 * b ^ 8 * x - 173592 * b ^ 7 * m ^ 2 + 396 * b ^ 7 * x ^ 2
      - 37584 * b ^ 6 * m ^ 2 * x + 59532 * b ^ 6 * x ^ 3 - 7164 * b ^ 5 * m ^ 4 + 142116 * b ^ 5 * m ^ 2 * x ^ 2
      - 23364 * b ^ 5 * x ^ 4 + 70380 * b ^ 4 * m ^ 4 * x - 40092 * b ^ 4 * m ^ 2 * x ^ 3
      + 1980 * b ^ 4 * x ^ 5 + 12572 * b ^ 3 * m ^ 6 - 34964 * b ^ 3 * m ^ 4 * x ^ 2
      + 4148 * b ^ 3 * m ^ 2 * x ^ 4 - 3636 * b ^ 2 * m ^ 6 * x + 60 * b ^ 2 * m ^ 4 * x ^ 3
      + 12 * b ^ 2 * m ^ 2 * x ^ 5 - 768 * b * m ^ 8 + 1604 * b * m ^ 6 * x ^ 2 - 416 * b * m ^ 4 * x ^ 4
      + 448 * m ^ 8 * x - 204 * m ^ 6 * x ^ 3 + 8 * m ^ 4 * x ^ 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma coeff3 (m b x : ℤ) :
    coeff terms m b x 3 = cubic m b x ^ 1 * factor3 m b x := by
  norm_num [terms, coeff, Term.base, Term.jet, hom, Nat.choose, cubic, factor3]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private lemma parityIdentity (m b t : ℤ) :
    128 ∣ eval terms m b (2 * t - b) (-2) - 64 * (m - b) ^ 12 := by
  refine ⟨9978 * b ^ 12 + 6 * b ^ 11 * m + 15420 * b ^ 11 * t - 27050 * b ^ 10 * m ^ 2 - 67122 * b ^ 10 * t ^ 2
      + 110 * b ^ 9 * m ^ 3 + 32672 * b ^ 9 * m ^ 2 * t + 72160 * b ^ 9 * t ^ 3 + 25704 * b ^ 8 * m ^ 4
      + 11490 * b ^ 8 * m ^ 2 * t ^ 2 - 70290 * b ^ 8 * t ^ 4 + 396 * b ^ 7 * m ^ 5 - 7816 * b ^ 7 * m ^ 4 * t
      - 10256 * b ^ 7 * m ^ 2 * t ^ 3 + 9504 * b ^ 7 * t ^ 5 - 11396 * b ^ 6 * m ^ 6
      - 9580 * b ^ 6 * m ^ 4 * t ^ 2 + 18280 * b ^ 6 * m ^ 2 * t ^ 4 + 2640 * b ^ 6 * t ^ 6
      + 396 * b ^ 5 * m ^ 7 - 2752 * b ^ 5 * m ^ 6 * t - 5504 * b ^ 5 * m ^ 4 * t ^ 3
      + 6336 * b ^ 5 * m ^ 2 * t ^ 5 + 12672 * b ^ 5 * t ^ 7 + 1946 * b ^ 4 * m ^ 8 + 7692 * b ^ 4 * m ^ 6 * t ^ 2
      + 4652 * b ^ 4 * m ^ 4 * t ^ 4 - 10256 * b ^ 4 * m ^ 2 * t ^ 6 - 11880 * b ^ 4 * t ^ 8
      + 110 * b ^ 3 * m ^ 9 - 660 * b ^ 3 * m ^ 8 * t - 2640 * b ^ 3 * m ^ 6 * t ^ 3
      - 1760 * b ^ 3 * m ^ 4 * t ^ 5 + 3520 * b ^ 3 * m ^ 2 * t ^ 7 + 3520 * b ^ 3 * t ^ 9
      - 210 * b ^ 2 * m ^ 10 - 354 * b ^ 2 * m ^ 8 * t ^ 2 + 632 * b ^ 2 * m ^ 6 * t ^ 4
      + 1264 * b ^ 2 * m ^ 4 * t ^ 6 - 528 * b ^ 2 * m ^ 2 * t ^ 8 - 1056 * b ^ 2 * t ^ 10
      + 6 * b * m ^ 11 + 4 * m ^ 12 + 18 * m ^ 10 * t ^ 2 + 6 * m ^ 8 * t ^ 4 - 48 * m ^ 6 * t ^ 6
      - 40 * m ^ 4 * t ^ 8 + 32 * m ^ 2 * t ^ 10 + 32 * t ^ 12, ?_⟩
  norm_num [eval, terms, Term.eval, Term.base, hom]
  ring

private lemma fourthDivisor {m b x z : ℤ} (hf : z ∣ cubic m b x) :
    z ^ 4 ∣ eval terms m b x z := by
  have hi : ∀ t ∈ terms, t.i ≤ 3 := by decide +kernel
  have h := fourthExpansion hi m b x z
  rw [coeff0, coeff1, coeff2, coeff3] at h
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := h
  refine ⟨v + u ^ 4 + u ^ 3 * factor1 m b x + u ^ 2 * factor2 m b x +
    u * factor3 m b x, ?_⟩
  rw [hu] at hv
  linear_combination hv

/-- The two independent divisors supplied by the two neighboring rows. -/
theorem poly_dvd {m b x z : ℤ} (h : 1 + z ∣ 3 * (x ^ 2 - m ^ 2))
    (hf : z ∣ cubic m b x) :
    (1 + z) ^ 6 * z ^ 4 ∣ 3 ^ 6 * eval terms m b x z := by
  have hp : IsCoprime (1 + z) z := ⟨1, -1, by ring⟩
  have hj : ∀ t ∈ terms, t.j ≤ 6 := by decide +kernel
  exact hp.pow.mul_dvd (firstDivisor hj h) ((fourthDivisor hf).mul_left _)

private lemma evalMod {z : ℤ} (hz : 128 ∣ z + 2) (m b x : ℤ) (ts : List Term) :
    eval ts m b x z ≡ eval ts m b x (-2) [ZMOD 128] := by
  have h : z ≡ -2 [ZMOD 128] := Int.modEq_iff_dvd.mpr (by
    convert dvd_neg.mpr hz using 1
    ring)
  induction ts with
  | nil => simp [eval]
  | cons t ts ih =>
    have ht := ((h.pow t.i).mul ((h.add_left 1).pow (6 - t.j))).mul_left (t.base m b x)
    simpa only [eval, Term.eval, List.map_cons, List.sum_cons] using ht.add ih

/-- At rows divisible by 128 the numerator is 64 modulo 128. -/
theorem poly_ne {m b x z : ℤ} (hz : 128 ∣ z + 2) (ha : Odd (m - b))
    (hx : 2 ∣ x + b) : eval terms m b x z ≠ 0 := by
  obtain ⟨t, ht⟩ := hx
  have step := parityIdentity m b t
  rw [show 2 * t - b = x by omega] at step
  have hc := Int.modEq_iff_dvd.mp (evalMod hz m b x terms)
  obtain ⟨v, hv⟩ := (ha.pow : Odd ((m - b) ^ 12))
  omega

end Erdos699I3.EvenSlope
