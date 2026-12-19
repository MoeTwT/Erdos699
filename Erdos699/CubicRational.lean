module

public import Erdos699.CubicValuation

/-!
# Rational slopes in the cubic case

For a hypothetical bad pair take an integer slope numerator `a` and denominator
`q`, and write `w = qj - a(n-1)`. At the three residues `r = 0, 1, 2`, consider
`Pᵣ = w(w-q) - (n-1)(qr-a)(qr-a-q)`. Each `3Pᵣ` is divisible by `n-1`, while
the product of the three `Pᵣ` is divisible by `n-2`. The key point is to exclude
zero factors before bounding that product.

This gives the first inequality of (1) in `research/CubicFarey.md` and its
higher-digit consequence. For a square or twice a square, a further application
of the digit inequalities bounds prime powers dividing the predecessor of its
root. All estimates here are integer inequalities.
-/

@[expose] public section

namespace Erdos699I3

private def slopePoly (n j q a r : ℤ) : ℤ :=
  (q * j - a * (n - 1)) * (q * j - a * (n - 1) - q) -
    (n - 1) * ((q * r - a) * (q * r - a - q))

private lemma slope_prev_dvd {n j : ℤ} (q a r : ℤ)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) : n - 1 ∣ 3 * slopePoly n j q a r := by
  obtain ⟨k, hk⟩ := h1
  refine ⟨q ^ 2 * k + 3 * (a ^ 2 * (n - 1) - a * q * (2 * j - 1) -
    (q * r - a) * (q * r - a - q)), ?_⟩
  unfold slopePoly
  linear_combination q ^ 2 * hk

private lemma slope_mod {n j q a : ℤ} (r : ℤ) :
    slopePoly n j q a r ≡ q * (j - r) * (q * (j + r - 1) - 2 * a) [ZMOD n - 2] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(q * r - a) * (q * r - a - q) + a * q * (2 * j - 1) - a ^ 2 * n, ?_⟩
  unfold slopePoly
  ring

private lemma slope_prod_dvd {n j q a : ℤ} (h1 : n - 1 ∣ 3 * (j * (j - 1)))
    (h2 : n - 2 ∣ j * (j - 1) * (j - 2)) :
    (n - 1) ^ 3 * (n - 2) ∣
      27 * (slopePoly n j q a 0 * slopePoly n j q a 1 * slopePoly n j q a 2) := by
  have hp : IsCoprime (n - 1) (n - 2) := ⟨1, -1, by ring⟩
  apply hp.pow_left.mul_dvd
  · have ht := mul_dvd_mul (mul_dvd_mul (slope_prev_dvd q a 0 h1)
      (slope_prev_dvd q a 1 h1)) (slope_prev_dvd q a 2 h1)
    convert ht using 1 <;> ring
  · apply Dvd.dvd.mul_left
    apply Int.modEq_zero_iff_dvd.mp
    apply ((slope_mod 0).mul (slope_mod 1) |>.mul (slope_mod 2)).trans
    apply Int.modEq_zero_iff_dvd.mpr
    obtain ⟨k, hk⟩ := h2
    refine ⟨q ^ 3 * k * (q * (j - 1) - 2 * a) * (q * j - 2 * a) *
      (q * (j + 1) - 2 * a), ?_⟩
    linear_combination q ^ 3 * (q * (j - 1) - 2 * a) * (q * j - 2 * a) *
      (q * (j + 1) - 2 * a) * hk

/-- A small multiplier carrying the column to a multiple of the second neighbor
would give a still smaller positive multiple of the first neighbor. -/
private lemma slope_multiplier {n j k : ℤ} (hj : 0 < j) (hjn : j < n - 2)
    (hk : 0 < k) (h1 : n - 1 ∣ 3 * (j * (j - 1))) (hd : n - 2 ∣ k * j) :
    n - 1 < 6 * k ^ 2 := by
  obtain ⟨x, hx⟩ := hd
  have hN : 0 < n - 2 := by omega
  have hx0 : 0 < x := pos_of_mul_pos_right (hx ▸ mul_pos hk hj) hN.le
  have hxk : x < k := by
    apply lt_of_mul_lt_mul_left _ hN.le
    rw [← hx, mul_comm (n - 2)]
    exact mul_lt_mul_of_pos_left hjn hk
  have h : n - 1 ∣ 3 * (x * (x + k)) := by
    obtain ⟨v, hv⟩ := h1
    refine ⟨k ^ 2 * v - 3 * x * ((n - 3) * x - k), ?_⟩
    calc
      _ = 3 * ((n - 2) * x * ((n - 2) * x - k)) -
          3 * (n - 1) * x * ((n - 3) * x - k) := by ring
      _ = k ^ 2 * (3 * (j * (j - 1))) -
          3 * (n - 1) * x * ((n - 3) * x - k) := by rw [← hx]; ring
      _ = _ := by rw [hv]; ring
  have hl := Int.le_of_dvd (by positivity) h
  linarith only [hl, mul_pos (sub_pos.mpr hxk) (show 0 < 2 * k + x by positivity)]

private lemma slope_zero_ne {n j q a : ℤ} (hj : 3 < j) (hjn : j < n - 2)
    (hq : 1 ≤ q) (ha : 0 ≤ a) (haq : a ≤ q) (h4 : 4 ∣ n)
    (hn : 2 ^ 18 * q ^ 6 ≤ n)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) (h2 : n - 2 ∣ j * (j - 1) * (j - 2)) :
    slopePoly n j q a 0 ≠ 0 := by
  intro he
  by_cases ha0 : a = 0
  · have hx : 0 < q * (j - 1) := mul_pos (by omega) (by omega)
    have hy : 0 < q * j := mul_pos (by omega) (by omega)
    have hh : slopePoly n j q a 0 = q * j * (q * (j - 1)) := by
      unfold slopePoly; rw [ha0]; ring
    exact (mul_pos hy hx).ne' (hh.symm.trans he)
  by_cases hmid : 2 * a = q
  · have hh : slopePoly n j q a 0 = a ^ 2 * ((n - 2 * j) ^ 2 - 3 * n + 2) := by
      unfold slopePoly; rw [← hmid]; ring
    rw [hh] at he
    have hx := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 ha0)
    have hd : 4 ∣ (n - 2 * j) ^ 2 := by
      obtain ⟨r, hr⟩ := (show 2 ∣ n - 2 * j by omega)
      exact ⟨r ^ 2, by rw [hr]; ring⟩
    omega
  have hq0 : 0 < q := by omega
  have hq6 : 1 ≤ q ^ 6 := one_le_pow₀ hq
  have hd : n - 2 ∣ q * j * (q * (j - 1) - 2 * a) := by
    have hm := slope_mod (n := n) (j := j) (q := q) (a := a) 0
    rw [he, sub_zero, add_zero] at hm
    exact Int.modEq_zero_iff_dvd.mp hm.symm
  let k := 2 * q * a * (q - 2 * a)
  have hdiv : n - 2 ∣ k * j := by
    have h := dvd_sub (hd.mul_right (q * (j - 1) + 2 * a - q)) (h2.mul_left (q ^ 3))
    convert h using 1
    unfold k
    ring
  have hpos : 0 < |k| := abs_pos.mpr (by
    unfold k
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq0.ne') ha0)
      (sub_ne_zero.mpr (Ne.symm hmid)))
  have hsmall : |k| ≤ 2 * q ^ 3 := by
    unfold k
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q * a)]
    have hA : |q - 2 * a| ≤ q := abs_le.mpr (by omega)
    calc
      _ ≤ 2 * q * q * q := mul_le_mul (mul_le_mul_of_nonneg_left haq (by positivity))
        hA (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hm := slope_multiplier (by omega) hjn hpos h1
    (show n - 2 ∣ |k| * j by
      rw [← abs_of_pos (show 0 < j by omega), ← abs_mul]
      exact (dvd_abs _ _).mpr hdiv)
  have hu := pow_le_pow_left₀ hpos.le hsmall 2
  linarith only [hm, hu, hn, hq6]

private lemma slope_two_ne {n j q a : ℤ} (hj : 3 < j) (hjn : 2 * j < n)
    (hq : 1 ≤ q) (ha : 0 ≤ a) (haq : 2 * a ≤ q) (h4 : 4 ∣ n)
    (hn : 2 ^ 18 * q ^ 6 ≤ n)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) (h2 : n - 2 ∣ j * (j - 1) * (j - 2)) :
    slopePoly n j q a 2 ≠ 0 := by
  have h1c : n - 1 ∣ 3 * ((n - j) * (n - j - 1)) := by
    obtain ⟨k, hk⟩ := h1
    refine ⟨k + 3 * (n - 2 * j), ?_⟩
    linear_combination hk
  have h2c : n - 2 ∣ (n - j) * (n - j - 1) * (n - j - 2) := by
    obtain ⟨k, hk⟩ := h2
    refine ⟨n * (n - 1) - 3 * j * (n - j) - k, ?_⟩
    linear_combination -hk
  rw [show slopePoly n j q a 2 = slopePoly n (n - j) q (q - a) 0 by
    unfold slopePoly; ring]
  exact slope_zero_ne (by omega) (by omega) hq (by omega) (by omega) h4 hn h1c h2c

private lemma slope_one_ne {n j q a : ℤ} (hj : 3 < j)
    (hq : 1 ≤ q) (ha : 0 ≤ a) (haq : 2 * a ≤ q) (hn : 2 ^ 18 * q ^ 6 ≤ n) :
    slopePoly n j q a 1 ≠ 0 := by
  have hq0 : 0 < q := by omega
  have hj0 : 0 < j := by omega
  have he : slopePoly n j q a 1 =
      (q * j - a * (n - 1)) * (q * j - a * (n - 1) - q) + (n - 1) * (a * (q - a)) := by
    unfold slopePoly; ring
  rw [he]
  by_cases ha0 : a = 0
  · rw [ha0]
    have ht : 0 < q * j - q := by nlinarith
    simpa using (mul_pos (mul_pos hq0 hj0) ht).ne'
  have hs : q ^ 2 ≤ q ^ 6 := pow_le_pow_right₀ hq (by decide)
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have ht : 1 ≤ a * (q - a) := one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ n - 1 by omega)
  have hv := sq_nonneg (2 * (q * j - a * (n - 1)) - q)
  exact ne_of_gt (by linarith only [hs, hq2, hu, hn, hv])

private lemma slope_upper {n j q a r X : ℤ} (hn : 240 ≤ n)
    (ha : 0 ≤ a) (haq : 2 * a ≤ q) (hr : 0 ≤ r) (hr2 : r ≤ 2)
    (hx : 4 * |q * j - a * n| ^ 2 ≤ X) (hy : 64 * n * q ^ 2 ≤ X) :
    10 * |slopePoly n j q a r| ≤ 3 * X := by
  have hq : 0 ≤ q := by omega
  have hw : |q * j - a * (n - 1)| ≤ |q * j - a * n| + q := by
    rw [show q * j - a * (n - 1) = q * j - a * n + a by ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg ha]; omega)
  have hw' : |q * j - a * (n - 1) - q| ≤ |q * j - a * n| + q := by
    rw [show q * j - a * (n - 1) - q = q * j - a * n - (q - a) by ring]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (show 0 ≤ q - a by omega)]; omega)
  have hroot : |(q * r - a) * (q * r - a - q)| ≤ 2 * q ^ 2 := by
    have hrl : 0 ≤ q * r - a + q := by have := mul_nonneg hq hr; omega
    have hru : 0 ≤ 2 * q - (q * r - a) := by
      have := mul_le_mul_of_nonneg_left hr2 hq
      omega
    apply abs_le.mpr
    constructor
    · linarith only [sq_nonneg (2 * (q * r - a) - q), sq_nonneg q]
    · linarith only [mul_nonneg hrl hru]
  have hU : |slopePoly n j q a r| ≤ (|q * j - a * n| + q) ^ 2 +
      (n - 1) * (2 * q ^ 2) := by
    unfold slopePoly
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul (n - 1), abs_of_nonneg (show 0 ≤ n - 1 by omega), pow_two]
    exact add_le_add (mul_le_mul hw hw' (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hroot (by omega))
  linarith only [hU, sq_nonneg (|q * j - a * n| - 16 * q),
    mul_le_mul_of_nonneg_right hn (sq_nonneg q), hx, hy, sq_nonneg q]

private lemma slope_estimate {n j q a : ℤ} (hj : 3 < j) (hjn : 2 * j < n)
    (hq : 1 ≤ q) (ha : 0 ≤ a) (haq : 2 * a ≤ q) (h4 : 4 ∣ n)
    (hn : 2 ^ 18 * q ^ 6 ≤ n)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) (h2 : n - 2 ∣ j * (j - 1) * (j - 2)) :
    n ^ 2 < 8 * |q * j - a * n| ^ 3 := by
  have hn' : 240 ≤ n := by have := one_le_pow₀ hq (n := 6); omega
  have hn0 : 0 < n := by omega
  have h0 := slope_zero_ne hj (by omega) hq ha (show a ≤ q by omega) h4 hn h1 h2
  have hmid := slope_one_ne hj hq ha haq hn
  have hlast := slope_two_ne hj hjn hq ha haq h4 hn h1 h2
  have hd := slope_prod_dvd (q := q) (a := a) h1 h2
  have hl := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by norm_num : (27 : ℤ) ≠ 0)
    (mul_ne_zero (mul_ne_zero h0 hmid) hlast))) ((dvd_abs _ _).mpr hd)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (27 : ℤ))] at hl
  by_contra! hD
  let X := max (4 * |q * j - a * n| ^ 2) (64 * n * q ^ 2)
  have hX : 0 ≤ X := le_trans (by positivity) (le_max_left _ _)
  have hx3 : X ^ 3 ≤ n ^ 4 := by
    unfold X
    rcases le_total (4 * |q * j - a * n| ^ 2) (64 * n * q ^ 2) with h | h
    · rw [max_eq_right h]
      linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ n ^ 3 by positivity)]
    · rw [max_eq_left h]
      linarith only [pow_le_pow_left₀ (by positivity) hD 2]
  have hupper := fun (r : ℤ) (hr : 0 ≤ r) (hr2 : r ≤ 2) =>
    slope_upper (j := j) (X := X) hn' ha haq hr hr2 (le_max_left _ _) (le_max_right _ _)
  have hfirst := hupper 0 (by decide) (by decide)
  have hsecond := hupper 1 (by decide) (by decide)
  have hthird := hupper 2 (by decide) (by decide)
  have htotal := mul_le_mul (mul_le_mul hfirst hsecond (by positivity) (by positivity))
    hthird (by positivity) (by positivity)
  have hbase : 3 * n ^ 4 ≤ 4 * ((n - 1) ^ 3 * (n - 2)) := by
    have hshift := pow_le_pow_left₀ (by positivity) (show 15 * n ≤ 16 * (n - 2) by omega) 4
    have hpow := pow_le_pow_left₀ (show 0 ≤ n - 2 by omega) (show n - 2 ≤ n - 1 by omega) 3
    linarith only [hshift, mul_le_mul_of_nonneg_right hpow (show 0 ≤ n - 2 by omega),
      show 0 ≤ n ^ 4 by positivity]
  linarith only [htotal, hbase, hl, hx3, show 0 < n ^ 4 by positivity]

private lemma nat_dist_cast (x y : ℕ) : (Nat.dist x y : ℤ) = |(x : ℤ) - y| := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr h))]

/-- For all small-denominator slopes in the admissible interval, a bad column
satisfies `|qj - an| > n^(2/3)/2`. No coprimality of `a` and `q` is needed. -/
theorem i3_rational_bound {n j q a : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hq : 1 ≤ q) (haq : 2 * a ≤ q) (hn : 2 ^ 18 * q ^ 6 ≤ n) :
    n ^ 2 < 8 * (Nat.dist (q * j) (a * n)) ^ 3 := by
  obtain ⟨h4, hjn', h1, h2⟩ := i3_constraints hj hjn hg
  have ht : n - 2 ∣ j * (j - 1) * (j - 2) := (Nat.dvd_mul_left _ (n - 1)).trans h2
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega,
    show 1 ≤ j by omega] at h4 hj hjn' h1 ht hq haq hn ⊢
  rw [nat_dist_cast, Nat.cast_mul, Nat.cast_mul]
  exact slope_estimate hj hjn' hq (by positivity) haq h4 hn h1 ht

/-- The one-third line, including columns on either side of it. -/
theorem i3_near_third {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hn : 2 ^ 18 * 3 ^ 6 ≤ n) :
    n ^ 2 < 8 * (Nat.dist (3 * j) n) ^ 3 := by
  simpa only [one_mul] using i3_rational_bound (q := 3) (a := 1)
    hj hjn hg (by decide) (by decide) hn

/-- Every power `P = p ^ k` of an active prime forces the corresponding initial
digit block of the column to be bounded by the same block of the row. -/
theorem i3_active_power_bound {n j p k : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hp : p.Prime) (hne : p ≠ 2) (hactive : p ∣ n.choose 3)
    (hle : p ^ k ≤ n) (hn : 2 ^ 18 * (n / p ^ k) ^ 6 ≤ n) :
    n ^ 2 < 8 * ((n / p ^ k) * (n % p ^ k)) ^ 3 := by
  let P := p ^ k
  let q := n / P
  let a := j / P
  have hP : 0 < P := pow_pos hp.pos _
  have hq : 1 ≤ q := Nat.div_pos hle hP
  have ha : 2 * a ≤ q := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self j P)).trans hjn
  have hnond : ¬ p ∣ n.choose j := fun h => hne (hg p hp (Nat.dvd_gcd hactive h))
  have hr : j % P ≤ n % P :=
    digit_lemma hp (Nat.mod_le n P) (Nat.mod_lt n hP) (Nat.dvd_sub_mod n) (by omega) hnond
  have hdist : Nat.dist (q * j) (a * n) ≤ q * (n % P) := by
    have hj' : q * j = q * (P * a) + q * (j % P) := by
      rw [← mul_add, show P * a + j % P = j from Nat.div_add_mod j P]
    have hn' : a * n = q * (P * a) + a * (n % P) := by
      rw [show q * (P * a) = a * (P * q) by ring, ← mul_add,
        show P * q + n % P = n from Nat.div_add_mod n P]
    rw [hj', hn', Nat.dist_eq_max_sub_min]
    have hs := Nat.mul_le_mul_left q hr
    have ht := Nat.mul_le_mul_right (n % P) (show a ≤ q by omega)
    omega
  exact (i3_rational_bound hj hjn hg hq ha hn).trans_le
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hdist 3))


/-! ## Prime powers dividing the predecessor of a square root -/

private lemma square_small_multiple {m z : ℤ} (hd : m ∣ z) (hl : |z| < m) : z = 0 := by
  by_contra h
  exact hl.not_ge (Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr hd))

private lemma square_linear_zero {n X D L H δ : ℤ} (hδ : δ = 1 ∨ δ = 2) (hD : 1 ≤ D)
    (hX : 2 ^ 8 * D ^ 4 ≤ X) (hn : n = δ * X ^ 2)
    (hL : |L| ≤ 80 * δ * D ^ 4) (hH : |H| ≤ 80 * δ * D ^ 4)
    (hd : n - 1 ∣ 3 * (L * X + H)) : L = 0 ∧ H = 0 := by
  have hd4 : 1 ≤ D ^ 4 := one_le_pow₀ hD
  have hx : 16 ≤ X := by omega
  have hx0 : 0 < X := by omega
  have hu : |3 * (L * X + H)| < n - 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
    have hs := abs_add_le (L * X) H
    rw [abs_mul, abs_of_pos hx0] at hs
    rcases hδ with rfl | rfl <;> linarith only [hs, hn, hH, hd4, mul_le_mul_of_nonneg_right hL hx0.le,
      mul_le_mul_of_nonneg_right hX hx0.le, mul_le_mul_of_nonneg_left hx (show 0 ≤ D ^ 4 by positivity)]
  have hz := square_small_multiple hd hu
  have hzH : H = 0 := square_small_multiple (show X ∣ H from ⟨-L, by linarith⟩) (by
    rcases hδ with rfl | rfl <;> linarith only [hH, hX, hd4])
  rw [hzH, add_zero] at hz
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_right hx0.ne', hzH⟩

private lemma square_linear_dvd {n j δ X D a b C : ℤ}
    (hn : n = δ * X ^ 2)
    (he : δ * D ^ 2 * j = a * (n - 1) + δ * b * X + C)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) :
    n - 1 ∣ 3 * (δ * b * (C + (C - δ * D ^ 2)) * X +
      (δ * b ^ 2 + C * (C - δ * D ^ 2))) := by
  have ha : δ * b * X + C ≡ δ * D ^ 2 * j [ZMOD n - 1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨a, by rw [he]; ring⟩
  have hb := ha.mul (ha.sub_right (δ * D ^ 2))
  have hc : δ * b * (C + (C - δ * D ^ 2)) * X +
      (δ * b ^ 2 + C * (C - δ * D ^ 2)) ≡
      (δ * b * X + C) * (δ * b * X + C - δ * D ^ 2) [ZMOD n - 1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨δ * b ^ 2, by rw [hn]; ring⟩
  apply Int.modEq_zero_iff_dvd.mp
  apply ((hc.trans hb).mul_left 3).trans
  apply Int.modEq_zero_iff_dvd.mpr
  convert h1.mul_left ((δ * D ^ 2) ^ 2) using 1
  ring

private lemma square_height {δ b C D : ℤ} (hδ : δ = 1 ∨ δ = 2)
    (hb : |b| ≤ 4 * D ^ 2) (hc : |C| ≤ 5 * δ * D ^ 2)
    (hc' : |C - δ * D ^ 2| ≤ 5 * δ * D ^ 2) :
    |δ * b * (C + (C - δ * D ^ 2))| ≤ 80 * δ * D ^ 4 ∧
    |δ * b ^ 2 + C * (C - δ * D ^ 2)| ≤ 80 * δ * D ^ 4 := by
  have hδ0 : 0 < δ := by omega
  have hd : |δ| ≤ 2 := by rcases hδ with rfl | rfl <;> norm_num
  constructor
  · rw [abs_mul, abs_mul]
    have hs := (abs_add_le C (C - δ * D ^ 2)).trans (add_le_add hc hc')
    apply (mul_le_mul (mul_le_mul hd hb (by positivity) (by positivity)) hs
      (by positivity) (by positivity)).trans
    rcases hδ with rfl | rfl <;> linarith only [show 0 ≤ D ^ 4 by positivity]
  · apply (abs_add_le _ _).trans
    rw [abs_mul, abs_pow, abs_mul]
    apply (add_le_add (mul_le_mul hd (pow_le_pow_left₀ (by positivity) hb 2)
      (by positivity) (by positivity)) (mul_le_mul hc hc' (by positivity) (by positivity))).trans
    rcases hδ with rfl | rfl <;> linarith only [show 0 ≤ D ^ 4 by positivity]

private lemma square_slope_zero {n j X D δ a t r : ℤ} (hδ : δ = 1 ∨ δ = 2)
    (hD : 1 ≤ D) (ho : Odd D) (hX : 2 ^ 8 * D ^ 4 ≤ X)
    (hn : n = δ * X ^ 2) (ha : 0 ≤ a) (ha' : 2 * a ≤ δ * D ^ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 2 * δ * D) (hr : 0 ≤ r) (hr' : r ≤ δ)
    (he : D ^ 2 * j = a * X ^ 2 + (t * D - 2 * a) * X + (a - t * D + r * D ^ 2))
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) : t * D = 2 * a := by
  let b := t * D - 2 * a
  let C := a + δ * (a - t * D + r * D ^ 2)
  have hd : δ * D ^ 2 * j = a * (n - 1) + δ * b * X + C := by
    unfold b C
    rw [hn]
    linear_combination δ * he
  have htD := mul_le_mul_of_nonneg_right ht' (by omega : 0 ≤ D)
  have hrD := mul_le_mul_of_nonneg_right hr' (sq_nonneg D)
  have ht0 := mul_nonneg ht (show 0 ≤ D by omega)
  have hr0 := mul_nonneg hr (sq_nonneg D)
  have hh : |b| ≤ 4 * D ^ 2 ∧ |C| ≤ 5 * δ * D ^ 2 ∧ |C - δ * D ^ 2| ≤ 5 * δ * D ^ 2 := by
    unfold b C
    simp only [abs_le]
    rcases hδ with rfl | rfl <;> constructor <;> constructor <;>
      first | constructor <;> linarith only [htD, hrD, ht0, hr0, ha, ha', sq_nonneg D]
            | linarith only [htD, hrD, ht0, hr0, ha, ha', sq_nonneg D]
  obtain ⟨hl, hu⟩ := square_height hδ hh.1 hh.2.1 hh.2.2
  obtain ⟨hL, hH⟩ := square_linear_zero hδ hD hX hn hl hu (square_linear_dvd hn hd h1)
  have hδ0 : δ ≠ 0 := by omega
  rcases mul_eq_zero.mp hL with hb | hc
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hδ0)
  have hs : 4 * b ^ 2 = δ * D ^ 4 := by
    apply mul_left_cancel₀ hδ0
    linear_combination 4 * hH + (δ * D ^ 2 - 2 * C) * hc
  have ho' : Odd (D ^ 4) := ho.pow
  rw [Int.odd_iff] at ho'
  rcases hδ with rfl | rfl <;> omega

private lemma square_slope_contradiction {n j X D δ a t r : ℤ} (hδ : δ = 1 ∨ δ = 2)
    (hD : 1 ≤ D) (ho : Odd D) (hX : 2 ^ 8 * D ^ 4 ≤ X)
    (hn : n = δ * X ^ 2) (ha : 0 ≤ a) (ha' : 2 * a ≤ δ * D ^ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 2 * δ * D) (hr : 0 ≤ r) (hr' : r ≤ δ)
    (he : D ^ 2 * j = a * X ^ 2 + (t * D - 2 * a) * X + (a - t * D + r * D ^ 2))
    (hj : 3 < j)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) (h2 : n - 2 ∣ j * (j - 1) * (j - 2)) :
    False := by
  have hb := square_slope_zero hδ hD ho hX hn ha ha' ht ht' hr hr' he h1
  have ha0 : 0 < a := by
    by_contra! he0
    have hh : D ^ 2 * j = D ^ 2 * r := by
      rw [hb, show a = 0 by omega] at he
      linarith only [he]
    have hx := mul_left_cancel₀ (by positivity : D ^ 2 ≠ 0) hh
    omega
  let m := n + δ - 3
  let T := δ * D ^ 2
  let S := (3 - 2 * δ) * a + r * T
  have hm : m ∣ 3 * (j * (j - 1) * (j - 2)) := by
    unfold m
    rcases hδ with rfl | rfl
    · rw [show n + 1 - 3 = n - 2 by ring]
      exact h2.mul_left _
    · rw [show n + 2 - 3 = n - 1 by ring, ← mul_assoc]
      exact h1.mul_right _
  have hs : S ≡ T * j [ZMOD m] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨a, ?_⟩
    unfold S T m
    rw [hn]
    linear_combination δ * he + δ * (X - 1) * hb
  have hd : m ∣ 3 * (S * (S - T) * (S - 2 * T)) := by
    apply Int.modEq_zero_iff_dvd.mp
    apply (((hs.mul (hs.sub_right T)).mul (hs.sub_right (2 * T))).mul_left 3).trans
    apply Int.modEq_zero_iff_dvd.mpr
    convert hm.mul_left (T ^ 3) using 1
    ring
  have hbound : ∀ i : ℤ, 0 ≤ i → i ≤ 2 →
      S - i * T ≠ 0 ∧ |S - i * T| ≤ 5 * D ^ 2 := by
    intro i hi hi'
    have hd2 : 0 < D ^ 2 := by positivity
    have hr2 : r ≤ 2 := by omega
    unfold S T
    rw [abs_le]
    rcases hδ with rfl | rfl <;> interval_cases i <;> interval_cases r <;>
      norm_num <;> omega
  have h0 : S ≠ 0 ∧ |S| ≤ 5 * D ^ 2 := by simpa using hbound 0 (by decide) (by decide)
  have h1' : S - T ≠ 0 ∧ |S - T| ≤ 5 * D ^ 2 := by simpa using hbound 1 (by decide) (by decide)
  have h2' := hbound 2 (by decide) (by decide)
  have hu : |3 * (S * (S - T) * (S - 2 * T))| ≤ 375 * D ^ 6 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
    have hprod := mul_le_mul (mul_le_mul h0.2 h1'.2 (by positivity) (by positivity)) h2'.2
      (by positivity) (by positivity)
    linarith only [hprod]
  have hl : 375 * D ^ 6 < m := by
    have hx := pow_le_pow_left₀ (by positivity) hX 2
    have hnx : X ^ 2 ≤ n := by rw [hn]; rcases hδ with rfl | rfl <;> nlinarith
    unfold m
    linarith only [hx, hnx, (show 1 ≤ δ by omega), pow_le_pow_right₀ hD (by decide : 6 ≤ 8),
      one_le_pow₀ hD (n := 6)]
  exact (mul_ne_zero (by norm_num : (3 : ℤ) ≠ 0) (mul_ne_zero (mul_ne_zero h0.1 h1'.1) h2'.1))
    (square_small_multiple hd (hu.trans_lt hl))

private lemma square_digits {n j X D δ p k : ℕ}
    (hδ : δ = 1 ∨ δ = 2) (hD : 1 ≤ D) (hq : 8 * D < p ^ k)
    (hx : X = D * p ^ k + 1) (hn : n = δ * X ^ 2) (hjn : 2 * j ≤ n)
    (hp : p.Prime) (hnd : ¬p ∣ n.choose j) :
    ∃ a t r : ℕ, 2 * a ≤ δ * D ^ 2 ∧ t ≤ 2 * δ * D ∧ r ≤ δ ∧
      j = a * (p ^ k) ^ 2 + t * p ^ k + r := by
  let Q := p ^ k
  let a := j / Q ^ 2
  let s := j % Q ^ 2
  let t := s / Q
  let r := s % Q
  have hQ : 0 < Q := pow_pos hp.pos _
  have hQ' : 8 * D < Q := hq
  have hh : n = δ * D ^ 2 * Q ^ 2 + (2 * δ * D * Q + δ) := by
    rw [hn, hx]; unfold Q; ring
  have hR : 2 * δ * D * Q + δ < Q ^ 2 := by
    have hu := Nat.mul_le_mul_right Q (show 8 * D + 1 ≤ Q by omega)
    rcases hδ with rfl | rfl <;> nlinarith
  have hqj : j ≤ n := by omega
  have hnQ : n / Q ^ 2 = δ * D ^ 2 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [add_mul, one_mul]
      omega
  have ha : 2 * a ≤ δ * D ^ 2 := by
    rw [← hnQ]
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < Q ^ 2)).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self j (Q ^ 2))).trans hjn
  have hs : s ≤ 2 * δ * D * Q + δ := by
    have hm : p ^ (k * 2) = Q ^ 2 := pow_mul _ _ _
    have hd : p ^ (k * 2) ∣ n - (2 * δ * D * Q + δ) := by
      rw [hm, hh, Nat.add_sub_cancel]
      exact Nat.dvd_mul_left _ _
    have h := digit_lemma hp (by omega) (by rw [hm]; exact hR) hd hqj hnd
    rw [hm] at h
    exact h
  have ht : t ≤ 2 * δ * D := by
    apply (Nat.div_le_iff_le_mul hQ).mpr
    omega
  have hr : r ≤ δ := by
    have hd : p ^ k ∣ n - δ := by
      change Q ∣ n - δ
      rw [hh, ← add_assoc, Nat.add_sub_cancel, pow_two]
      exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _) (Nat.dvd_mul_left _ _)
    have h := digit_lemma hp (by omega) (by omega) hd hqj hnd
    unfold r s
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self Q (by decide : (2 : ℕ) ≠ 0))]
    exact h
  refine ⟨a, t, r, ha, ht, hr, ?_⟩
  have hj1 : a * Q ^ 2 + s = j := Nat.div_add_mod' j (Q ^ 2)
  have hj2 : t * Q + r = s := Nat.div_add_mod' s Q
  change j = a * Q ^ 2 + t * Q + r
  rw [add_assoc, hj2, hj1]

private lemma square_active {n j X D δ p k : ℕ} (hδ : δ = 1 ∨ δ = 2)
    (hD : 1 ≤ D) (hq : 8 * D < p ^ k) (hx : X = D * p ^ k + 1)
    (hn : n = δ * X ^ 2) (h4 : 4 ∣ n) (hp : p.Prime)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ¬ p ∣ n.choose j := by
  have hk : 0 < k := by by_contra! hk; rw [show k = 0 by omega, pow_zero] at hq; omega
  have hQ : p ^ k ∣ n - δ := by
    rw [hn, hx, show δ * (D * p ^ k + 1) ^ 2 =
      δ * (D * p ^ k + 2) * D * p ^ k + δ by ring, Nat.add_sub_cancel]
    exact Nat.dvd_mul_left _ _
  have hd := Nat.dvd_of_pow_dvd hk hQ
  have he : p ≠ 2 := by
    intro h
    subst p
    have hv : 2 ∣ X ^ 2 := by rw [hn] at h4; rcases hδ with rfl | rfl <;> omega
    have hv' := Nat.prime_two.dvd_of_dvd_pow hv
    have hw : 2 ∣ D * 2 ^ k := (dvd_pow_self 2 hk.ne').mul_left _
    omega
  have hdx : δ ≤ n := by
    have h : 1 ≤ X := by omega
    rw [hn]
    simpa using Nat.mul_le_mul_left δ (Nat.one_le_pow 2 X h)
  have hv : 5 ≤ p ∨ p = 3 ∧ 9 ∣ n - δ := by
    rcases hp.eq_two_or_odd with h | h
    · contradiction
    have := hp.two_le
    by_cases hc : p = 3
    · have hk2 : 2 ≤ k := by
        by_contra! hl
        rw [show k = 1 by omega, pow_one, hc] at hq
        omega
      refine Or.inr ⟨hc, ?_⟩
      rw [hc] at hQ
      exact (show 3 ^ 2 ∣ 3 ^ k from (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr hk2).trans hQ
    · omega
  have hact := prime_dvd_choose_three hp (by omega) hdx hd hv
  exact fun h => he (hg p hp (Nat.dvd_gcd hact h))

/-- If the row is a square or twice a square, the predecessor of its root has
no prime-power divisor with cofactor at most `(X / 2^8)^(1/4)`. -/
theorem i3_square_cofactor {n j X D δ p k : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hδ : δ = 1 ∨ δ = 2) (hn : n = δ * X ^ 2) (hp : p.Prime)
    (hx : X = D * p ^ k + 1) : X < 2 ^ 8 * D ^ 4 := by
  obtain ⟨h4, _, h1, h2⟩ := i3_constraints hj hjn hg
  have ht2 : n - 2 ∣ j * (j - 1) * (j - 2) := (Nat.dvd_mul_left _ (n - 1)).trans h2
  have hD : 1 ≤ D := by
    by_contra! h
    rw [show D = 0 by omega, zero_mul, zero_add] at hx
    rw [hx, one_pow, mul_one] at hn
    omega
  by_contra! hX
  have hq : 8 * D < p ^ k := by
    by_contra! hh
    have h := Nat.mul_le_mul_left D hh
    have h' := Nat.pow_le_pow_right hD (by decide : 2 ≤ 4)
    have h'' : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
    linarith only [hx, h, h', h'', hX]
  have hnd := square_active hδ hD hq hx hn h4 hp hg
  obtain ⟨a, t, r, ha, ht, hr, he⟩ := square_digits hδ hD hq hx hn hjn hp hnd
  have hp2 : 2 ∣ X ^ 2 := by rw [hn] at h4; rcases hδ with rfl | rfl <;> omega
  have hxe := Nat.prime_two.dvd_of_dvd_pow hp2
  have ho : Odd (D : ℤ) := by
    have h : ¬2 ∣ D := fun h => by have := h.mul_right (p ^ k); omega
    rw [Int.odd_iff]
    omega
  have he' : (D : ℤ) ^ 2 * j = (a : ℤ) * X ^ 2 + (t * (D : ℤ) - 2 * a) * X +
      (a - t * (D : ℤ) + r * (D : ℤ) ^ 2) := by
    rw [hx, he]
    push_cast
    ring
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega,
    show 1 ≤ j by omega] at hD hX hn ha ht hr hj h1 ht2
  exact square_slope_contradiction (by omega) hD ho hX hn (by positivity) ha
    (by positivity) ht (by positivity) hr he' hj h1 ht2

/-- For both square and twice-square rows, every prime power dividing `X - 1`
is strictly smaller than `4 * n^(3/8)`. -/
theorem i3_square_power {n j X δ p k : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hδ : δ = 1 ∨ δ = 2) (hn : n = δ * X ^ 2) (hp : p.Prime)
    (hQ : p ^ k ∣ X - 1) : (p ^ k) ^ 8 < 2 ^ 16 * n ^ 3 := by
  obtain ⟨D, hD⟩ := hQ
  have hX : 1 ≤ X := by
    by_contra! h
    rw [show X = 0 by omega, zero_pow (by decide), mul_zero] at hn
    omega
  have hx : X = D * p ^ k + 1 := by rw [mul_comm]; omega
  have hu := i3_square_cofactor hj hjn hg hδ hn hp hx
  have hm : (p ^ k) ^ 4 < 2 ^ 8 * X ^ 3 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ D ^ 4 by omega)
    calc
      _ = (D * p ^ k) ^ 4 := by ring
      _ ≤ X ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ < _ := by
        have ht := Nat.mul_lt_mul_of_pos_right hu (show 0 < X ^ 3 by positivity)
        linarith only [ht]
  have hn' : X ^ 2 ≤ n := by rw [hn]; rcases hδ with rfl | rfl <;> omega
  have hl := Nat.pow_lt_pow_left hm (by decide : (2 : ℕ) ≠ 0)
  linarith only [hl, Nat.pow_le_pow_left hn' 3]

/-- Both families of rows with prime-power predecessors satisfy the original
prime threshold at index three, with no upper bound on the prime or exponent. -/
theorem i3_square_predecessor {n j δ p k : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hδ : δ = 1 ∨ δ = 2) (hn : n = δ * (p ^ k + 1) ^ 2) (hp : p.Prime) :
    ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ r ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra h
  have hg : ∀ r : ℕ, r.Prime → r ∣ Nat.gcd (n.choose 3) (n.choose j) → r = 2 := by
    intro r hr hd
    have := hr.two_le
    by_contra hne
    exact h ⟨r, hr, by omega, hd⟩
  have hu : p ^ k + 1 < 2 ^ 8 := by
    simpa using i3_square_cofactor (D := 1) (k := k) hj hjn hg hδ hn hp (by simp)
  have hv := Nat.le_of_dvd (by omega : 0 < n) (i3_two_power hj hjn hg)
  have hw := Nat.pow_lt_pow_left hu (by decide : (2 : ℕ) ≠ 0)
  rcases hδ with rfl | rfl <;> omega

end Erdos699I3
