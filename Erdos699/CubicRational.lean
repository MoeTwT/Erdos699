module

public import Erdos699.CubicOdd

/-!
# Rational slopes in the cubic case

For a hypothetical bad pair take an integer slope numerator `a` and denominator
`q`, and write `w = qj - a(n-1)`. At the three residues `r = 0, 1, 2`, consider
`Pᵣ = w(w-q) - (n-1)(qr-a)(qr-a-q)`. Each `3Pᵣ` is divisible by `n-1`, while
the product of the three `Pᵣ` is divisible by `n-2`. The key point is to exclude
zero factors before bounding that product.

This gives the first inequality of (1) in `research/CubicFarey.md` and its
higher-digit consequence. All estimates here are integer inequalities.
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

end Erdos699I3
