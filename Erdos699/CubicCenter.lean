module

public import Erdos699.CubicEdge

/-!
# A five-sixths lower bound on the distance from the middle column

Let `d = n - 2j`, `m = n - 1`, `c = n - 2` and `Y = d² - 3n + 2`. We first
show that `mc ∣ dY` and that `Y` is positive. The polynomial

`P = Y ((d² - n)² + 4m²(n - 3))`

satisfies `m³ c² ∣ 27P`. Estimating this nonzero multiple and using `mc < d³`
gives the claimed bound.
-/

@[expose] public section

namespace Erdos699I3

private lemma center_dvd {n j d m c : ℤ}
    (hd : d = n - 2 * j) (hm : m = n - 1) (hc : c = n - 2)
    (h1 : m ∣ 3 * (j * (j - 1))) (h2 : m * c ∣ j * (j - 1) * (j - 2)) :
    m * c ∣ d * (d ^ 2 - 3 * n + 2) := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨s, hs⟩ := h2
  refine ⟨n - 6 * j + 4 * r - 8 * s, ?_⟩
  calc
    _ = m * c * (n - 6 * j) + 4 * c * (3 * (j * (j - 1))) -
        8 * (j * (j - 1) * (j - 2)) := by rw [hd, hm, hc]; ring
    _ = _ := by rw [hr, hs]; ring

private def centerPoly (n d : ℤ) : ℤ :=
  (d ^ 2 - 3 * n + 2) * ((d ^ 2 - n) ^ 2 + 4 * (n - 1) ^ 2 * (n - 3))

private lemma centerPoly_dvd {n j d m c : ℤ}
    (hd : d = n - 2 * j) (hm : m = n - 1) (hc : c = n - 2)
    (h1 : m ∣ 3 * (j * (j - 1))) (hdy : m * c ∣ d * (d ^ 2 - 3 * n + 2)) :
    m ^ 3 * c ^ 2 ∣ 27 * centerPoly n d := by
  have hp : IsCoprime m c := ⟨1, -1, by linarith⟩
  apply hp.pow.mul_dvd
  · have ht : m ∣ 3 * (d ^ 2 - n) := by
      obtain ⟨r, hr⟩ := h1
      refine ⟨3 * (n - 4 * j) + 4 * r, ?_⟩
      calc
        _ = 3 * m * (n - 4 * j) + 4 * (3 * (j * (j - 1))) := by rw [hd, hm]; ring
        _ = _ := by rw [hr]; ring
    obtain ⟨r, hr⟩ := ht
    refine ⟨(r - 6) * (r ^ 2 + 36 * (n - 3)), ?_⟩
    calc
      _ = (3 * (d ^ 2 - n) - 6 * m) *
          ((3 * (d ^ 2 - n)) ^ 2 + 36 * m ^ 2 * (n - 3)) := by
            unfold centerPoly
            rw [hm]
            ring
      _ = _ := by rw [hr]; ring
  · have h : c ∣ d * (d ^ 2 - 3 * n + 2) := (dvd_mul_left c m).trans hdy
    obtain ⟨r, hr⟩ := h
    refine ⟨27 * (r ^ 2 + d * r + (4 * n - 3) * (d ^ 2 - 3 * n + 2)), ?_⟩
    calc
      _ = 27 * ((d * (d ^ 2 - 3 * n + 2)) ^ 2 +
          c * d * (d * (d ^ 2 - 3 * n + 2)) +
          c ^ 2 * (4 * n - 3) * (d ^ 2 - 3 * n + 2)) := by
            unfold centerPoly
            rw [hc]
            ring
      _ = _ := by rw [hr]; ring

/-- The cubic factor cannot be negative, since then its product with `d`
has absolute value at most `2n^(3/2)`, too small for a nonzero multiple of `mc`. -/
private lemma center_pos {n d m c : ℤ} (hn : 12 ≤ n) (h4 : 4 ∣ n)
    (hd : 0 < d) (h2 : 2 ∣ d) (hm : m = n - 1) (hc : c = n - 2)
    (hdy : m * c ∣ d * (d ^ 2 - 3 * n + 2)) :
    0 < d ^ 2 - 3 * n + 2 := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have hc0 : 0 < c := by omega
  have hd4 : 4 ∣ d ^ 2 := by
    obtain ⟨r, hr⟩ := h2
    exact ⟨r ^ 2, by rw [hr]; ring⟩
  by_contra! hy
  have hneg : d ^ 2 - 3 * n + 2 < 0 := by omega
  have hl : m * c ≤ -(d * (d ^ 2 - 3 * n + 2)) :=
    Int.le_of_dvd (neg_pos.mpr (mul_neg_of_pos_of_neg hd hneg)) (dvd_neg.mpr hdy)
  have hp : 2 * n ^ 2 < 3 * (m * c) := by
    rw [hm, hc]
    nlinarith only [mul_pos hn0 (show 0 < n - 9 by omega)]
  have hs : 4 * n ^ 3 < (m * c) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hp (by positivity) (show (2 : ℕ) ≠ 0 by decide)
    have ht := mul_lt_mul_of_pos_right (show 9 < n by omega) (show 0 < n ^ 3 by positivity)
    linarith only [hsq, ht]
  have hu : (-(d * (d ^ 2 - 3 * n + 2))) ^ 2 ≤ 4 * n ^ 3 := by
    have hA := mul_nonneg (show 0 ≤ 4 * n - d ^ 2 by omega) (sq_nonneg (n - d ^ 2))
    have hB := mul_nonneg (sq_nonneg d) (show 0 ≤ 3 * n - d ^ 2 - 1 by omega)
    linarith only [hA, hB]
  exact (not_le_of_gt hs) ((pow_le_pow_left₀ (by positivity) hl 2).trans hu)

private lemma centerPoly_estimate {n d m c : ℤ} (hn : 12 ≤ n) (hd : 0 < d)
    (hm : m = n - 1) (hc : c = n - 2) (hy : 0 < d ^ 2 - 3 * n + 2)
    (hp : m ^ 3 * c ^ 2 ∣ 27 * centerPoly n d) :
    m ^ 3 * c ^ 2 < 27 * d ^ 6 + 108 * m ^ 3 * d ^ 2 := by
  have hm0 : 0 < m := by omega
  have ht : 0 < d ^ 2 - n := by omega
  have hp0 : 0 < centerPoly n d := by
    unfold centerPoly
    have hmn : 0 < n - 1 := by omega
    have hnn : 0 < n - 3 := by omega
    positivity
  have hl := Int.le_of_dvd (mul_pos (show (0 : ℤ) < 27 by decide) hp0) hp
  have hbase : (d ^ 2 - n) ^ 2 + 4 * (n - 1) ^ 2 * (n - 3) < d ^ 4 + 4 * m ^ 3 := by
    have hw := pow_lt_pow_left₀ (show d ^ 2 - n < d ^ 2 by omega) ht.le
      (show (2 : ℕ) ≠ 0 by decide)
    rw [← hm]
    rw [show n - 3 = m - 2 by omega]
    linarith only [hw, sq_nonneg m]
  have hu : centerPoly n d < d ^ 2 * (d ^ 4 + 4 * m ^ 3) := by
    unfold centerPoly
    exact (mul_lt_mul_of_pos_left hbase hy).trans
      (mul_lt_mul_of_pos_right (by omega) (by positivity))
  linarith only [hl, hu]

private lemma center_bound {n d m c : ℤ} (hd : 0 < d) (hm : m = n - 1)
    (hc : c = n - 2) (hn : 12 ≤ n) (hy : 0 < d ^ 2 - 3 * n + 2)
    (hdy : m * c ∣ d * (d ^ 2 - 3 * n + 2))
    (hp : m ^ 3 * c ^ 2 ∣ 27 * centerPoly n d) :
    m ^ 3 * c ^ 2 < 1331 * d ^ 6 := by
  have hm0 : 0 < m := by omega
  have hc0 : 0 < c := by omega
  have hsmall : m * c < d ^ 3 := by
    have hw := Int.le_of_dvd (mul_pos hd hy) hdy
    linarith only [hw, mul_pos hd (show 0 < 3 * n - 2 by omega)]
  rcases lt_or_ge c (11 * d) with h | h
  · have hl : m ^ 2 * c ≤ 1331 * d ^ 3 := by
      calc
        _ ≤ (11 * d) ^ 2 * (11 * d) :=
          mul_le_mul (pow_le_pow_left₀ hm0.le (by omega) 2) h.le hc0.le (sq_nonneg _)
        _ = _ := by ring
    calc
      _ = (m * c) * (m ^ 2 * c) := by ring
      _ < d ^ 3 * (m ^ 2 * c) := mul_lt_mul_of_pos_right hsmall (by positivity)
      _ ≤ d ^ 3 * (1331 * d ^ 3) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  · have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
      (show 0 ≤ m ^ 3 by positivity)
    have hu := centerPoly_estimate hn hd hm hc hy hp
    linarith only [hl, hu, show 0 < d ^ 6 by positivity]

/-- The distance from the midpoint in a hypothetical cubic counterexample is
bounded below by a constant times `n^(5/6)`. -/
theorem i3_bound_five_sixths {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    (n - 1) ^ 3 * (n - 2) ^ 2 < 1331 * (n - 2 * j) ^ 6 := by
  obtain ⟨h4, hjn', h1, h2⟩ := i3_constraints hj hjn hg
  have hn : 12 ≤ n := by omega
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ j by omega,
    show 2 ≤ j by omega, hjn] at h1 h2 h4 hn ⊢
  have hdy := center_dvd (d := (n : ℤ) - 2 * j) rfl rfl rfl h1 h2
  have hp := centerPoly_dvd rfl rfl rfl h1 hdy
  have hy := center_pos hn h4 (by omega) (by omega) rfl rfl hdy
  exact center_bound (by omega) rfl rfl hn hy hdy hp

/-- A version with only the distance from the middle on the right-hand side. -/
theorem i3_center {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    n ^ 5 < 2500 * (n - 2 * j) ^ 6 := by
  have hb := i3_bound_five_sixths hj hjn hg
  obtain ⟨h4, hjn', _⟩ := i3_constraints hj hjn hg
  have hn : 12 ≤ n := by omega
  have h1 := Nat.pow_le_pow_left (show 11 * n ≤ 12 * (n - 1) by omega) 3
  have h2 := Nat.pow_le_pow_left (show 5 * n ≤ 6 * (n - 2) by omega) 2
  have h := Nat.mul_le_mul h1 h2
  linarith only [h, hb, show 0 ≤ (n - 2 * j) ^ 6 by omega]

end Erdos699I3
