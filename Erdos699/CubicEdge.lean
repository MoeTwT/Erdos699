module

public import Erdos699.LeeI3

/-!
# A four-fifths lower bound on the column in the cubic case

Write `m = n - 1`, `c = n - 2`, and `a = j (j - 1)`. The initial base-prime
digits force `m ∣ 3a` and `mc ∣ a(j - 2)`. The two expansions of the polynomial

`F = a (a² - (3j - 4)ma + 4m²c)`

give `m³c² ∣ 27F`. Its sign is determined by whether `a(j - 2) / (mc)` is
one or at least two. This also gives a strict upper bound on its absolute value.
-/

@[expose] public section

namespace Erdos699I3

/-- Restore a possible single factor of two and a possible single factor of
three when the target is a product of three consecutive integers. -/
private lemma restore_six {x y : ℕ} (h4 : ¬ 4 ∣ x) (hc : cpart x ∣ y) (hy : 6 ∣ y) :
    x ∣ y := by
  have hx : x ≠ 0 := by omega
  have h3 : 3 ^ e3 x * cpart x ∣ y := by
    rcases e3_cases x with he | he
    · simpa [he] using hc
    · have hn : ¬ 3 ∣ cpart x :=
        fun h => not_nine_dvd_of_e3 hx he (nine_dvd_of_three_dvd_cpart hx h)
      rw [he, pow_one]
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr hn).mul_dvd_of_dvd_of_dvd
        (by omega) hc
  by_cases ht : 2 ∣ x
  · have hn : ¬ 2 ∣ 3 ^ e3 x * cpart x := by
      have hodd := cpart_odd hx
      rcases e3_cases x with he | he <;> rw [he] <;> norm_num <;> omega
    have hd := (Nat.prime_two.coprime_iff_not_dvd.mpr hn).mul_dvd_of_dvd_of_dvd
      (show 2 ∣ y by omega) h3
    rwa [← mul_assoc, decomp_two hx ht h4] at hd
  · rwa [decomp_odd ht] at h3

/-- Two divisibilities valid for every hypothetical cubic counterexample. -/
theorem i3_constraints {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    4 ∣ n ∧ 2 * j < n ∧
      n - 1 ∣ 3 * (j * (j - 1)) ∧
      (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2) := by
  have hjn' : j ≤ n := by omega
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) hjn' hg
  have h1 : cpart (n - 1) ∣ j * (j - 1) := by
    simpa [Finset.prod_range_succ] using
      cpart_dvd_prod (k := 1) (by norm_num) (by omega) hjn' hg
  have h2 : cpart (n - 2) ∣ j * (j - 1) * (j - 2) := by
    simpa [Finset.prod_range_succ, mul_assoc] using
      cpart_dvd_prod (k := 2) (by norm_num) (by omega) hjn' hg
  have hn := lemma1 hj hjn h0 h1 h2
  refine ⟨hn, lt_of_le_of_ne hjn (fun he => not_half hj he.symm h1), ?_, ?_⟩
  · have hd := decomp_odd (x := n - 1) (by omega)
    have ht : 3 ^ e3 (n - 1) ∣ 3 := by
      rcases e3_cases (n - 1) with he | he <;> simp [he]
    have hw := Nat.mul_dvd_mul ht h1
    rwa [hd] at hw
  · have hy : 6 ∣ j * (j - 1) * (j - 2) := ⟨j.choose 3, by
      rw [← choose_three_mul, mul_comm]⟩
    have hp : Nat.Coprime (n - 1) (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
    exact hp.mul_dvd_of_dvd_of_dvd
      (restore_six (by omega) (h1.mul_right _) hy) (restore_six (by omega) h2 hy)

private def edgePoly (m c a j : ℤ) : ℤ :=
  a * (a ^ 2 - (3 * j - 4) * m * a + 4 * m ^ 2 * c)

private lemma edge_dvd {m c a j : ℤ} (hm : m = c + 1) (ha : a = j * (j - 1))
    (h1 : m ∣ 3 * a) (h2 : m * c ∣ a * (j - 2)) :
    m ^ 3 * c ^ 2 ∣ 27 * edgePoly m c a j := by
  have hp : IsCoprime m c := ⟨1, -1, by linarith⟩
  apply hp.pow.mul_dvd
  · obtain ⟨r, hr⟩ := h1
    refine ⟨r * (r ^ 2 - 3 * (3 * j - 4) * r + 36 * c), ?_⟩
    calc
      _ = (3 * a) * ((3 * a) ^ 2 - 3 * (3 * j - 4) * m * (3 * a) +
          36 * m ^ 2 * c) := by unfold edgePoly; ring
      _ = _ := by rw [hr]; ring
  · obtain ⟨r, hr⟩ := (show c ∣ a * (j - 2) from (dvd_mul_left c m).trans h2)
    refine ⟨27 * (r ^ 2 - r * (3 * j ^ 2 - j + 2) + 4 * a * (c + 2)), ?_⟩
    calc
      _ = 27 * ((a * (j - 2)) ^ 2 - a * (j - 2) * c * (3 * j ^ 2 - j + 2) +
          4 * a * c ^ 2 * (c + 2)) := by unfold edgePoly; rw [hm, ha]; ring
      _ = _ := by rw [hr]; ring

private lemma edge_bound {m c a j : ℤ} (hm : m = c + 1) (ha : a = j * (j - 1))
    (hj : 4 ≤ j) (hjm : j ≤ m)
    (h1 : m ∣ 3 * a) (h2 : m * c ∣ a * (j - 2)) :
    m ^ 2 * c ^ 2 < 81 * j ^ 5 := by
  have hm0 : 0 < m := by omega
  have hc0 : 0 < c := by omega
  have hj0 : 0 < j := by omega
  have ha0 : 0 < a := by rw [ha]; exact mul_pos hj0 (by omega)
  have haj : a < j ^ 2 := by nlinarith only [ha, hj0]
  have ham : a < m * j := by nlinarith only [haj, mul_le_mul_of_nonneg_right hjm hj0.le]
  have hb : a ^ 2 * (3 * m * j) < 3 * m * j ^ 5 := by
    calc
      _ < (j ^ 2) ^ 2 * (3 * m * j) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ haj ha0.le (by decide)) (by positivity)
      _ = _ := by ring
  have hd := edge_dvd hm ha h1 h2
  have hsize : m ^ 3 * c ^ 2 < 81 * m * j ^ 5 := by
    rcases (Int.le_of_dvd (mul_pos ha0 (show 0 < j - 2 by omega)) h2).eq_or_lt with he | he
    · have hf : edgePoly m c a j = a ^ 2 * (a + m * (j - 4)) := by
        unfold edgePoly
        linear_combination 4 * a * m * he
      have hp : 0 < edgePoly m c a j := by
        rw [hf]
        exact mul_pos (by positivity)
          (add_pos_of_pos_of_nonneg ha0 (mul_nonneg hm0.le (by omega)))
      have hu : edgePoly m c a j < a ^ 2 * (3 * m * j) := by
        rw [hf]
        exact mul_lt_mul_of_pos_left (by nlinarith only [ham, hm0, mul_pos hm0 hj0])
          (by positivity)
      have hl := Int.le_of_dvd (mul_pos (show (0 : ℤ) < 27 by decide) hp) hd
      linarith only [hl, hu, hb]
    · have hmc := mul_pos hm0 hc0
      obtain ⟨r, hr⟩ := h2
      have hr2 : 2 ≤ r := by
        by_contra! h
        have hw := mul_le_mul_of_nonneg_left (show r ≤ 1 by omega) hmc.le
        linarith only [hw, he, hr]
      have hw : 2 * (m * c) ≤ a * (j - 2) := by
        rw [hr, mul_comm 2]
        exact mul_le_mul_of_nonneg_left hr2 hmc.le
      have hf : edgePoly m c a j ≤ a ^ 2 * (a - m * j) := by
        unfold edgePoly
        linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * a * m by positivity)]
      have hn : edgePoly m c a j < 0 :=
        lt_of_le_of_lt hf (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ham))
      have hu : -edgePoly m c a j < a ^ 2 * (3 * m * j) := by
        unfold edgePoly
        linarith only [show 0 < a ^ 3 + 4 * m * a ^ 2 + 4 * a * m ^ 2 * c by positivity]
      have hl := Int.le_of_dvd (show 0 < -(27 * edgePoly m c a j) by linarith only [hn])
        (dvd_neg.mpr hd)
      linarith only [hl, hu, hb]
  apply lt_of_mul_lt_mul_left _ hm0.le
  linarith only [hsize]

/-- A hypothetical cubic counterexample lies beyond a constant times `n^(4/5)`. -/
theorem i3_bound_four_fifths {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    (n - 1) ^ 2 * (n - 2) ^ 2 < 81 * j ^ 5 := by
  obtain ⟨_, _, h1, h2⟩ := i3_constraints hj hjn hg
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ j by omega,
    show 2 ≤ j by omega] at h1 h2 ⊢
  exact edge_bound (by omega) rfl (by omega) (by omega) h1 h2

/-- A convenient version without truncated subtraction. -/
theorem i3_edge {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    n ^ 4 < 192 * j ^ 5 := by
  have hb := i3_bound_four_fifths hj hjn hg
  have hn : 8 ≤ n := by omega
  have h : 21 * n ^ 2 ≤ 32 * ((n - 1) * (n - 2)) := by
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ n - 8 by omega) (show (0 : ℤ) ≤ 11 * n - 8 by omega)]
  linarith only [Nat.pow_le_pow_left h 2, hb, show 0 ≤ j ^ 5 by omega]

end Erdos699I3
