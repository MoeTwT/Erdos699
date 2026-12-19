module

public import Erdos699.Triangle

/-!
# Arithmetic constraints for the eighth column

These are the elementary bounds used in the eighth-column research note.
There is no spectral-height input and no row enumeration in this file.
-/

@[expose] public section
namespace Erdos699

/-- The extra factor i is available because a level dividing i cannot carry.
Every prime-power part of i*g thus divides a single term in the top interval. -/
theorem multiplied_position {g n i p : ℕ} (hi : 0 < i) (hin : i ≤ n)
    (hp : p.Prime) (hg : g ≠ 0) (hd : g ∣ n.choose i) :
    n % p ^ (i * g).factorization p < i ∧ p ^ (i * g).factorization p ≤ n := by
  have hr : p ^ i.factorization p ∣ i :=
    (hp.pow_dvd_iff_le_factorization hi.ne').mpr le_rfl
  rw [Nat.factorization_mul hi.ne' hg, Finsupp.add_apply]
  have ht := (Nat.factorization_le_iff_dvd hg (Nat.choose_ne_zero hin)).mpr hd p
  by_cases hz : (n.choose i).factorization p = 0
  · rw [show g.factorization p = 0 by omega, add_zero]
    have hl := Nat.le_of_dvd hi hr
    exact ⟨(Nat.mod_lt _ (pow_pos hp.pos _)).trans_le hl, hl.trans hin⟩
  obtain ⟨s, t, hs, -, -, hw⟩ := separated_digits_shift hr hp hin (Nat.zero_le n)
    (show (n.choose i).factorization p = _ by simp) (Nat.pos_of_ne_zero hz)
  have hv := (pow_dvd_pow p (Nat.add_le_add_left ht (i.factorization p))).trans hw
  have he := (Nat.modEq_iff_dvd' (show s + t ≤ n by omega)).mpr hv
  have hr' : n % p ^ (i.factorization p + g.factorization p) =
      (s + t) % p ^ (i.factorization p + g.factorization p) := he.symm
  have hl := Nat.le_of_dvd (show 0 < n - (s + t) by omega) hv
  exact ⟨hr'.trans_lt ((Nat.mod_le _ _).trans_lt hs), by omega⟩

/-- A reduced denominator satisfies both the polynomial estimate and the
transfer to the row j. These estimates do not assume a counterexample. -/
theorem eighth_transfer {n j : ℕ} (hij : 8 < j) (hj : j ≤ n / 2) :
    let v := n.choose 8 / Nat.gcd (n.choose 8) (n.choose j)
    2 ^ 30 * v ^ 8 ≤ n ^ 45 ∧ v ∣ j.choose 8 := by
  have hg := Nat.gcd_pos_of_pos_left (n.choose j) (Nat.choose_pos (by omega : 8 ≤ n))
  refine ⟨scaled_denominator hij hj (by decide : 5 ≤ 8), ?_⟩
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact choose_dvd_gcd_mul hij.le

/-- Uniform eighth-column growth. At a counterexample, 8*g is supported on
2, 3, 5 and 7, and every one of its prime-power parts has a position above. -/
theorem eighth_growth {n j : ℕ} (hn : 256 ≤ n) (hij : 8 < j) (hj : j ≤ n / 2) :
    n ^ 19 < 2 ^ 72 * (8 * Nat.gcd (n.choose 8) (n.choose j)) ^ 8 := by
  let g := Nat.gcd (n.choose 8) (n.choose j)
  have h0 : 0 < n := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega : 8 ≤ n))
  have hc : n ^ 8 ≤ 51000 * n.choose 8 := by
    have hd := Nat.pow_sub_le_descFactorial n 8
    rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 8 = 40320 by decide] at hd
    have hf := Nat.pow_le_pow_left (show 249 * n ≤ 256 * (n + 1 - 8) by omega) 8
    linarith only [hf, hd, Nat.zero_le (n.choose 8)]
  have ha := Nat.mul_le_mul_right (g ^ 8) (eighth_transfer hij hj).1
  rw [mul_assoc, ← mul_pow, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at ha
  have hb := Nat.pow_le_pow_left hc 8
  rw [← pow_mul, mul_pow] at hb
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ 30 * n ^ 45)
  calc
    _ = 2 ^ 30 * n ^ (8 * 8) := by ring
    _ ≤ 2 ^ 30 * (51000 ^ 8 * n.choose 8 ^ 8) := Nat.mul_le_mul_left _ hb
    _ = 51000 ^ 8 * (2 ^ 30 * n.choose 8 ^ 8) := by ring
    _ ≤ 51000 ^ 8 * (n ^ 45 * g ^ 8) := Nat.mul_le_mul_left _ ha
    _ < (2 ^ 30 * 2 ^ 72 * 8 ^ 8) * (n ^ 45 * g ^ 8) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2 ^ 30 * n ^ 45 * (2 ^ 72 * (8 * g) ^ 8) := by ring

theorem eighth_small_support {n j p : ℕ} (hp : p.Prime)
    (hbad : ¬ ∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hd : p ∣ 8 * Nat.gcd (n.choose 8) (n.choose j)) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have hl : p < 8 := by
    rcases hp.dvd_mul.mp hd with h | h
    · have hv := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h)
      have := Nat.le_of_dvd (by decide : 0 < 2) hv
      omega
    · exact lt_of_not_ge (fun hge => hbad ⟨p, hp, hge, h⟩)
  have := hp.two_le
  have := hp.eq_two_or_odd
  omega

end Erdos699
