module

public import Erdos699.Triangle

/-!
# The degree-17 polynomial at i = 4

We use the lines and conic of van Doorn and Rocca, Proposition 4.3 of
"Partial Progress on Erdős Problem #699". The separated-digit lemma lets us
apply this polynomial to the full quotient C(n,4)/gcd(C(n,4), C(n,j)).
-/

@[expose] public section
namespace Erdos699

private def quartic (n x y : ℕ) : ℕ :=
  (x * y * (n - 3)) ^ 3 * ((x - 1) * (y - 1) * (n - 2)) ^ 2 *
    ((n - 1) * (n - 2) - x * y)

private lemma quartic_pos {n x y : ℕ} (hx : 4 < x) (hy : 4 < y) (hn : n = x + y) :
    0 < quartic n x y := by
  have hg : x * y < (n - 1) * (n - 2) :=
    Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  unfold quartic
  have h1 : 0 < n - 3 := by omega
  have h2 : 0 < n - 2 := by omega
  have h3 : 0 < x - 1 := by omega
  have h4 : 0 < y - 1 := by omega
  have h5 := Nat.sub_pos_of_lt hg
  positivity

private lemma quartic_le {n x y : ℕ} (hn : n = x + y) :
    quartic n x y ≤ n ^ 17 := by
  have ha : x * y * (n - 3) ≤ n ^ 3 := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hb : (x - 1) * (y - 1) * (n - 2) ≤ n ^ 3 := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hc : (n - 1) * (n - 2) - x * y ≤ n ^ 2 := by
    rw [pow_two]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha 3)
    (Nat.pow_le_pow_left hb 2)) hc).trans_eq (by ring)

/-- The labels are permutations of (0,0,3), (1,1,1), or (0,1,2)
in the three barycentric coordinates. -/
private lemma quartic_labels {n x y s t q : ℕ} (hx : 4 < x) (hy : 4 < y)
    (hn : n = x + y) (hst : s + t < 4) (hs : q ∣ x - s) (ht : q ∣ y - t)
    (hu : q ∣ n - (s + t)) : q ^ 6 ∣ quartic n x y := by
  let A := x * y * (n - 3)
  let B := (x - 1) * (y - 1) * (n - 2)
  let C := (n - 1) * (n - 2) - x * y
  change q ^ 6 ∣ A ^ 3 * B ^ 2 * C
  have hA : q ^ 2 ∣ A → q ^ 6 ∣ A ^ 3 * B ^ 2 * C := by
    intro h
    rw [show q ^ 6 = (q ^ 2) ^ 3 by ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h _) _) _
  have hB : q ^ 3 ∣ B → q ^ 6 ∣ A ^ 3 * B ^ 2 * C := by
    intro h
    rw [show q ^ 6 = (q ^ 3) ^ 2 by ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _) _
  have hABC : q ∣ A → q ∣ B → q ∣ C → q ^ 6 ∣ A ^ 3 * B ^ 2 * C := by
    intro a b c
    rw [show q ^ 6 = q ^ 3 * q ^ 2 * q by ring]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd a _) (pow_dvd_pow_of_dvd b _)) c
  have hab : s = 0 ∨ t = 0 ∨ s + t = 3 → q ∣ A := by
    rintro (h | h | h)
    · rw [h, Nat.sub_zero] at hs
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs _) _
    · rw [h, Nat.sub_zero] at ht
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _
    · rw [h] at hu
      exact dvd_mul_of_dvd_right hu _
  have hbb : s = 1 ∨ t = 1 ∨ s + t = 2 → q ∣ B := by
    rintro (h | h | h)
    · rw [h] at hs
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs _) _
    · rw [h] at ht
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _
    · rw [h] at hu
      exact dvd_mul_of_dvd_right hu _
  by_cases hzero : s + t = 0
  · rw [show s = 0 by omega, Nat.sub_zero] at hs
    rw [show t = 0 by omega, Nat.sub_zero] at ht
    exact hA (by rw [pow_two]; exact dvd_mul_of_dvd_left (mul_dvd_mul hs ht) _)
  by_cases hv : s = 3 ∨ t = 3
  · rw [show s + t = 3 by omega] at hu
    have hxy : q ∣ x * y := by
      rcases hv with h | h
      · rw [show t = 0 by omega, Nat.sub_zero] at ht
        exact dvd_mul_of_dvd_right ht _
      · rw [show s = 0 by omega, Nat.sub_zero] at hs
        exact dvd_mul_of_dvd_left hs _
    exact hA (by rw [pow_two]; exact mul_dvd_mul hxy hu)
  by_cases hm : s = 1 ∧ t = 1
  · rw [hm.1] at hs
    rw [hm.2] at ht
    rw [show s + t = 2 by omega] at hu
    exact hB (by rw [pow_succ, pow_two]; exact mul_dvd_mul (mul_dvd_mul hs ht) hu)
  refine hABC (hab (by omega)) (hbb (by omega)) ?_
  by_cases hz : s = 0 ∨ t = 0
  · have hxy : q ∣ x * y := by
      rcases hz with h | h
      · rw [h, Nat.sub_zero] at hs
        exact dvd_mul_of_dvd_left hs _
      · rw [h, Nat.sub_zero] at ht
        exact dvd_mul_of_dvd_right ht _
    apply Nat.dvd_sub _ hxy
    rcases (show s + t = 1 ∨ s + t = 2 by omega) with h | h
    · rw [h] at hu
      exact dvd_mul_of_dvd_left hu _
    · rw [h] at hu
      exact dvd_mul_of_dvd_right hu _
  · rw [show s + t = 3 by omega] at hu
    have h₁ : 2 ≡ (n - 1) [MOD q] := by
      rw [Nat.modEq_iff_dvd' (by omega), Nat.sub_sub]
      exact hu
    have h₂ : 1 ≡ (n - 2) [MOD q] := by
      rw [Nat.modEq_iff_dvd' (by omega), Nat.sub_sub]
      exact hu
    have hs' := (Nat.modEq_iff_dvd' (show s ≤ x by omega)).mpr hs
    have ht' := (Nat.modEq_iff_dvd' (show t ≤ y by omega)).mpr ht
    have he : s * t = 2 * 1 := by
      rcases (show (s = 1 ∧ t = 2) ∨ (s = 2 ∧ t = 1) by omega) with h | h <;>
        rw [h.1, h.2]
    have hxym := hs'.mul ht'
    rw [he] at hxym
    exact (hxym.symm.trans (h₁.mul h₂)).dvd'

theorem quartic_gcd {n j : ℕ} (hj : 4 < j) (hn : j ≤ n / 2) :
    (n.choose 4) ^ 6 ≤ n ^ 17 * Nat.gcd (n.choose 4) (n.choose j) ^ 6 := by
  let g := Nat.gcd (n.choose 4) (n.choose j)
  let F := quartic n j (n - j)
  have heq : n = j + (n - j) := by omega
  have hi0 := Nat.choose_ne_zero (show 4 ≤ n by omega)
  have hj0 := Nat.choose_ne_zero (show j ≤ n by omega)
  have ht : 0 < F := quartic_pos hj (by omega) heq
  have hg : g ∣ n.choose 4 := Nat.gcd_dvd_left _ _
  have hd := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hg)
    (Nat.gcd_pos_of_pos_left (n.choose j) (Nat.pos_of_ne_zero hi0))
  have hf : (n.choose 4 / g) ^ 6 ∣ F := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hd.ne') ht.ne').mp
    intro p hp
    apply (hp.pow_dvd_iff_le_factorization ht.ne').mp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm, pow_mul,
      Nat.factorization_div hg]
    unfold g
    rw [Nat.factorization_gcd hi0 hj0, Finsupp.tsub_apply, Finsupp.inf_apply]
    let e := (n.choose 4).factorization p - (n.choose j).factorization p
    rw [show (n.choose 4).factorization p - min ((n.choose 4).factorization p)
      ((n.choose j).factorization p) = e by dsimp [e]; omega]
    by_cases hz : e = 0
    · simp [hz]
    obtain ⟨s, t, hs, hu, hv, hw⟩ := separated_digits hp (by omega : 4 ≤ n)
      (by omega : j ≤ n) (show e = _ from rfl) (by omega)
    exact quartic_labels hj (by omega) heq hs hu hv hw
  have h := (Nat.le_of_dvd ht hf).trans (quartic_le heq)
  have hv := Nat.mul_le_mul_right (g ^ 6) h
  rwa [← mul_pow, Nat.div_mul_cancel hg] at hv

end Erdos699
