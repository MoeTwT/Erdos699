module

public import Erdos699.CubicOdd

/-!
# Bounded 2-adic valuation with no row cutoff

For a prospective counterexample write n = 2^h u, u odd. We first bound u
in terms of h. To check a remaining row, (n-1) divides 3j(j-1), so one
of gcd(n-1,3j) and gcd(n-1,j-1) has square at least n-1. Its cofactor d
is at most sqrt(n-1). In one of the two orientations J = j, n-j we then
have 3J = k (n-1)/d with k ≤ 3d. This is a complete enumeration; the
kernel only needs small integer products, divisions and remainders.
-/

@[expose] public section
namespace Erdos699I3

private def excluded (n j : ℕ) : Bool :=
  j ≤ 3 || (3 * (j * (j - 1))) % (n - 1) != 0 ||
    (j * (j - 1) * (j - 2)) % ((n - 1) * (n - 2)) != 0

private def rowCheck (n : ℕ) : Bool :=
  let a := n - 1
  (List.range (a.sqrt + 1)).all fun d =>
    if d = 0 ∨ a % d ≠ 0 then true else
    (List.range (3 * d + 1)).all fun k =>
      let J := (a / d) * k / 3
      excluded n (min J (n - J))

private lemma orient {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) :
    ∃ x J : ℕ, x ∣ n - 1 ∧ n - 1 ≤ x * x ∧ x ∣ 3 * J ∧ J < n ∧ min J (n - J) = j := by
  let a := n - 1
  let b := a.gcd (3 * j)
  let c := a.gcd (j - 1)
  have hbc : a ∣ b * c := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (by rwa [mul_assoc])
  have hb : 0 < b := Nat.gcd_pos_of_pos_left _ (by dsimp [a]; omega)
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ (by dsimp [a]; omega)
  have he := Nat.le_of_dvd (Nat.mul_pos hb hc) hbc
  rcases le_total c b with h | h
  · exact ⟨b, j, Nat.gcd_dvd_left _ _, he.trans (Nat.mul_le_mul_left _ h),
      Nat.gcd_dvd_right _ _, by omega, min_eq_left (by omega)⟩
  have hd : c ∣ n - j := by
    have hv := Nat.dvd_sub (Nat.gcd_dvd_left a (j - 1)) (Nat.gcd_dvd_right a (j - 1))
    rwa [show a - (j - 1) = n - j by dsimp [a]; omega] at hv
  exact ⟨c, n - j, Nat.gcd_dvd_left _ _, he.trans (Nat.mul_le_mul_right _ h), hd.mul_left 3,
    by omega, by omega⟩

private lemma rowCheck_sound {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) (h2 : (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2))
    (hc : rowCheck n = true) : False := by
  obtain ⟨x, J, hx, hs, hJ, hl, hm⟩ := orient hj hjn h1
  let d := (n - 1) / x
  have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx (by omega)
  have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hx) hx0
  have hd : d * x = n - 1 := Nat.div_mul_cancel hx
  have hdx : d ≤ x := Nat.le_of_mul_le_mul_right (hd.le.trans hs) hx0
  have hd' : d ≤ (n - 1).sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hdx).trans hd.le)
  have hdm : (n - 1) % d = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨x, hd.symm⟩
  obtain ⟨k, hk⟩ := hJ
  have hkl : k ≤ 3 * d := by
    apply Nat.le_of_mul_le_mul_left _ hx0
    rw [← hk, mul_left_comm, mul_comm x, hd]
    omega
  have ha := List.all_eq_true.mp hc d (List.mem_range.mpr (Nat.lt_succ_of_le hd'))
  rw [ite_eq_right (by omega : ¬ (d = 0 ∨ (n - 1) % d ≠ 0))] at ha
  have hb := List.all_eq_true.mp ha k (List.mem_range.mpr (Nat.lt_succ_of_le hkl))
  have he : (n - 1) / d * k / 3 = J := by
    rw [Nat.div_eq_of_eq_mul_right hd0 hd.symm, ← hk, Nat.mul_div_cancel_left _ (by decide)]
  simp only [he, hm, excluded, decide_eq_false (by omega : ¬ j ≤ 3),
    Nat.dvd_iff_mod_eq_zero.mp h1, Nat.dvd_iff_mod_eq_zero.mp h2] at hb
  contradiction

private def levelCheck (h : ℕ) : Bool :=
  (List.range 64).all fun u =>
    if u % 2 = 1 ∧ 127 * u ^ 3 < 27 * 2 ^ h then rowCheck (2 ^ h * u) else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 18).all levelCheck = true := by decide +kernel

/-- The cubic case cannot fail if the row is not divisible by 2^18,
with no upper bound on the row or the larger column. -/
theorem i3_two_power {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    2 ^ 18 ∣ n := by
  obtain ⟨h, u, ho, hn⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  by_cases hh : 18 ≤ h
  · rw [hn]
    exact (Nat.pow_dvd_pow 2 hh).mul_right u
  have hu : u ∣ n := ⟨2 ^ h, by rw [mul_comm, ← hn]⟩
  have he := i3_odd_ratio hj hjn hg hu ho
  rw [hn, pow_succ, ← mul_assoc, ← mul_assoc] at he
  have hb := Nat.lt_of_mul_lt_mul_right he
  have h64 : u < 64 := by
    by_contra! hu'
    have hv : 64 ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left hu' 3
    have ht : 2 ^ h ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hw := List.all_eq_true.mp checked h (List.mem_range.mpr (by omega))
  have hc := List.all_eq_true.mp hw u (List.mem_range.mpr h64)
  rw [ite_eq_left (And.intro (Nat.odd_iff.mp ho) hb), ← hn] at hc
  obtain ⟨-, -, h1, h2⟩ := i3_constraints hj hjn hg
  exact (rowCheck_sound hj hjn h1 h2 hc).elim

end Erdos699I3
