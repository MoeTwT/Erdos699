module

public import Erdos699.CubicCenter

/-!
# The odd part of a hypothetical cubic counterexample

Write `n = j + c`, `L = n - 1`, `2M = n - 2`. For each odd divisor `u` of `n`,
the low digits give a divisor of `27 (jc)² (j-1) (c-1)` equal to `8 u⁴ L³ M²`.
The two products `jc` and `(j-1)(c-1)` are bounded using their arithmetic means.
The approach follows the odd-part estimate in the Foundation-0 cubic frontier note.
-/

@[expose] public section

namespace Erdos699I3

private def oddProduct (j c : ℕ) : ℕ := (j * c) ^ 2 * ((j - 1) * (c - 1))

/-- When the single factor of three does not cancel, both columns are divisible
by the odd part. Otherwise one of the columns is one modulo three. -/
private lemma odd_split {n j u : ℕ} (hn : n ≠ 0) (hu : u ∣ n) (ho : Odd u)
    (hc : cpart n ∣ j) :
    u ∣ j ∨ (u ∣ 3 * j ∧ 3 ∣ n ∧ ¬ 3 ∣ j) := by
  have hd : u ∣ 3 ^ e3 n * cpart n := by
    apply ((Nat.coprime_two_right.mpr ho).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
    rwa [← mul_assoc, decomp]
  rcases e3_cases n with he | he
  · rw [he, pow_zero, one_mul] at hd
    exact Or.inl (hd.trans hc)
  rw [he, pow_one] at hd
  by_cases h3 : 3 ∣ j
  · have hnc : ¬ 3 ∣ cpart n :=
      fun h => not_nine_dvd_of_e3 hn he (nine_dvd_of_three_dvd_cpart hn h)
    exact Or.inl (hd.trans
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hnc).mul_dvd_of_dvd_of_dvd h3 hc))
  exact Or.inr ⟨hd.trans (Nat.mul_dvd_mul_left 3 hc), three_dvd_of_e3 he, h3⟩

private lemma odd_fourth_dvd {n j c u : ℕ} (hj : 3 < j) (hc : j < c)
    (hn : j + c = n) (hu : u ∣ n) (ho : Odd u) (hp : cpart n ∣ j) :
    u ^ 4 ∣ 27 * oddProduct j c := by
  rcases odd_split (by omega) hu ho hp with h | ⟨h, h3, hnj⟩
  · have hu' : u ∣ c := by
      rw [← hn] at hu
      exact (Nat.dvd_add_right h).mp hu
    have hd := pow_dvd_pow_of_dvd (Nat.mul_dvd_mul h hu') 2
    rw [show (u * u) ^ 2 = u ^ 4 by ring] at hd
    exact (hd.mul_right _).mul_left _
  · have hu' : u ∣ 3 * c := by
      apply (Nat.dvd_add_right h).mp
      rw [← mul_add, hn]
      exact hu.mul_left _
    have haux : 3 ∣ (j - 1) * (c - 1) := by
      rcases (show 3 ∣ j - 1 ∨ 3 ∣ c - 1 by omega) with h' | h'
      · exact h'.mul_right _
      · exact h'.mul_left _
    obtain ⟨k, hk⟩ := haux
    have hd := pow_dvd_pow_of_dvd (Nat.mul_dvd_mul h hu') 2
    rw [show (u * u) ^ 2 = u ^ 4 by ring] at hd
    unfold oddProduct
    rw [hk, show 27 * ((j * c) ^ 2 * (3 * k)) = (3 * j * (3 * c)) ^ 2 * k by ring]
    exact hd.mul_right _

private lemma odd_eight_dvd {j c : ℕ} (hj : 3 < j) (h4 : 4 ∣ j + c) :
    8 ∣ oddProduct j c := by
  unfold oddProduct
  by_cases he : 2 ∣ j
  · have h : 4 ∣ j * c := Nat.mul_dvd_mul he (show 2 ∣ c by omega)
    exact (show 8 ∣ (j * c) ^ 2 from
      (show 8 ∣ 4 ^ 2 by decide).trans (pow_dvd_pow_of_dvd h 2)).mul_right _
  · have h : 8 ∣ (j - 1) * (c - 1) := by
      rcases (show 4 ∣ j - 1 ∨ 4 ∣ c - 1 by omega) with ht | ht
      · exact Nat.mul_dvd_mul ht (show 2 ∣ c - 1 by omega)
      · exact Nat.mul_dvd_mul (show 2 ∣ j - 1 by omega) ht
    exact h.mul_left _

private lemma odd_prev_pair {n j c : ℕ} (hj : 3 < j) (hc : j < c)
    (hn : j + c = n) (h1 : n - 1 ∣ 3 * (j * (j - 1))) :
    n - 1 ∣ 3 * (j * c) ∧ n - 1 ∣ 3 * ((j - 1) * (c - 1)) := by
  have ha : n - 1 ∣ 3 * (j * c) := by
    apply (Nat.dvd_add_left h1).mp
    rw [show 3 * (j * c) + 3 * (j * (j - 1)) = (n - 1) * (3 * j) by
      zify [show 1 ≤ j by omega, show 1 ≤ n by omega]
      rw [← hn]; push_cast; ring]
    exact Nat.dvd_mul_right _ _
  have hb : n - 1 ∣ 3 * ((j - 1) * (c - 1)) := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right (n - 1) 3)).mp
    rw [show 3 * ((j - 1) * (c - 1)) + (n - 1) * 3 = 3 * (j * c) by
      zify [show 1 ≤ j by omega, show 1 ≤ c by omega, show 1 ≤ n by omega]
      rw [← hn]; push_cast; ring]
    exact ha
  exact ⟨ha, hb⟩

private lemma odd_prev_dvd {n j c : ℕ} (hj : 3 < j) (hc : j < c)
    (hn : j + c = n) (h1 : n - 1 ∣ 3 * (j * (j - 1))) :
    (n - 1) ^ 3 ∣ 27 * oddProduct j c := by
  obtain ⟨ha, hb⟩ := odd_prev_pair hj hc hn h1
  have hd := Nat.mul_dvd_mul (pow_dvd_pow_of_dvd ha 2) hb
  rw [← pow_succ, show (3 * (j * c)) ^ 2 * (3 * ((j - 1) * (c - 1))) =
    27 * oddProduct j c by unfold oddProduct; ring] at hd
  exact hd

private lemma odd_second_dvd {n j c M : ℕ} (hj : 3 < j) (hc : j < c)
    (hn : j + c = n) (hM : M ∣ n - 2)
    (h2 : (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2)) :
    M ^ 2 ∣ oddProduct j c := by
  have ht : M ∣ j * (j - 1) * (j - 2) := (hM.mul_left (n - 1)).trans h2
  have ha : M ∣ j * c * (j - 1) := by
    apply (Nat.dvd_add_left ht).mp
    rw [show j * c * (j - 1) + j * (j - 1) * (j - 2) = (n - 2) * (j * (j - 1)) by
      zify [show 1 ≤ j by omega, show 2 ≤ j by omega, show 2 ≤ n by omega]
      rw [← hn]; push_cast; ring]
    exact hM.mul_right _
  have hb : M ∣ j * c * (c - 1) := by
    apply (Nat.dvd_add_left ha).mp
    rw [← mul_add, show c - 1 + (j - 1) = n - 2 by omega]
    exact hM.mul_left _
  rw [pow_two, show oddProduct j c = j * c * (j - 1) * (j * c * (c - 1)) by
    unfold oddProduct; ring]
  exact Nat.mul_dvd_mul ha hb

private lemma odd_product_dvd {n j c u M : ℕ} (hj : 3 < j) (hc : j < c)
    (hn : j + c = n) (h4 : 4 ∣ n) (hm : 2 * M = n - 2)
    (hu : u ∣ n) (ho : Odd u) (hp : cpart n ∣ j)
    (h1 : n - 1 ∣ 3 * (j * (j - 1)))
    (h2 : (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2)) :
    8 * (u ^ 4 * (n - 1) ^ 3 * M ^ 2) ∣ 27 * oddProduct j c := by
  have hM : M ∣ n - 2 := ⟨2, by rw [mul_comm]; exact hm.symm⟩
  have hUL : u.Coprime (n - 1) := by
    apply Nat.Coprime.of_dvd_left hu
    rw [Nat.coprime_self_sub_right (show 1 ≤ n by omega)]
    exact Nat.coprime_one_right _
  have hUM : u.Coprime M := by
    apply Nat.Coprime.of_dvd_right hM
    have hd : u.gcd (n - 2) ∣ 2 := by
      have ht := Nat.dvd_sub ((Nat.gcd_dvd_left u (n - 2)).trans hu) (Nat.gcd_dvd_right u (n - 2))
      rwa [show n - (n - 2) = 2 by omega] at ht
    have ht := Nat.dvd_gcd (Nat.gcd_dvd_left u (n - 2)) hd
    rw [(Nat.coprime_two_right.mpr ho).gcd_eq_one] at ht
    exact Nat.eq_one_of_dvd_one ht
  have hLM : (n - 1).Coprime M := by
    apply Nat.Coprime.of_dvd_right hM
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have h8 : Nat.Coprime 8 (u ^ 4 * (n - 1) ^ 3 * M ^ 2) := by
    have hl : Nat.Coprime 2 (n - 1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hm' : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact ((((Nat.coprime_two_left.mpr ho).pow_right 4).mul_right
      (hl.pow_right 3)).mul_right (hm'.pow_right 2)).pow_left 3
  apply h8.mul_dvd_of_dvd_of_dvd
  · exact (odd_eight_dvd (c := c) hj (by omega)).mul_left _
  apply ((hUM.pow 4 2).mul_left (hLM.pow 3 2)).mul_dvd_of_dvd_of_dvd
  · exact (hUL.pow 4 3).mul_dvd_of_dvd_of_dvd (odd_fourth_dvd hj hc hn hu ho hp)
      (odd_prev_dvd hj hc hn h1)
  · exact (odd_second_dvd hj hc hn hM h2).mul_left _

private lemma odd_product_bound {n j c u M : ℕ} (hj : 3 < j) (hc : j < c)
    (hn : j + c = n) (hm : 2 * M = n - 2)
    (hd : 8 * (u ^ 4 * (n - 1) ^ 3 * M ^ 2) ∣ 27 * oddProduct j c) :
    128 * u ^ 4 * (n - 1) ^ 3 ≤ 27 * n ^ 4 := by
  have hj1 : 0 < j - 1 := by omega
  have hc1 : 0 < c - 1 := by omega
  have hM0 : 0 < M := by omega
  have hp : 0 < oddProduct j c := by
    unfold oddProduct
    have hj0 : 0 < j := by omega
    have hc0 : 0 < c := by omega
    positivity
  have hl := Nat.le_of_dvd (Nat.mul_pos (show 0 < 27 by decide) hp) hd
  have hA : 4 * (j * c) ≤ n ^ 2 := by
    rw [← hn]
    zify
    nlinarith only [sq_nonneg ((j : ℤ) - c)]
  have hB : (j - 1) * (c - 1) ≤ M ^ 2 := by
    have ht : j - 1 + (c - 1) = 2 * M := by omega
    zify [show 1 ≤ j by omega, show 1 ≤ c by omega] at ht ⊢
    nlinarith only [congrArg (fun z : ℤ => z ^ 2) ht, sq_nonneg ((j : ℤ) - c)]
  have hU : 16 * oddProduct j c ≤ n ^ 4 * M ^ 2 := by
    unfold oddProduct
    linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left hA 2) hB]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hM0 (n := 2))
  linarith only [hl, hU]

/-- The unrounded estimate for any odd divisor of a bad cubic row. -/
theorem i3_odd_estimate {n j u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) : 128 * u ^ 4 * (n - 1) ^ 3 ≤ 27 * n ^ 4 := by
  obtain ⟨h4, hjn', h1, h2⟩ := i3_constraints hj hjn hg
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have hd := odd_product_dvd (c := n - j) (M := (n - 2) / 2) hj (by omega)
    (by omega) h4 (by omega) hu ho h0 h1 h2
  exact odd_product_bound hj (by omega) (by omega) (by omega) hd

/-- Every odd divisor of a hypothetical cubic counterexample's row is small. -/
theorem i3_odd_divisor {n j u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) : 3 * u ^ 4 < n := by
  have hV := i3_odd_estimate hj hjn hg hu ho
  have hW := Nat.pow_le_pow_left (show 7 * n ≤ 8 * (n - 1) by omega) 3
  have hn0 : 0 < n := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := n ^ 3)
  linarith only [hV, Nat.mul_le_mul_left (u ^ 4) hW, show 0 < n ^ 4 by positivity]

/-- Rounding the estimate after handling the smallest odd divisor separately
gives a ratio of 127/27, close to its limiting coefficient of 128/27. -/
theorem i3_odd_ratio {n j u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) : 127 * u ^ 4 < 27 * n := by
  by_cases h : u ≤ 1
  · have hx : u ^ 4 ≤ 1 := Nat.pow_le_pow_left h 4
    omega
  have hu3 : 3 ≤ u := by have := Nat.odd_iff.mp ho; omega
  have hu4 : 81 ≤ u ^ 4 := Nat.pow_le_pow_left hu3 4
  have hb := i3_odd_divisor hj hjn hg hu ho
  let x := n - 1
  have hx : 243 ≤ x := by unfold x; omega
  have hpoly : 27 * (x + 1) ^ 4 < (27 * (x + 1) + 82) * x ^ 3 := by
    linarith only [Nat.mul_le_mul_right (x ^ 2) hx, Nat.mul_le_mul_right x hx, hx]
  rw [show x + 1 = n by omega] at hpoly
  have hk := Nat.lt_of_mul_lt_mul_right ((i3_odd_estimate hj hjn hg hu ho).trans_lt hpoly)
  have hop := Nat.odd_iff.mp (show Odd (u ^ 4) from ho.pow)
  have h4 := (i3_constraints hj hjn hg).1
  omega

/-- An integer-coefficient version of the odd-part estimate. -/
theorem i3_odd_four {n j u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) : 4 * u ^ 4 < n := by
  have := i3_odd_ratio hj hjn hg hu ho
  omega

/-- In particular, writing the row as `2 ^ h * u` with `u` odd gives `3 * u ^ 4 < n`. -/
theorem i3_odd_part {n j h u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hn : n = 2 ^ h * u) (ho : Odd u) : 3 * u ^ 4 < n :=
  i3_odd_divisor hj hjn hg (hn ▸ Nat.dvd_mul_left u (2 ^ h)) ho


/-- A single integer quotient controls the cubic approximation. Here P+3 is
3j(n−j)/(n−1), and M is (n−2)/2. No factorization of M is needed. -/
theorem i3_cubic_quotient {n j u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) :
    ∃ M P F : ℕ, 2 * M + 2 = n ∧ 0 < P ∧ P + 3 ≤ 2 * M ∧ 0 < F ∧
      (P + 3) ^ 2 * P = 8 * F * u ^ 4 * M ^ 2 := by
  obtain ⟨h4, hjn', h1, h2⟩ := i3_constraints hj hjn hg
  let c := n - j
  let M := (n - 2) / 2
  have hM : 2 * M = n - 2 := by unfold M; omega
  have hc : j < c := by unfold c; omega
  have hn : j + c = n := by unfold c; omega
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  obtain ⟨P, hp⟩ := (odd_prev_pair hj hc hn h1).2
  obtain ⟨F, hf⟩ := odd_product_dvd hj hc hn h4 hM hu ho h0 h1 h2
  have hj1 : 0 < j - 1 := by omega
  have hc1 : 0 < c - 1 := by omega
  have hp0 : 0 < P := Nat.pos_of_mul_pos_left (hp ▸ (by positivity : 0 < 3 * ((j-1)*(c-1))))
  have hz : 3 * (j * c) = (n - 1) * (P + 3) := by
    rw [mul_add, ← hp]
    zify [show 1 ≤ j by omega, show 1 ≤ c by omega, show 1 ≤ n by omega]
    rw [← hn]; push_cast; ring
  have hz' : P + 3 ≤ 2 * M := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n - 1)
    rw [← hz, hM]
    have hn12 : 12 ≤ n := by omega
    zify [show 2 ≤ n by omega, show 1 ≤ n by omega] at *
    nlinarith only [sq_nonneg ((j : ℤ) - c), congrArg (fun a : ℤ => a ^ 2) hn,
      mul_nonneg (show 0 ≤ (n : ℤ) by omega) (show 0 ≤ (n : ℤ) - 12 by omega)]
  have hEq : (P + 3) ^ 2 * P = 8 * F * u ^ 4 * M ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < n - 1) 3)
    calc
      _ = ((n - 1) * (P + 3)) ^ 2 * ((n - 1) * P) := by ring
      _ = 27 * oddProduct j c := by rw [← hz, ← hp]; unfold oddProduct; ring
      _ = _ := by rw [hf]; ring
  refine ⟨M, P, F, by omega, hp0, hz', ?_, hEq⟩
  by_contra! h
  have hf0 : F = 0 := by omega
  rw [hf0, mul_zero, zero_mul, zero_mul] at hEq
  exact (by positivity : 0 < (P + 3) ^ 2 * P).ne' hEq

end Erdos699I3
