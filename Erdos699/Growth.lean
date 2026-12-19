module

public import Erdos699.Quartic

/-!
# Uniform growth beyond the cubic case

The bounds in this file hold without assuming failure of the conjecture.
Two common primes alone do not certify the size of the larger prime.
-/

@[expose] public section
namespace Erdos699

theorem two_pow_le_gcd {n i j : ℕ} (hij : i < j) (hj : j ≤ n / 2) :
    2 ^ i ≤ Nat.gcd (n.choose i) (n.choose j) := by
  let g := Nat.gcd (n.choose i) (n.choose j)
  have hB := Nat.choose_pos hij.le
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega : i ≤ n))
  have hv : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos hg hB) (choose_dvd_gcd_mul hij.le)
  have hc := choose_mul_pow_le (i := i) (show j ≤ n by omega)
  have h : j.choose i * (2 ^ i * j ^ i) ≤ j.choose i * (g * j ^ i) := by
    calc
      _ = j.choose i * (2 * j) ^ i := by rw [mul_pow]
      _ ≤ j.choose i * n ^ i :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ g * j.choose i * j ^ i := hc.trans (Nat.mul_le_mul_right _ hv)
      _ = j.choose i * (g * j ^ i) := by ring
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left h hB)
    (Nat.pow_pos (by omega : 0 < j))

private theorem quartic_large {n j : ℕ} (hn : 2 ^ 30 ≤ n) (hij : 4 < j)
    (hj : j ≤ n / 2) : n < Nat.gcd (n.choose 4) (n.choose j) := by
  by_contra! h
  have hd := Nat.pow_sub_le_descFactorial n 4
  rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 4 = 24 by decide] at hd
  have hc : n ^ 4 ≤ 30 * n.choose 4 := by
    have hf := Nat.pow_le_pow_left (show 31 * n ≤ 32 * (n + 1 - 4) by omega) 4
    linarith only [hf, hd, Nat.zero_le (n.choose 4)]
  have he := (quartic_gcd hij hj).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 6))
  rw [← pow_add] at he
  have ht := Nat.pow_le_pow_left hc 6
  rw [← pow_mul, mul_pow] at ht
  have hu : n ^ 23 * n ≤ n ^ 23 * 30 ^ 6 := by
    rw [← pow_succ, mul_comm (n ^ 23)]
    exact ht.trans (Nat.mul_le_mul_left _ he)
  have := Nat.le_of_mul_le_mul_left hu (Nat.pow_pos (by omega : 0 < n))
  omega

private theorem degree_gap (i : ℕ) (hi : 8 ≤ i) :
    6 * (3 * ((2 * i / 3) * (2 * i / 3 + 1) / 2) + (3 * (2 * i / 3) + 1 - i)) ≤
      5 * ((3 * (2 * i / 3) + 1 - i) * i) := by
  by_cases h : i < 10
  · interval_cases i <;> decide
  set k := 2 * i / 3
  set m := 3 * k + 1 - i
  let t := 2 * i - 3 * k
  have hm : m + i = 3 * k + 1 := by omega
  have ht : t + 3 * k = 2 * i := by dsimp [t]; omega
  have ht2 : t ≤ 2 := by omega
  have ht6 : t * (t + 1) ≤ 6 := Nat.mul_le_mul ht2 (show t + 1 ≤ 3 by omega)
  have he : (4 * i + 4) * m + t * (t + 1) = 9 * k * (k + 1) + 2 * i + 4 := by
    zify at hm ht ⊢
    linear_combination (4 * i + 4) * hm + (t + 2 * i - 3 * k + 1) * ht
  have hh : 2 * (k * (k + 1) / 2) ≤ k * (k + 1) := by omega
  linarith only [he, ht6, hh, Nat.mul_le_mul_left m (show 10 ≤ i by omega), hi]

private theorem pow_six_lt (i : ℕ) (hi : 32 ≤ i) : i ^ 6 < 2 ^ i := by
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have h : (i + 1) ^ 6 ≤ 2 * i ^ 6 := by
      have ht := Nat.pow_le_pow_left (show 12 * (i + 1) ≤ 13 * i by omega) 6
      rw [mul_pow, mul_pow] at ht
      linarith only [ht, Nat.zero_le (i ^ 6)]
    rw [pow_succ' 2 i]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))

/-- The gcd is larger than the row number once i ≥ 4 and n ≥ 2^30. -/
theorem gcd_gt_row {n i j : ℕ} (hn : 2 ^ 30 ≤ n) (hi : 4 ≤ i) (hij : i < j)
    (hj : j ≤ n / 2) : n < Nat.gcd (n.choose i) (n.choose j) := by
  by_cases hi4 : i = 4
  · subst i
    exact quartic_large hn hij hj
  by_contra! hg
  let k := 2 * i / 3
  let m := 3 * k + 1 - i
  let M := m * i
  let U := 3 * (k * (k + 1) / 2) + m
  have hW : (n.choose i) ^ m ≤ n ^ U := by
    dsimp [U]
    rw [pow_add]
    exact (gcd_growth hij hj (show k ≤ i by dsimp [k]; omega)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _))
  have hc := choose_mul_pow_le (n := n) (j := i) (i := i) (by omega)
  rw [Nat.choose_self, one_mul] at hc
  have hu := Nat.pow_le_pow_left hc m
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i m] at hu
  have hv : n ^ M ≤ n ^ U * i ^ M := hu.trans (Nat.mul_le_mul_right _ hW)
  have hsub (hlt : U < M) : (2 ^ 30) ^ (M - U) ≤ i ^ M ∧ n ^ (M - U) ≤ i ^ M := by
    have hq : n ^ (M - U) ≤ i ^ M := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n ^ U from Nat.pow_pos (by omega))
      rwa [← pow_add, Nat.add_sub_of_le hlt.le]
    exact ⟨(Nat.pow_le_pow_left hn _).trans hq, hq⟩
  have hi5 : 5 ≤ i := by omega
  by_cases ht : i < 8
  · have hlt : U < M := by dsimp [U, M, m, k]; interval_cases i <;> decide
    have hh := (hsub hlt).1
    dsimp [M, U, m, k] at hh
    interval_cases i <;> norm_num at hh
  have hd : 6 * U ≤ 5 * M := degree_gap i (by omega)
  have hM : 0 < M := Nat.mul_pos (by dsimp [m, k]; omega) (by omega)
  have hlt : U < M := by omega
  have hq := (hsub hlt).2.trans (Nat.pow_le_pow_right (by omega : 0 < i)
    (show M ≤ 6 * (M - U) by omega))
  rw [pow_mul] at hq
  have hni := (Nat.pow_le_pow_iff_left (by omega : M - U ≠ 0)).mp hq
  have hi32 : 32 ≤ i := (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    (show 32 ^ 6 ≤ i ^ 6 from hn.trans hni)
  exact (pow_six_lt i hi32).not_ge ((two_pow_le_gcd hij hj).trans (hg.trans hni))

theorem two_common_primes {n i j : ℕ} (hn : 2 ^ 30 ≤ n) (hi : 4 ≤ i) (hij : i < j)
    (hj : j ≤ n / 2) : 2 ≤ (Nat.gcd (n.choose i) (n.choose j)).primeFactors.card := by
  let g := Nat.gcd (n.choose i) (n.choose j)
  have h : n < g := gcd_gt_row hn hi hij hj
  have h0 : 0 < n := by omega
  have hc : g ≤ n ^ g.primeFactors.card :=
    le_pow_card_of_dvd_choose h0.ne' (by omega) (by omega : i ≤ n) (Nat.gcd_dvd_left _ _)
  by_contra! hl
  have h1 : g.primeFactors.card ≤ 1 := Nat.le_of_lt_succ hl
  have ht := hc.trans (Nat.pow_le_pow_right h0 h1)
  rw [pow_one] at ht
  exact h.not_ge ht

/-- If i = 4 or 5, a large counterexample must have both 2 and 3 in its gcd. -/
theorem six_dvd_of_small_bad {n i j : ℕ} (hn : 2 ^ 30 ≤ n) (hi : 4 ≤ i) (hi' : i ≤ 5)
    (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    6 ∣ Nat.gcd (n.choose i) (n.choose j) := by
  let g := Nat.gcd (n.choose i) (n.choose j)
  have hs : g.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpi : p < i := lt_of_not_ge fun h => hbad ⟨p, hp', h, Nat.dvd_of_mem_primeFactors hp⟩
    have := hp'.two_le
    have := hp'.eq_two_or_odd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have he : g.primeFactors = ({2, 3} : Finset ℕ) :=
    Finset.eq_of_subset_of_card_le hs ((show ({2, 3} : Finset ℕ).card = 2 by decide).le.trans
      (two_common_primes hn hi hij hj))
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors (show 2 ∈ g.primeFactors by rw [he]; simp))
    (Nat.dvd_of_mem_primeFactors (show 3 ∈ g.primeFactors by rw [he]; simp))

private theorem amplified_bound {n i g m D : ℕ} (hn : 0 < n) (hin : i ≤ n)
    (hm : 0 < m) (hsize : i ^ 128 ≤ n)
    (hdeg : 128 * D + 144 * m ≤ 127 * (m * i))
    (hg : (n.choose i) ^ m ≤ n ^ D * g ^ m) : n ^ 9 ≤ g ^ 8 := by
  have hc := choose_mul_pow_le (n := n) (j := i) (i := i) hin
  rw [Nat.choose_self, one_mul] at hc
  have hu := Nat.pow_le_pow_left hc m
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i m] at hu
  have hv := Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_right _ hg)) 128
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm (m * i) 128, pow_mul i] at hv
  have hw := hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize (m * i)))
  apply (Nat.pow_le_pow_iff_left (by omega : 16 * m ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn (n := D * 128 + m * i))
  rw [← pow_mul, ← pow_add, ← pow_mul, pow_add n (D * 128) (m * i), mul_right_comm (n ^ (D * 128)),
    show 8 * (16 * m) = m * 128 by omega]
  exact (Nat.pow_le_pow_right hn (by omega)).trans hw

/-- A uniform power saving for every bounded smaller column, without a badness assumption. -/
theorem gcd_power {n i j : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hsize : i ^ 128 ≤ n) : n ^ 9 ≤ Nat.gcd (n.choose i) (n.choose j) ^ 8 := by
  by_cases h4 : i = 4
  · subst i
    exact amplified_bound (by omega) (by omega) (by decide) hsize (by decide) (quartic_gcd hij hj)
  let k := 2 * i / 3
  let m := 3 * k + 1 - i
  let D := 3 * (k * (k + 1) / 2)
  have hd : 128 * D + 144 * m ≤ 127 * (m * i) := by
    by_cases ht : i < 8
    · have : 5 ≤ i := by omega
      dsimp [D, m, k]
      interval_cases i <;> decide
    have h₁ : 6 * (D + m) ≤ 5 * (m * i) := degree_gap i (by omega)
    have h₂ := Nat.mul_le_mul_left m (show 8 ≤ i by omega)
    omega
  exact amplified_bound (by omega) (by omega) (by dsimp [m, k]; omega) hsize hd
    (gcd_growth hij hj (show k ≤ i by dsimp [k]; omega))

end Erdos699
