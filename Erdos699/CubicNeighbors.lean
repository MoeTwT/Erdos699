module

public import Erdos699.CubicValuation
public import Erdos699.LeeBasic

/-!
# Exact cubic transfer and the two sides of the first neighbour

We use the cofactor idea of Foundation-0, erdos_699/cubic (commit
c39907d7ce752152622434be0f06df784a316293). Instead of splitting off an
inactive factor of 3 we transfer the whole odd part, then use the identity
J(C−1)(n+C−2) + C(C−1)(C−2) = n(n−2)(C−1), where J+C=n.
The bound applies to any divisor common to J and n−1.
-/

@[expose] public section
namespace Erdos699I3

/-- With a bad cubic column the cubic numerator of either orientation
contains u(n−1)(n−2), simultaneously for every odd divisor u of n. -/
theorem i3_transfer {n J u : ℕ} (hJ : 3 ≤ J) (hJn : J ≤ n) (h4 : 4 ∣ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose J) → p = 2)
    (hu : u ∣ n) (ho : Odd u) :
    u * (n - 1) * (n - 2) ∣ J * (J - 1) * (J - 2) := by
  let M := (n - 2) / 2
  let D := u * (n - 1) * M
  let g := Nat.gcd (n.choose 3) (n.choose J)
  have hm : n - 2 = 2 * M := by unfold M; omega
  have hd : Odd D :=
    (ho.mul (Nat.odd_iff.mpr (by omega : (n-1) % 2 = 1))).mul
      (Nat.odd_iff.mpr (by unfold M; omega))
  have hc : D.Coprime g := by
    by_contra h
    obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    rw [hg p hp hb] at ha
    exact (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hd)) ha
  have ht : n * (n - 1) * (n - 2) ∣ g * (J * (J - 1) * (J - 2)) := by
    rw [← choose_three_mul, ← choose_three_mul, ← mul_assoc g]
    exact Nat.mul_dvd_mul (Erdos699.choose_dvd_gcd_mul hJ) (dvd_refl _)
  have hD : D ∣ J * (J - 1) * (J - 2) := by
    apply hc.dvd_of_dvd_mul_left
    have hm' : M ∣ n - 2 := ⟨2, by rw [mul_comm]; exact hm⟩
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul hu (dvd_refl _)) hm').trans ht
  have hev : 2 ∣ J * (J - 1) * (J - 2) := by
    rw [← choose_three_mul]
    exact (by decide : 2 ∣ 6).mul_left _
  rw [show u * (n - 1) * (n - 2) = 2 * D by unfold D; rw [hm]; ring]
  exact (Nat.coprime_two_left.mpr hd).mul_dvd_of_dvd_of_dvd hev hD

private theorem first_num {n C J u P : ℕ} (hC : 3 ≤ C) (hJ : 3 ≤ J)
    (hc : J + C = n) (hP : P ∣ n - 1) (hPJ : P ∣ J) (hu : u ∣ n)
    (ht : u * (n - 1) * (n - 2) ∣ C * (C - 1) * (C - 2)) :
    u * (n - 2) * P ^ 3 ∣ J * (C - 1) * (n + C - 2) := by
  have ha : (n - 1).Coprime n := by
    rw [Nat.coprime_comm, Nat.coprime_self_sub_right (by omega)]
    exact Nat.coprime_one_right _
  have hb : (n - 1).Coprime (n - 2) := by
    rw [show n - 2 = n - 1 - 1 by omega, Nat.coprime_self_sub_right (by omega)]
    exact Nat.coprime_one_right _
  have hcop := (Nat.Coprime.of_dvd_left hP
    ((ha.coprime_dvd_right hu).mul_right hb)).pow_left 3
  apply hcop.symm.mul_dvd_of_dvd_of_dvd
  · have h₁ : u * (n - 2) ∣ C * (C - 1) * (C - 2) :=
      (Nat.mul_dvd_mul (Nat.dvd_mul_right u (n - 1)) (dvd_refl _)).trans ht
    apply (Nat.dvd_add_left h₁).mp
    rw [show J * (C - 1) * (n + C - 2) + C * (C - 1) * (C - 2) =
        n * (n - 2) * (C - 1) by
      zify [show 2 ≤ n + C by omega, show 1 ≤ C by omega, show 2 ≤ C by omega,
        show 2 ≤ n by omega]
      rw [← hc]; push_cast; ring]
    exact (Nat.mul_dvd_mul hu (dvd_refl _)).mul_right _
  · have hpc : P ∣ C - 1 := by
      rw [show C - 1 = n - 1 - J by omega]
      exact Nat.dvd_sub hP hPJ
    rw [pow_succ, pow_two, show n + C - 2 = (n - 1) + (C - 1) by omega]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hPJ hpc) (dvd_add hP hpc)

private theorem first_shape {n C J : ℕ} (hC : 3 ≤ C) (hJ : 3 ≤ J)
    (hc : J + C = n) :
    27 * (J * (C - 1) * (n + C - 2)) ^ 2 ≤ 4 * ((n - 1) ^ 3) ^ 2 := by
  let T := n - 1
  let y := C - 1
  have hy : y ≤ T := by unfold T y; omega
  have hn : n + C - 2 = T + y := by unfold T y; omega
  have hj : J = T - y := by unfold T y; omega
  change 27 * (J * y * (n + C - 2)) ^ 2 ≤ 4 * (T ^ 3) ^ 2
  rw [hj, hn]
  zify [hy]
  have hpos : (0 : ℤ) ≤ 4 * (T : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 := by
    have hle : (y : ℤ) ^ 2 ≤ (T : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hy 2
    linarith only [hle, sq_nonneg (T : ℤ)]
  linarith only [mul_nonneg (sq_nonneg ((T : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2)) hpos]

private theorem eight_even {a b : ℕ} (he : 2 ∣ a)
    (hs : (a + b) % 4 = 2) : 8 ∣ a * b := by
  rcases (show 4 ∣ a ∨ 4 ∣ b by omega) with h | h
  · exact Nat.mul_dvd_mul h (show 2 ∣ b by omega)
  · exact Nat.mul_dvd_mul he h

private theorem lift_two {A m d : ℕ} (ho : Odd m) (ha : 2 * m ∣ A)
    (hd : 2 * 2 ^ d ∣ A) : 2 ^ d * (2 * m) ∣ A := by
  obtain ⟨k, hk⟩ := ha
  rw [hk, mul_assoc] at hd
  have h := ((Nat.coprime_two_left.mpr ho).pow_left d).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)
  rw [hk, mul_comm (2^d)]
  exact Nat.mul_dvd_mul (dvd_refl _) h

/-- The same inequality with a two-power picked up in both orientations. -/
private theorem first_extra {n j u P d : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) (hp : P ∣ n - 1) (hor : P ∣ j ∨ P ∣ n - j)
    (hex : ∀ J C : ℕ, 3 ≤ J → 3 ≤ C → J + C = n → (J = j ∨ J = n - j) →
      2 * 2 ^ d ∣ J * (C - 1) * (n + C - 2)) :
    27 * (2 ^ d * u) ^ 2 * P ^ 6 < 4 * n ^ 4 := by
  have h4 := (i3_constraints hj hjn hg).1
  have ht := i3_transfer hj.le (by omega) h4 hg hu ho
  have hc : u * (n - 1) * (n - 2) ∣ (n - j) * (n - j - 1) * (n - j - 2) := by
    apply i3_transfer (by omega) (by omega) h4 _ hu ho
    rwa [Nat.choose_symm (by omega : j ≤ n)]
  have haux : ∀ J C : ℕ, 3 ≤ J → 3 ≤ C → J + C = n → (J = j ∨ J = n - j) → P ∣ J →
      u * (n - 1) * (n - 2) ∣ C * (C - 1) * (C - 2) →
      27 * (2 ^ d * u) ^ 2 * P ^ 6 < 4 * n ^ 4 := by
    intro J C hJ hC hsum horient hd htr
    have hprod := first_num hC hJ hsum hp hd hu htr
    have hpos : 0 < J * (C - 1) * (n + C - 2) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    let M := (n - 2) / 2
    have hp2 : Odd P := by
      exact Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (n - 1) % 2 = 1)) hp
    have hodd : Odd (u * M * P ^ 3) :=
      (ho.mul (Nat.odd_iff.mpr (by unfold M; omega))).mul hp2.pow
    have hmu : 2 * (u * M * P ^ 3) = u * (n - 2) * P ^ 3 := by
      rw [show n - 2 = 2 * M by unfold M; omega]; ring
    have hlift := lift_two hodd (hmu.symm ▸ hprod) (hex J C hJ hC hsum horient)
    rw [hmu] at hlift
    have hlo := Nat.pow_le_pow_left (Nat.le_of_dvd hpos hlift) 2
    have hhi := first_shape hC hJ hsum
    have hstrict : (n - 1) ^ 3 < n ^ 2 * (n - 2) := by
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
      nlinarith [show (8 : ℤ) ≤ n by omega]
    have hsq := Nat.pow_lt_pow_left hstrict (by decide : 2 ≠ 0)
    apply Nat.lt_of_mul_lt_mul_right (a := (n - 2) ^ 2)
    linarith only [hlo, hhi, hsq]
  rcases hor with h | h
  · exact haux j (n - j) (by omega) (by omega) (by omega) (.inl rfl) h hc
  · exact haux (n - j) j (by omega) (by omega) (by omega) (.inr rfl) h ht

/-- The product of all components bearing one common first-neighbour
label satisfies a single sixth-power inequality. -/
theorem i3_first_group {n j u P : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) (hp : P ∣ n - 1) (hor : P ∣ j ∨ P ∣ n - j) :
    27 * u ^ 2 * P ^ 6 < 4 * n ^ 4 := by
  have h := first_extra (d := 0) hj hjn hg hu ho hp hor (by
    intro J C hJ hC hs _
    rw [pow_zero, mul_one]
    by_cases he : 2 ∣ J
    · exact (he.mul_right _).mul_right _
    have := (i3_constraints hj hjn hg).1
    exact ((show 2 ∣ C - 1 by omega).mul_left _).mul_right _)
  simpa using h

/-- When the column is even, the two even factors supply a factor eight. -/
theorem i3_first_even {n j u P : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) (hp : P ∣ n - 1) (hor : P ∣ j ∨ P ∣ n - j)
    (he : 2 ∣ j) : 108 * u ^ 2 * P ^ 6 < n ^ 4 := by
  have h := first_extra (d := 2) hj hjn hg hu ho hp hor (by
    intro J C hJ hC hs hJ'
    have := (i3_constraints hj hjn hg).1
    rw [mul_right_comm]
    exact (eight_even (by omega : 2 ∣ J)
      (by omega : (J + (n + C - 2)) % 4 = 2)).mul_right _)
  linarith only [h]

/-- Even very high shared 2-adic valuations carry through to the group bound. -/
theorem i3_first_common {n j u P d : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) (hp : P ∣ n - 1) (hor : P ∣ j ∨ P ∣ n - j)
    (hdn : 2 ^ d ∣ n) (hdj : 2 ^ d ∣ j) :
    27 * (2 ^ d * u) ^ 2 * P ^ 6 < 4 * n ^ 4 := by
  apply first_extra hj hjn hg hu ho hp hor
  intro J C hJ hC hs hJ'
  have hJd : 2 ^ d ∣ J := by
    rcases hJ' with rfl | rfl
    · exact hdj
    · exact Nat.dvd_sub hdn hdj
  have := (i3_constraints hj hjn hg).1
  rw [mul_assoc J, mul_comm 2 (2 ^ d)]
  apply Nat.mul_dvd_mul hJd
  rcases (show 2 ∣ C - 1 ∨ 2 ∣ n + C - 2 by omega) with h | h
  · exact h.mul_right _
  · exact h.mul_left _


private theorem first_congruences {n j u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) {J : ℕ} (hor : J = j ∨ J = n - j) :
    n - 1 ∣ 3 * (J * (J - 1)) ∧ u ∣ 3 * J := by
  have hJ : 3 < J := by omega
  have hjn' : J ≤ n := by omega
  have hg' : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose J) → p = 2 := by
    rcases hor with rfl | rfl
    · exact hg
    · rwa [Nat.choose_symm (by omega : j ≤ n)]
  constructor
  · have h1 : cpart (n - 1) ∣ J * (J - 1) := by
      simpa [Finset.prod_range_succ] using
        cpart_dvd_prod (k := 1) (by omega) (by omega) hjn' hg'
    have h4 := (i3_constraints hj hjn hg).1
    have hd := decomp_odd (x := n - 1) (by omega)
    have ht : 3 ^ e3 (n - 1) ∣ 3 := by
      rcases e3_cases (n - 1) with he | he <;> simp [he]
    exact hd ▸ (Nat.mul_dvd_mul ht h1)
  · have h0 : cpart n ∣ J := by
      simpa using cpart_dvd_prod (k := 0) (by omega) (by omega) hjn' hg'
    have hd : u ∣ 3 ^ e3 n * cpart n := by
      apply ((Nat.coprime_two_right.mpr ho).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
      rwa [← mul_assoc, decomp]
    have ht : 3 ^ e3 n ∣ 3 := by rcases e3_cases n with he | he <;> simp [he]
    exact hd.trans (Nat.mul_dvd_mul ht h0)

private theorem second_coprime {n Q : ℕ} (hn : 2 ≤ n) (hq : Q ∣ n - 2) :
    Q.Coprime (n - 1) := by
  apply Nat.Coprime.of_dvd_left hq
  rw [show n - 2 = n - 1 - 1 by omega, Nat.coprime_comm,
    Nat.coprime_self_sub_right (by omega)]
  exact Nat.coprime_one_right _

/-- The middle class on the second neighbour has two small factors. -/
theorem i3_second_middle {n j Q : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hq : Q ∣ n - 2) (hd : Q ∣ j - 1) : 4 * Q ^ 2 < 3 * n := by
  let C := n - j
  have hc : j + C = n := by unfold C; omega
  have hC : 3 < C := by omega
  have h1 := (i3_constraints hj hjn hg).2.2.1
  have hh : n - 1 ∣ 3 * ((j - 1) * (C - 1)) := by
    apply (Nat.dvd_add_left h1).mp
    rw [show 3 * ((j - 1) * (C - 1)) + 3 * (j * (j - 1)) = (n - 1) * (3 * (j - 1)) by
      zify [show 1 ≤ j by omega, show 1 ≤ C by omega, show 1 ≤ n by omega]
      rw [← hc]; push_cast; ring]
    exact Nat.dvd_mul_right _ _
  have hqC : Q ∣ C - 1 := by
    rw [show C - 1 = n - 2 - (j - 1) by omega]
    exact Nat.dvd_sub hq hd
  have hq2 : Q ^ 2 ∣ 3 * ((j - 1) * (C - 1)) := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hd hqC).mul_left _
  have hv := ((second_coprime (by omega) hq).pow_left 2).mul_dvd_of_dvd_of_dvd hq2 hh
  have hk := Nat.le_of_dvd
    (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)) :
      0 < 3 * ((j - 1) * (C - 1))) hv
  apply Nat.lt_of_mul_lt_mul_right (a := n - 1)
  have hs : 4 * ((j - 1) * (C - 1)) < n * (n - 1) := by
    zify [show 1 ≤ n by omega, show 1 ≤ j by omega, show 1 ≤ C by omega]
    rw [← hc]; push_cast
    linarith only [sq_nonneg ((j : ℤ) - C), show 4 ≤ (j : ℤ) by omega,
      show 4 ≤ (C : ℤ) by omega]
  linarith only [hk, hs]

/-- Every outer label determines a positive integer coefficient. It is
divisible by the full odd part, and its residue modulo 4 or 8 is forced. -/
theorem i3_second_coefficient {n j J Q u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) (hor : J = j ∨ J = n - j)
    (hq : Q ∣ (n - 2) / 2) (hd : Q ∣ J) :
    ∃ d : ℕ, 0 < d ∧ u ∣ d ∧ d * Q ^ 2 * (n - 1) = 3 * J * (n + J - 2) ∧
      d * Q ^ 2 < 6 * n ∧ (2 ∣ j → 8 ∣ d) ∧ (¬ 2 ∣ j → d % 4 = 3) := by
  have h4 := (i3_constraints hj hjn hg).1
  have hJ : 3 < J := by omega
  have hJn : J < n := by omega
  have hQ : Q ∣ n - 2 := hq.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ n - 2))
  have hodd : Odd Q := Odd.of_dvd_nat
    (Nat.odd_iff.mpr (by omega : (n - 2) / 2 % 2 = 1)) hq
  obtain ⟨h1, huJ⟩ := first_congruences hj hjn hg hu ho hor
  have hn1 : n - 1 ∣ 3 * J * (n + J - 2) := by
    rw [show n + J - 2 = n - 1 + (J - 1) by omega, mul_add, mul_assoc 3 J (J - 1)]
    exact dvd_add (Nat.dvd_mul_left _ _) h1
  have hq2 : Q ^ 2 ∣ 3 * J * (n + J - 2) := by
    rw [pow_two, show n + J - 2 = n - 2 + J by omega]
    exact Nat.mul_dvd_mul (hd.mul_left 3) (dvd_add hQ hd)
  obtain ⟨d, he⟩ := ((second_coprime (by omega) hQ).pow_left 2).mul_dvd_of_dvd_of_dvd hq2 hn1
  rw [mul_comm _ d, ← mul_assoc] at he
  have hp : 0 < 3 * J * (n + J - 2) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left (by rw [mul_comm _ d, ← mul_assoc, ← he]; exact hp :
    0 < Q ^ 2 * (n - 1) * d)
  have hc1 : u.Coprime (n - 1) := by
    apply Nat.Coprime.of_dvd_left hu
    rw [Nat.coprime_self_sub_right (by omega)]
    exact Nat.coprime_one_right _
  have hcu : u.Coprime (n - 2) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg2 : u.gcd (n - 2) ∣ 2 := by
      have hh := Nat.dvd_sub ((Nat.gcd_dvd_left u (n - 2)).trans hu) (Nat.gcd_dvd_right u (n - 2))
      rwa [show n - (n - 2) = 2 by omega] at hh
    have heq := Nat.dvd_gcd (Nat.gcd_dvd_left u (n - 2)) hg2
    rwa [(Nat.coprime_two_right.mpr ho).gcd_eq_one, Nat.dvd_one] at heq
  have hdu : u ∣ d := by
    apply ((hcu.coprime_dvd_right hQ).pow_right 2).dvd_of_dvd_mul_right
    apply hc1.dvd_of_dvd_mul_right
    rw [← he]
    exact huJ.mul_right _
  have hsmall : d * Q ^ 2 < 6 * n := by
    apply Nat.lt_of_mul_lt_mul_right (a := n - 1)
    rw [← he]
    have hlo := Nat.mul_lt_mul_of_pos_left
      (show n + J - 2 < 2 * (n - 1) by omega) (show 0 < 3 * J by omega)
    linarith only [hlo, Nat.mul_le_mul_right (n - 1) hJn.le]
  refine ⟨d, hd0, hdu, he.symm, hsmall, ?_, ?_⟩
  · intro hev
    have h8 : 8 ∣ 3 * J * (n + J - 2) := by
      rw [mul_assoc]
      exact (eight_even (by omega : 2 ∣ J)
        (by omega : (J + (n + J - 2)) % 4 = 2)).mul_left 3
    have hc : Nat.Coprime 8 (Q ^ 2 * (n - 1)) :=
      (Nat.coprime_two_left.mpr (hodd.pow.mul (Nat.odd_iff.mpr (by omega)))).pow_left 3
    apply hc.dvd_of_dvd_mul_right
    rwa [← mul_assoc, ← he]
  · intro hev
    have hmod : Q ^ 2 ≡ 1 [MOD 4] := by
      have := Nat.odd_iff.mp hodd
      have hm : Q ≡ 1 [MOD 4] ∨ Q ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
      rcases hm with h | h <;> exact (h.pow 2).trans (by decide)
    have hjm : J ≡ 1 [MOD 4] ∨ J ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
    have hnm : n - 1 ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
    have hdm := ((hmod.mul_left d).mul hnm).symm
    rw [← he, mul_one] at hdm
    have harr : 3 * J * (n + J - 2) ≡ 1 [MOD 4] := by
      rcases hjm with h | h
      · have hh : n + J - 2 ≡ 3 [MOD 4] := by unfold Nat.ModEq at *; omega
        exact ((h.mul_left 3).mul hh).trans (by decide)
      · have hh : n + J - 2 ≡ 1 [MOD 4] := by unfold Nat.ModEq at *; omega
        exact ((h.mul_left 3).mul hh).trans (by decide)
    have h := hdm.trans harr
    unfold Nat.ModEq at h
    omega

/-- Except for one specific odd-column identity, even the weak threshold
Q² ≥ n cannot occur. This also forces u = 1 or u = 3. -/
theorem i3_second_outer {n j J Q u : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) (hor : J = j ∨ J = n - j)
    (hq : Q ∣ (n - 2) / 2) (hd : Q ∣ J) :
    Q ^ 2 < 2 * n ∧ u * Q ^ 2 < 6 * n ∧ (2 ∣ j → 4 * u * Q ^ 2 < 3 * n) ∧
    (n ≤ Q ^ 2 → (u = 1 ∨ u = 3) ∧ Odd j ∧ J = n - j ∧
      Q ^ 2 * (n - 1) = J * (n + J - 2)) := by
  obtain ⟨d, hd0, hdu, he, hsmall, h8, h3⟩ :=
    i3_second_coefficient hj hjn hg hu ho hor hq hd
  have hl : 3 ≤ d := by
    by_cases h : 2 ∣ j
    · have := h8 h; omega
    · have := h3 h; omega
  refine ⟨?_, (Nat.mul_le_mul_right _ (Nat.le_of_dvd hd0 hdu)).trans_lt hsmall, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (Q ^ 2) hl
    omega
  · intro h
    have hc : Nat.Coprime 8 u := (Nat.coprime_two_left.mpr ho).pow_left 3
    have hh := Nat.le_of_dvd hd0 (hc.mul_dvd_of_dvd_of_dvd (h8 h) hdu)
    linarith only [Nat.mul_le_mul_right (Q ^ 2) hh, hsmall]
  · intro hqbig
    have hd6 : d < 6 := by
      by_contra! h
      exact hsmall.not_ge (Nat.mul_le_mul h hqbig)
    have hjodd : ¬ 2 ∣ j := by intro h; have := h8 h; omega
    have hd3 : d = 3 := by have := h3 hjodd; omega
    rw [hd3] at hdu he
    have heq : Q ^ 2 * (n - 1) = J * (n + J - 2) := by linarith only [he]
    refine ⟨(Nat.dvd_prime Nat.prime_three).mp hdu, Nat.odd_iff.mpr (by omega), ?_, heq⟩
    rcases hor with rfl | h
    · exfalso
      have hh := Nat.mul_le_mul_right (n - 1) hqbig
      have hv := Nat.mul_lt_mul_of_pos_left
        (show n + J - 2 < 2 * (n - 1) by omega) (show 0 < n by omega)
      linarith only [Nat.mul_le_mul_right (n + J - 2) hjn, hv, heq, hh]
    · exact h


private theorem digits {n j p k r : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hp : p.Prime) (hr : r ≤ 2) (ho : Odd (n - r) ∨ Odd (p ^ k))
    (hk : 3 < p ^ k) (hd : p ^ k ∣ n - r) : j % p ^ k ≤ r := by
  have hk1 : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at hk
    omega
  have hp1 := Nat.pow_dvd_pow p hk1
  rw [pow_one] at hp1
  have hd1 := hp1.trans hd
  have h2 : p ≠ 2 := by
    intro he
    have hodd : Odd p := ho.elim (fun h => Odd.of_dvd_nat h hd1) (fun h => Odd.of_dvd_nat h hp1)
    have := Nat.odd_iff.mp hodd
    omega
  have h5 : 5 ≤ p ∨ p = 3 ∧ 9 ∣ n - r := by
    have := hp.two_le
    have h4 : p ≠ 4 := by intro h; rw [h] at hp; norm_num at hp
    by_cases hp5 : 5 ≤ p
    · exact Or.inl hp5
    have h3 : p = 3 := by omega
    have h2k : 2 ≤ k := by
      by_contra! ht
      rw [show k = 1 by omega, pow_one] at hk
      omega
    refine Or.inr ⟨h3, ?_⟩
    rw [h3] at hd
    exact (Nat.pow_dvd_pow 3 h2k).trans hd
  have ha := prime_dvd_choose_three hp hr (by omega) hd1 h5
  exact digit_lemma hp (by omega) (by omega) hd (by omega : j ≤ n)
    (fun h => h2 (hg p hp (Nat.dvd_gcd ha h)))

/-- No prime power in the first neighbour can cross this threshold,
including powers of three and the inactive single factor three. -/
theorem i3_first_power {n j u p k : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) (hp : p.Prime) (hd : p ^ k ∣ n - 1) :
    27 * u ^ 2 * (p ^ k) ^ 6 < 4 * n ^ 4 := by
  have h4 := (i3_constraints hj hjn hg).1
  by_cases hk : 3 < p ^ k
  · have hr := digits hj hjn hg hp (by decide : 1 ≤ 2)
      (.inl (Nat.odd_iff.mpr (by omega))) hk hd
    apply i3_first_group hj hjn hg hu ho hd
    generalize h : j % p ^ k = v at hr
    interval_cases v
    · exact Or.inl (Nat.dvd_iff_mod_eq_zero.mpr h)
    have hh : p ^ k ∣ j - j % p ^ k := Nat.dvd_sub_mod j
    rw [h] at hh
    right
    rw [show n - j = (n - 1) - (j - 1) by omega]
    exact Nat.dvd_sub hd hh
  · have hs := Nat.le_of_dvd (by omega : 0 < n) (i3_two_power hj hjn hg)
    have hu2 := Nat.pow_le_pow_left (Nat.le_of_dvd (by omega : 0 < n) hu) 2
    have ht := Nat.pow_le_pow_left (le_of_not_gt hk) 6
    have hB := Nat.pow_le_pow_left hs 2
    have hpos : 0 < n ^ 2 := pow_pos (by omega) _
    linarith only [Nat.mul_le_mul hu2 ht, Nat.mul_le_mul_right (n ^ 2) hB, hpos]

/-- The second neighbour is smooth up to √(2n), and up to √n
when an odd divisor of n exceeds three or the column is even. -/
theorem i3_second_power {n j u p k : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) (hp : p.Prime) (hd : p ^ k ∣ (n - 2) / 2) :
    (p ^ k) ^ 2 < 2 * n ∧ (n ≤ (p ^ k) ^ 2 → (u = 1 ∨ u = 3) ∧ Odd j ∧
      p ^ k ∣ n - j ∧ (p ^ k) ^ 2 * (n - 1) = (n - j) * (n + (n - j) - 2)) := by
  have h4 := (i3_constraints hj hjn hg).1
  have hs := Nat.le_of_dvd (by omega : 0 < n) (i3_two_power hj hjn hg)
  by_cases hk : 3 < p ^ k
  · have hd' := hd.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ n - 2))
    have hodd : Odd (p ^ k) := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega)) hd
    have hr := digits hj hjn hg hp (by decide : 2 ≤ 2) (.inr hodd) hk hd'
    have hor : p ^ k ∣ j - 1 ∨ ∃ J : ℕ, (J = j ∨ J = n - j) ∧ p ^ k ∣ J := by
      have hh : p ^ k ∣ j - j % p ^ k := Nat.dvd_sub_mod j
      generalize h : j % p ^ k = v at hr
      interval_cases v
      · exact .inr ⟨j, .inl rfl, Nat.dvd_iff_mod_eq_zero.mpr h⟩
      · rw [h] at hh; exact .inl hh
      · rw [h] at hh
        right
        refine ⟨n - j, .inr rfl, ?_⟩
        rw [show n - j = (n - 2) - (j - 2) by omega]
        exact Nat.dvd_sub hd' hh
    rcases hor with h | ⟨J, hJ, h⟩
    · have := i3_second_middle hj hjn hg hd' h
      exact ⟨by omega, fun _ => by omega⟩
    obtain ⟨hlo, -, -, he⟩ := i3_second_outer hj hjn hg hu ho hJ hd h
    refine ⟨hlo, fun hh => ?_⟩
    obtain ⟨hu', hj', rfl, ht⟩ := he hh
    exact ⟨hu', hj', h, ht⟩
  · have ht := Nat.pow_le_pow_left (le_of_not_gt hk) 2
    exact ⟨by omega, fun _ => by omega⟩

end Erdos699I3
