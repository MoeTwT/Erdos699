module

public import Erdos699.SevenPairSums
public import Erdos699.SevenConics

/-!
# Three large prime powers in the common divisor

The conic inequality gives a lower bound on the actual gcd. For a
counterexample, this gcd has only three possible prime factors. Every
pair of their primary components is bounded by a Padé certificate.
-/

@[expose] public section
namespace Erdos699.Seven
open Finset Peaks Peaks.Slots

set_option exponentiation.threshold 1000000

private theorem product_le {n p q a b : ℕ} (hn : 1 < n) (ha : a ≤ top n 7 p)
    (hb : b ≤ top n 7 q) (hs : Ten.level n 7 p + Ten.level n 7 q ≤ 3922) :
    (a*b)^2400 ≤ n^3922 := by
  calc
    _ ≤ (top n 7 p * top n 7 q)^2400 := Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) _
    _ ≤ n ^ Ten.level n 7 p * n ^ Ten.level n 7 q := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.le_pow_clog hn _) (Nat.le_pow_clog hn _)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hs

/-- The large lower bound on n absorbs the factor 2^105. -/
theorem scaled_growth {n g : ℕ} (hn : 2^524288 ≤ n)
    (hg : n^23 < 2^105 * g^11) : n^55199 < g^26400 := by
  have h := Nat.pow_lt_pow_left hg (by decide : 2400 ≠ 0)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
  have hf : 2^(105*2400) ≤ n := le_trans (by decide +kernel) hn
  have hc : n * n^55199 < n * g^26400 := by
    rw [← pow_succ']
    exact h.trans_le (Nat.mul_le_mul_right _ hf)
  exact Nat.lt_of_mul_lt_mul_left hc

private theorem primary {n g a b : ℕ} (hn : 2^524288 ≤ n)
    (hg : n^23 < 2^105 * g^11) (he : g = a*b) (hb : b^2400 ≤ n^3922) :
    n^12057 < a^26400 := by
  by_contra! ha
  have hh := scaled_growth hn hg
  have hb' := Nat.pow_le_pow_left hb 11
  rw [← pow_mul, ← pow_mul] at hb'
  rw [he, mul_pow] at hh
  exact (not_le_of_gt hh) ((Nat.mul_le_mul ha hb').trans_eq (pow_add n 12057 (3922*11)).symm)

private theorem split {g : ℕ} (hg : 0 < g)
    (hs : ∀ p : ℕ, p.Prime → p ∣ g → p < 7) :
    g = 2^g.factorization 2 * 3^g.factorization 3 * 5^g.factorization 5 := by
  have hsub : g.primeFactors ⊆ indices 7 := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (hs p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)),Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∏ p ∈ g.primeFactors, p ^ g.factorization p :=
      Nat.prod_primeFactors_pow_factorization hg.ne'
    _ = ∏ p ∈ indices 7, p ^ g.factorization p := by
      apply prod_subset hsub
      intro p hp h
      have nd : ¬ p ∣ g := fun hd => h (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,hg.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd nd, pow_zero]
    _ = _ := by
      rw [show indices 7 = {2,3,5} by decide +kernel]
      simp [mul_assoc]

theorem part_le {n j p : ℕ} (hn : 7 < n) (hp : p.Prime) :
    p^(Nat.gcd (n.choose 7) (n.choose j)).factorization p ≤ top n 7 p := by
  have hc := Nat.choose_pos hn.le
  have hg := Nat.gcd_pos_of_pos_left (n.choose j) hc
  exact Nat.pow_le_pow_right hp.pos ((Nat.factorization_le_factorization_of_dvd_right
    (Nat.gcd_dvd_left _ _) hg.ne' hc.ne').trans (short_valuation hn hp))

/-- A lower bound for each primary component, uniform in the three primes. -/
theorem strong_factors {n j : ℕ} (hn : 2^524288 ≤ n) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    let g := Nat.gcd (n.choose 7) (n.choose j)
    n^12057 < (2^g.factorization 2)^26400 ∧
    n^12057 < (3^g.factorization 3)^26400 ∧
    n^12057 < (5^g.factorization 5)^26400 := by
  let g := Nat.gcd (n.choose 7) (n.choose j)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega : 7 ≤ n))
  have he := split hg (fun p hp hd => lt_of_not_ge (fun h => hbad ⟨p,hp,h,hd⟩))
  have hG := growth (le_trans (by decide +kernel) hn) hij hj
  have hn1 : 1 < n := by omega
  have h2 := part_le (n:=n) (j:=j) (by omega) Nat.prime_two
  have h3 := part_le (n:=n) (j:=j) (by omega) Nat.prime_three
  have h5 := part_le (n:=n) (j:=j) (by omega) (by decide : Nat.Prime 5)
  obtain ⟨h23,h25,h35⟩ := pair_sums hn
  refine ⟨primary hn hG ?_ (product_le hn1 h3 h5 h35),
    primary hn hG ?_ (product_le hn1 h2 h5 h25), primary hn hG ?_ (product_le hn1 h2 h3 h23)⟩
  · exact he.trans (mul_assoc _ _ _)
  · exact he.trans (by unfold g; ac_rfl)
  · exact he.trans (mul_comm _ _)

/-- Each of the three primary components of the gcd exceeds the cube root of n. -/
theorem factors {n j : ℕ} (hn : 2^524288 ≤ n) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    let g := Nat.gcd (n.choose 7) (n.choose j)
    n < (2^g.factorization 2)^3 ∧ n < (3^g.factorization 3)^3 ∧ n < (5^g.factorization 5)^3 := by
  have weaken (a : ℕ) (h : n^12057 < a^26400) : n < a^3 := by
    by_contra! hle
    have hu := Nat.pow_le_pow_left hle 8800
    rw [← pow_mul] at hu
    exact (not_le_of_gt h) (hu.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  obtain ⟨h2,h3,h5⟩ := strong_factors hn hij hj hbad
  exact ⟨weaken _ h2,weaken _ h3,weaken _ h5⟩

private theorem separate {n p q a b : ℕ} (hn : 7 < n) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (ha : a < 7) (hd : top n 7 p ∣ n-a) (he : top n 7 q ∣ n-b)
    (hl : n < top n 7 p * top n 7 q) : a ≠ b := by
  rintro rfl
  have hc : (top n 7 p).Coprime (top n 7 q) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow _ _
  exact (not_le_of_gt hl) ((Nat.le_of_dvd (by omega : 0 < n-a)
    (hc.mul_dvd_of_dvd_of_dvd hd he)).trans (Nat.sub_le n a))

/-- No two of the three peaks occur in the same numerator factor. -/
theorem distinct {n j : ℕ} (hn : 2^524288 ≤ n) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    pos 2 ≠ pos 3 ∧ pos 2 ≠ pos 5 ∧ pos 3 ≠ pos 5 := by
  have h105 : 2^105 ≤ n := le_trans (by decide +kernel) hn
  have hm : n^2 < mass n 7 := by
    by_contra! h
    have hh := mass_growth (by omega) hij hj hbad
    have hu : 2^105 * (mass n 7)^11 ≤ n * (n^2)^11 :=
      Nat.mul_le_mul h105 (Nat.pow_le_pow_left h _)
    rw [← pow_mul, ← pow_succ'] at hu
    exact (not_le_of_gt hh) hu
  have hm' : n*n < top n 7 2 * top n 7 3 * top n 7 5 := by
    rw [mass, show indices 7 = {2,3,5} by decide +kernel] at hm
    simpa [sq, mul_assoc] using hm
  have hu (p : ℕ) : top n 7 p ≤ n :=
    (Nat.le_of_dvd (by have := ht p; omega : 0 < n-pos p) (hd p)).trans (Nat.sub_le _ _)
  have h23 : n < top n 7 2 * top n 7 3 := lt_of_not_ge fun h =>
    (not_le_of_gt hm') (Nat.mul_le_mul h (hu 5))
  have h25 : n < top n 7 2 * top n 7 5 := lt_of_not_ge fun h =>
    (not_le_of_gt hm') (by simpa [mul_right_comm] using Nat.mul_le_mul h (hu 3))
  have h35 : n < top n 7 3 * top n 7 5 := lt_of_not_ge fun h =>
    (not_le_of_gt hm') (by simpa [mul_assoc] using Nat.mul_le_mul (hu 2) h)
  have hs := @separate n
  exact ⟨hs (by omega) Nat.prime_two Nat.prime_three (by decide) (ht 2) (hd 2) (hd 3) h23,
    hs (by omega) Nat.prime_two (by decide) (by decide) (ht 2) (hd 2) (hd 5) h25,
    hs (by omega) Nat.prime_three (by decide) (by decide) (ht 3) (hd 3) (hd 5) h35⟩

end Erdos699.Seven
