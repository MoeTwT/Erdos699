/-
Adapted from @goldjoshua81-dev et al., Open Math Agents, Apache-2.0.
https://github.com/lefttosolve2/open-math-agents/blob/b94a8971a5434f521fdcedac635795a4a26832a1/reductions/Erdos699.erdos_699.R3.lean
Adapted for Lean 4.36.0. Selected unconditional lemmas.
-/
module

public import Mathlib

@[expose] public section

/-! ### from B3Lem.lean -/
section
/-! Erdős 699, band j ≤ 3i: shared lemmas.
Copied (with credit) from the R3 development: binomial lemmas from Erdos699.erdos_699.R1
(@marcusbuffett, Paul Lee), six_step/prime_bound and the midpoint inequality from @witeg4,
window lemma idea from MaxDKaos (erdosproblems.com forum). -/

namespace E699B3


/-- For `j ≤ n`: `j(j-1)⋯(j-i+1) · n^i ≤ n(n-1)⋯(n-i+1) · j^i`. -/
theorem descFactorial_mul_pow_le {j n : ℕ} (hjn : j ≤ n) :
    ∀ i : ℕ, j.descFactorial i * n ^ i ≤ n.descFactorial i * j ^ i
  | 0 => by simp
  | i + 1 => by
    have ih := descFactorial_mul_pow_le hjn i
    have key : (j - i) * n ≤ (n - i) * j := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n j]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i hjn) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (j - i) * j.descFactorial i * (n ^ i * n)
        = ((j - i) * n) * (j.descFactorial i * n ^ i) := by ring
      _ ≤ ((n - i) * j) * (n.descFactorial i * j ^ i) := Nat.mul_le_mul key ih
      _ = (n - i) * n.descFactorial i * (j ^ i * j) := by ring

/-- For `j ≤ n`: `C(j, i) · n^i ≤ C(n, i) · j^i`, i.e. `C(n, i) / C(j, i) ≥ (n / j)^i`. -/
theorem choose_mul_pow_le {i j n : ℕ} (hjn : j ≤ n) :
    j.choose i * n ^ i ≤ n.choose i * j ^ i := by
  have h := descFactorial_mul_pow_le hjn i
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_assoc, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos i)

/-- The identity `C(n, j) C(j, i) = C(n, i) C(n - i, j - i)` gives
`C(n, i) ∣ gcd(C(n, i), C(n, j)) · C(j, i)` (Erdős and Szekeres). -/
theorem choose_dvd_gcd_mul {n i j : ℕ} (hij : i ≤ j) :
    n.choose i ∣ Nat.gcd (n.choose i) (n.choose j) * j.choose i := by
  rw [← Nat.gcd_mul_right]
  refine Nat.dvd_gcd (Nat.dvd_mul_right _ _) ?_
  rw [Nat.choose_mul (n := n) hij]
  exact Nat.dvd_mul_right _ _

/-- A divisor `g` of `C(n, i)`, with `i ≤ n`, is at most `n ^ ω(g)`, because
`p ^ v_p(C(n, i)) ≤ n` for every prime `p` (Kummer). -/
theorem le_pow_card_of_dvd_choose {g n i : ℕ} (hn : n ≠ 0) (hg : g ≠ 0) (hin : i ≤ n)
    (hdvd : g ∣ n.choose i) : g ≤ n ^ g.primeFactors.card := by
  have hc : n.choose i ≠ 0 := (Nat.choose_pos hin).ne'
  calc g = g.factorization.prod (fun p k => p ^ k) := (Nat.prod_factorization_pow_eq_self hg).symm
    _ = ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
    _ ≤ ∏ _p ∈ g.primeFactors, n := by
        refine Finset.prod_le_prod (fun p hp => ?_)
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        calc p ^ g.factorization p ≤ p ^ (n.choose i).factorization p :=
              Nat.pow_le_pow_right hp'.pos ((Nat.factorization_le_iff_dvd hg hc).2 hdvd p)
          _ ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp'.pos Nat.factorization_choose_le_log
          _ ≤ n := Nat.pow_log_le_self p hn
    _ = n ^ g.primeFactors.card := Finset.prod_const n

/-- A set of primes below `i` has at most `i / 2` elements: `p ↦ (p - 1) / 2` is injective on
primes and maps those below `i` into `[0, i / 2)`. -/
theorem two_mul_card_le {s : Finset ℕ} {i : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p < i) :
    2 * s.card ≤ i := by
  have h : s.card ≤ (Finset.range (i / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - 1) / 2) ?_ ?_
    · intro p hp
      have hp' : p ∈ s := by simpa using hp
      obtain ⟨hpp, hpi⟩ := hs p hp'
      have := hpp.two_le
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro p hp q hq hpq
      have hp' : p ∈ s := by simpa using hp
      have hq' : q ∈ s := by simpa using hq
      obtain ⟨hpp, -⟩ := hs p hp'
      obtain ⟨hqp, -⟩ := hs q hq'
      have h2p := hpp.two_le
      have h2q := hqp.two_le
      have hop := hpp.eq_two_or_odd
      have hoq := hqp.eq_two_or_odd
      simp only at hpq
      omega
  simp only [Finset.card_range] at h
  omega


theorem dvd_choose_of_digit {n k p e : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (he : 0 < e) (hw : n % p ^ e < k % p ^ e) : p ∣ n.choose k := by
  have hc : p ^ e ≤ k % p ^ e + (n-k) % p ^ e := by
    by_contra! h
    have hr := Nat.add_mod k (n-k) (p ^ e)
    rw [Nat.add_sub_of_le hk, Nat.mod_eq_of_lt h] at hr
    exact (Nat.not_le_of_lt hw) (hr ▸ Nat.le_add_right _ _)
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hp hk (b := max e (Nat.log p n) + 1) (by omega)]
  apply Nat.ne_of_gt
  apply Finset.card_pos.mpr
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he, by omega⟩, hc⟩⟩


lemma six_step (m : ℕ) : Nat.primeCounting' (6*(m+1)+5) ≤ Nat.primeCounting' (6*m+5)+2 := by
  let a := 6*m+5
  have no (v p : ℕ) (hp : 1 < p) (hlt : p < v) (hd : p ∣ v) : ¬v.Prime := by
    intro hv
    rcases (Nat.dvd_prime hv).mp hd with h|h <;> omega
  have h1 : ¬Nat.Prime (a+1) := no _ 2 (by omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
  have h3 : ¬Nat.Prime (a+3) := no _ 2 (by omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
  have h4 : ¬Nat.Prime (a+4) := no _ 3 (by omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
  have h5 : ¬Nat.Prime (a+5) := no _ 2 (by omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
  change Nat.count Nat.Prime (6*(m+1)+5) ≤ Nat.count Nat.Prime a + 2
  rw [show 6*(m+1)+5=a+6 by dsimp [a]; omega]
  iterate 6 rw [Nat.count_succ]
  split_ifs <;> omega

theorem prime_bound {i : ℕ} (hi : 33 ≤ i) : 3*Nat.primeCounting' i ≤ i := by
  have base (m : ℕ) : Nat.primeCounting' (6*(m+6)+5) ≤ 2*(m+6) := by
    induction m with
    | zero => decide
    | succ m ih =>
      have h := six_step (m+6)
      rw [show m+6+1=m+1+6 by omega] at h
      omega
  by_cases hm : 36 ≤ i
  · have h := base (i/6-6)
    rw [Nat.sub_add_cancel (by omega : 6 ≤ i/6)] at h
    have h' := Nat.monotone_primeCounting' (show i ≤ 6*(i/6)+5 by omega)
    omega
  · interval_cases i <;> decide



/-- Counting: a counterexample forces `n^i ≤ n^c · j^i` for some `c` with `2c ≤ i` and
`c ≤ π'(i)` (c = number of prime factors of the gcd, all below `i`). -/
theorem counting {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    ∃ c : ℕ, 2 * c ≤ i ∧ c ≤ Nat.primeCounting' i ∧ n ^ i ≤ n ^ c * j ^ i := by
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hin : i ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hA : 0 < n.choose i := Nat.choose_pos hin
  have hB : 0 < j.choose i := Nat.choose_pos hij.le
  set g := Nat.gcd (n.choose i) (n.choose j) with hg_def
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ hA).ne'
  have h1 : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hg0) hB) (choose_dvd_gcd_mul hij.le)
  have h3 : g ≤ n ^ g.primeFactors.card :=
    le_pow_card_of_dvd_choose hn0 hg0 hin (Nat.gcd_dvd_left _ _)
  have hlt : ∀ p ∈ g.primeFactors, p.Prime ∧ p < i := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    by_contra hpi
    exact hcon p (Nat.prime_of_mem_primeFactors hp) (not_lt.1 hpi)
      (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨g.primeFactors.card, two_mul_card_le hlt, ?_, ?_⟩
  · rw [← Nat.primesBelow_card_eq_primeCounting']
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpp, hpi⟩ := hlt p hp
    exact Nat.mem_primesBelow.mpr ⟨hpi, hpp⟩
  · have h2 := choose_mul_pow_le (i := i) hjn'
    have h4 : j.choose i * n ^ i ≤ j.choose i * (n ^ g.primeFactors.card * j ^ i) :=
      calc j.choose i * n ^ i ≤ n.choose i * j ^ i := h2
        _ ≤ g * j.choose i * j ^ i := Nat.mul_le_mul_right _ h1
        _ ≤ n ^ g.primeFactors.card * j.choose i * j ^ i :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
        _ = j.choose i * (n ^ g.primeFactors.card * j ^ i) := by ring
    exact Nat.le_of_mul_le_mul_left h4 hB

theorem sq_bound {n i j c : ℕ} (hn : 0 < n) (hi : 1 ≤ i) (hc : 2 * c ≤ i)
    (h : n ^ i ≤ n ^ c * j ^ i) : n ≤ j ^ 2 := by
  have h6 : n ^ i * n ^ i ≤ n ^ i * (j ^ 2) ^ i :=
    calc n ^ i * n ^ i ≤ (n ^ c * j ^ i) * (n ^ c * j ^ i) := Nat.mul_le_mul h h
      _ = n ^ (2 * c) * (j ^ 2) ^ i := by ring
      _ ≤ n ^ i * (j ^ 2) ^ i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn hc)
  have h7 : n ^ i ≤ (j ^ 2) ^ i := Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos hn)
  exact (Nat.pow_le_pow_iff_left (by omega)).1 h7

theorem cube_bound {n i j c : ℕ} (hn : 0 < n) (hi : 1 ≤ i) (hc : 3 * c ≤ i)
    (h : n ^ i ≤ n ^ c * j ^ i) : n ^ 2 ≤ j ^ 3 := by
  have h6 : n ^ i * (n ^ 2) ^ i ≤ n ^ i * (j ^ 3) ^ i :=
    calc n ^ i * (n ^ 2) ^ i = n ^ i * n ^ i * n ^ i := by ring
      _ ≤ (n ^ c * j ^ i) * (n ^ c * j ^ i) * (n ^ c * j ^ i) :=
          Nat.mul_le_mul (Nat.mul_le_mul h h) h
      _ = n ^ (3 * c) * (j ^ 3) ^ i := by ring
      _ ≤ n ^ i * (j ^ 3) ^ i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn hc)
  have h7 : (n ^ 2) ^ i ≤ (j ^ 3) ^ i := Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos hn)
  exact (Nat.pow_le_pow_iff_left (by omega)).1 h7

/-- Window lemma: a prime in `(n - i, n]` divides both coefficients. -/
theorem window {n i j q : ℕ} (_hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hq : q.Prime)
    (hqn : q ≤ n) (hwin : n < q + i) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hjq : j < q := by omega
  have hnq : n % q = n - q := by
    rw [Nat.mod_eq_sub_mod hqn, Nat.mod_eq_of_lt (by omega)]
  refine ⟨q, hq, by omega, Nat.dvd_gcd ?_ ?_⟩
  · refine dvd_choose_of_digit (e := 1) hq (by omega) one_pos ?_
    rw [pow_one, hnq, Nat.mod_eq_of_lt (by omega)]; omega
  · refine dvd_choose_of_digit (e := 1) hq (by omega) one_pos ?_
    rw [pow_one, hnq, Nat.mod_eq_of_lt hjq]; omega

/-! ### A wheel-30 prime count: `7 π'(x) ≤ 2 x` for `x ≥ 300` -/

theorem not_prime_of_dvd {v p : ℕ} (hp : 1 < p) (hlt : p < v) (hd : p ∣ v) : ¬ v.Prime := by
  intro hv
  rcases (Nat.dvd_prime hv).mp hd with h | h <;> omega

theorem thirty_block (m : ℕ) :
    Nat.count (fun k => (30 * (m + 1) + k).Prime) 30 ≤ 8 := by
  rw [Nat.count_eq_card_filter_range]
  calc ((Finset.range 30).filter (fun k => (30 * (m + 1) + k).Prime)).card
      ≤ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨hk30, hp⟩ := hk
        interval_cases k <;> first
          | exact absurd hp (not_prime_of_dvd (p := 2) (by norm_num) (by omega) (by omega))
          | exact absurd hp (not_prime_of_dvd (p := 3) (by norm_num) (by omega) (by omega))
          | exact absurd hp (not_prime_of_dvd (p := 5) (by norm_num) (by omega) (by omega))
          | simp
    _ = 8 := by decide

theorem thirty_step (m : ℕ) :
    Nat.primeCounting' (30 * (m + 1) + 30) ≤ Nat.primeCounting' (30 * (m + 1)) + 8 := by
  unfold Nat.primeCounting'
  rw [Nat.count_add]
  have := thirty_block m
  omega

set_option maxRecDepth 100000 in
theorem pc300 : Nat.primeCounting' 300 = 62 := by decide +kernel

theorem prime_bound27 {x : ℕ} (hx : 300 ≤ x) : 7 * Nat.primeCounting' x ≤ 2 * x := by
  have base : ∀ m : ℕ, Nat.primeCounting' (30 * (m + 10)) ≤ 8 * (m + 10) - 18 := by
    intro m
    induction m with
    | zero => rw [pc300]
    | succ m ih =>
      have h := thirty_step (m + 9)
      rw [show 30 * (m + 9 + 1) + 30 = 30 * (m + 1 + 10) by ring,
        show 30 * (m + 9 + 1) = 30 * (m + 10) by ring] at h
      omega
  have h := base (x / 30 + 1 - 10)
  rw [show x / 30 + 1 - 10 + 10 = x / 30 + 1 by omega] at h
  have h' := Nat.monotone_primeCounting' (show x ≤ 30 * (x / 30 + 1) by omega)
  omega

theorem prime_bound27' {x : ℕ} (hx : 217 ≤ x) : 7 * Nat.primeCounting' x ≤ 2 * x := by
  by_cases h : 300 ≤ x
  · exact prime_bound27 h
  · have := Nat.monotone_primeCounting' (show x ≤ 300 by omega)
    rw [pc300] at this
    omega

end E699B3
end
