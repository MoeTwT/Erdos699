module

public import Erdos699.SlotPeak

/-!
# The descending ramp for column ten

Use weights 12-t on n-t and 6-s on j-s and n-j-s. A prime at least
ten sees only one numerator position. If it is absent from the second
binomial coefficient, its full power splits into two congruences with
residues adding up to t. At smaller primes we keep the actual position
of the largest power and charge only a constant for the other positions.

This is the weighted ramp method from the Plasma research guide for
Erdős problem 699, with the coefficient and position estimates below.
-/

@[expose] public section
namespace Erdos699.Peaks.Ten
open Slots Finset

private def block (n k : ℕ) := ∏ s ∈ range 10, (n-s)^(k-s)

private theorem block_pos {n : ℕ} (hn : 10 ≤ n) (k : ℕ) : 0 < block n k :=
  prod_pos (fun s hs => pow_pos (by have := mem_range.mp hs; omega) _)

private theorem eval {n : ℕ} (hn : 10 ≤ n) (k p : ℕ) :
    (block n k).factorization p = ∑ s ∈ range 10, (k-s)*(n-s).factorization p := by
  unfold block
  rw [Nat.factorization_prod_apply (fun s hs =>
    pow_ne_zero _ (by have := mem_range.mp hs; omega : n-s ≠ 0))]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

private theorem residue {q n t : ℕ} (ht : t ≤ n) (hq : t < q) (h : q ∣ n-t) :
    n % q = t := by
  have he := Nat.add_mod (n-t) t q
  rw [Nat.sub_add_cancel ht, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt hq] at he
  exact he

private theorem other {n p s t : ℕ} (hp : p.Prime) (hn : 10 ≤ n)
    (ht : t < 10) (hd : top n 10 p ∣ n-t) (hs : s < 10) (hne : s ≠ t) :
    (n-s).factorization p ≤ Nat.log p 9 := by
  let d := (n-s).factorization p
  have hl : d ≤ depth n 10 p :=
    le_sup (f := fun u => (n-u).factorization p) (mem_range.mpr hs)
  apply Nat.le_log_of_pow_le hp.one_lt
  by_contra! hh
  change 9 < p^d at hh
  have a := residue (by omega : s ≤ n) (by omega : s < p^d) (Nat.ordProj_dvd _ _)
  have b := residue (by omega : t ≤ n) (by omega : t < p^d) ((pow_dvd_pow p hl).trans hd)
  exact hne (a.symm.trans b)

private theorem peak_cost {n p t : ℕ} (hp : p.Prime) (hn : 10 ≤ n)
    (ht : t < 10) (hd : top n 10 p ∣ n-t) :
    (block n 12).factorization p ≤ (12-t)*depth n 10 p + 75*Nat.log p 9 := by
  rw [eval hn]
  have he : ∑ s ∈ range 10, (12-s) = 75 := by decide +kernel
  calc
    _ ≤ ∑ s ∈ range 10, ((if s = t then (12-t)*depth n 10 p else 0) +
        (12-s)*Nat.log p 9) := by
      apply sum_le_sum
      intro s hs
      by_cases h : s = t
      · subst s
        rw [ite_eq_left rfl]
        exact (Nat.mul_le_mul_left _ (le_sup (f := fun u => (n-u).factorization p) hs)).trans
          (Nat.le_add_right _ _)
      · rw [ite_eq_right h, zero_add]
        exact Nat.mul_le_mul_left _ (other hp hn ht hd (mem_range.mp hs) h)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, he]; simp [ht]

private theorem term {x s p d : ℕ} (hp : p.Prime) (hx : 10 ≤ x) (hs : s < 10)
    (hd : p^d ∣ x-s) : (6-s)*d ≤ (block x 6).factorization p := by
  rw [eval hx]
  apply le_trans _ (single_le_sum (f := fun u => (6-u)*(x-u).factorization p)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hs))
  exact Nat.mul_le_mul_left _ ((hp.pow_dvd_iff_le_factorization (by omega)).mp hd)

private theorem large {n p j t : ℕ} (hp : p.Prime) (hpi : 10 ≤ p)
    (hij : 10 < j) (hj : j ≤ n/2) (ht : t < 10) (hd : top n 10 p ∣ n-t)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 10 ≤ q ∧ q ∣ Nat.gcd (n.choose 10) (n.choose j)) :
    (block n 12).factorization p ≤ (block j 6).factorization p +
      (block (n-j) 6).factorization p := by
  have hv := peak_cost hp (by omega) ht hd
  rw [Nat.log_of_lt (by omega : 9 < p), Nat.mul_zero, Nat.add_zero] at hv
  apply hv.trans
  let d := depth n 10 p
  by_cases h0 : d = 0
  · change (12-t)*d ≤ _
    simp [h0]
  have hdp : 0 < d := Nat.pos_of_ne_zero h0
  have h10 : 10 < p := lt_of_le_of_ne hpi (by rintro rfl; exact (by decide : ¬Nat.Prime 10) hp)
  have hq : 10 < p^d := h10.trans_le (Nat.le_self_pow hdp.ne' p)
  have hr := residue (by omega : t ≤ n) (by omega : t < p^d) hd
  have hp1 : p ∣ n.choose 10 := E699B3.dvd_choose_of_digit hp (by omega) hdp
    (by rw [hr, Nat.mod_eq_of_lt hq]; exact ht)
  have hs : j % p^d ≤ t := by
    by_contra! h
    have hp2 := E699B3.dvd_choose_of_digit hp (by omega : j ≤ n) hdp (by omega)
    exact hbad ⟨p,hp,hpi,Nat.dvd_gcd hp1 hp2⟩
  have hs' : j%p^d + (n-j)%p^d = t := by
    have he := Nat.add_mod j (n-j) (p^d)
    rw [Nat.add_sub_of_le (by omega : j ≤ n), hr] at he
    by_cases h : j%p^d + (n-j)%p^d < p^d
    · rw [Nat.mod_eq_of_lt h] at he
      exact he.symm
    have hm := Nat.mod_lt (n-j) (by omega : 0 < p^d)
    rw [Nat.mod_eq_sub_mod (by omega : p^d ≤ j%p^d + (n-j)%p^d),
      Nat.mod_eq_of_lt (by omega : j%p^d + (n-j)%p^d - p^d < p^d)] at he
    omega
  have h1 := term hp (by omega : 10 ≤ j) (by omega : j%p^d < 10) (Nat.dvd_sub_mod j : p^d ∣ j-j%p^d)
  have h2 := term hp (by omega : 10 ≤ n-j) ((Nat.le_add_left ((n-j)%p^d) (j%p^d)).trans_lt (hs'.trans_lt ht)) (Nat.dvd_sub_mod (n-j) : p^d ∣ n-j-(n-j)%p^d)
  apply le_trans _ (Nat.add_le_add h1 h2)
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private def toll (n : ℕ) (pos : ℕ → ℕ) :=
  ∏ p ∈ indices 10, p^((12-pos p)*depth n 10 p + 75*Nat.log p 9)

private theorem sizes {n j : ℕ} (hij : 10 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 10) (hd : ∀ p, top n 10 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 10 ≤ q ∧ q ∣ Nat.gcd (n.choose 10) (n.choose j)) :
    block n 12 ≤ block j 6 * block (n-j) 6 * toll n pos := by
  have ha := block_pos (by omega : 10 ≤ n) 12
  have hb := block_pos (by omega : 10 ≤ j) 6
  have hc := block_pos (by omega : 10 ≤ n-j) 6
  have hd' : 0 < toll n pos := prod_pos (fun _ hp => pow_pos (mem_filter.mp hp).2.pos _)
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.factorization_prime_le_iff_dvd ha.ne' (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul (by positivity : block j 6 * block (n-j) 6 ≠ 0) hd'.ne',
    Nat.factorization_mul hb.ne' hc.ne']
  simp only [Finsupp.add_apply, toll, E699Whole.prime_product_factorization (indices 10)
    (fun _ h => (mem_filter.mp h).2)]
  by_cases h : p ∈ indices 10
  · rw [ite_eq_left h]
    exact (peak_cost hp (by omega) (ht p) (hd p)).trans (Nat.le_add_left _ _)
  · have hpi : 10 ≤ p := by simpa [indices, hp] using h
    exact (large hp hpi hij hj (ht p) (hd p) hbad).trans (Nat.le_add_right _ _)

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 10000 in
theorem ramp {n j : ℕ} (hij : 10 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 10) (hd : ∀ p, top n 10 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 10 ≤ q ∧ q ∣ Nat.gcd (n.choose 10) (n.choose j)) :
    n^33 ≤ 2^1000 * ∏ p ∈ indices 10, top n 10 p ^ (12-pos p) := by
  have h1 : n^75 ≤ 2^75 * block n 12 := by
    rw [show 75 = ∑ s ∈ range 10, (12-s) by decide +kernel, block, ← prod_pow_eq_pow_sum,
      ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have h2 (x : ℕ) (hx : x ≤ n) : block x 6 ≤ n^21 := by
    rw [show 21 = ∑ s ∈ range 10, (6-s) by decide +kernel, ← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun s _ => Nat.pow_le_pow_left (by omega) _)
  have h3 : toll n pos ≤ 2^900 * ∏ p ∈ indices 10, top n 10 p ^ (12-pos p) := by
    unfold toll top
    simp_rw [pow_add, Nat.mul_comm (12-pos _) _, pow_mul]
    rw [prod_mul_distrib, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) 42)
  calc
    _ = n^75 := by rw [← pow_add]
    _ ≤ 2^75 * (block j 6 * block (n-j) 6 * toll n pos) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes hij hj ht hd hbad))
    _ ≤ 2^75 * (n^21 * n^21 * (2^900 * ∏ p ∈ indices 10, top n 10 p ^ (12-pos p))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (h2 j (by omega))
        (h2 (n-j) (by omega))) h3)
    _ = (2^75 * 2^900) * (∏ p ∈ indices 10, top n 10 p ^ (12-pos p)) * n^42 := by
      rw [← pow_add n, show (21 : ℕ)+21 = 42 by decide]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide +kernel))

end Erdos699.Peaks.Ten
