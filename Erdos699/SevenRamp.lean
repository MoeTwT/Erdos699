module

public import Erdos699.SlotPeak

/-!
# Position weights for the seventh column

The descending ramp of weights 8−t and 4−s uses the same argument as
the tenth column. The prime 7 itself may be lost to 7! at depth one.
That layer costs at most a fixed factor of 7^8.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Finset

private def block (n k : ℕ) := ∏ s ∈ range 7, (n-s)^(k-s)

private theorem block_pos {n : ℕ} (hn : 7 ≤ n) (k : ℕ) : 0 < block n k :=
  prod_pos (fun s hs => pow_pos (by have := mem_range.mp hs; omega) _)

private theorem eval {n : ℕ} (hn : 7 ≤ n) (k p : ℕ) :
    (block n k).factorization p = ∑ s ∈ range 7, (k-s)*(n-s).factorization p := by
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

private theorem other {n p s t : ℕ} (hp : p.Prime) (hn : 7 ≤ n)
    (ht : t < 7) (hd : top n 7 p ∣ n-t) (hs : s < 7) (hne : s ≠ t) :
    (n-s).factorization p ≤ Nat.log p 6 := by
  let d := (n-s).factorization p
  have hl : d ≤ depth n 7 p :=
    le_sup (f := fun u => (n-u).factorization p) (mem_range.mpr hs)
  apply Nat.le_log_of_pow_le hp.one_lt
  by_contra! hh
  change 6 < p^d at hh
  have a := residue (by omega : s ≤ n) (by omega : s < p^d) (Nat.ordProj_dvd _ _)
  have b := residue (by omega : t ≤ n) (by omega : t < p^d) ((pow_dvd_pow p hl).trans hd)
  exact hne (a.symm.trans b)

private theorem peak_cost {n p t : ℕ} (hp : p.Prime) (hn : 7 ≤ n)
    (ht : t < 7) (hd : top n 7 p ∣ n-t) :
    (block n 8).factorization p ≤ (8-t)*depth n 7 p + 35*Nat.log p 6 := by
  rw [eval hn]
  have he : ∑ s ∈ range 7, (8-s) = 35 := by decide +kernel
  calc
    _ ≤ ∑ s ∈ range 7, ((if s = t then (8-t)*depth n 7 p else 0) +
        (8-s)*Nat.log p 6) := by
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

private theorem term {x s p d : ℕ} (hp : p.Prime) (hx : 7 ≤ x) (hs : s < 7)
    (hd : p^d ∣ x-s) : (4-s)*d ≤ (block x 4).factorization p := by
  rw [eval hx]
  apply le_trans _ (single_le_sum (f := fun u => (4-u)*(x-u).factorization p)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hs))
  exact Nat.mul_le_mul_left _ ((hp.pow_dvd_iff_le_factorization (by omega)).mp hd)

private theorem large {n p j t : ℕ} (hp : p.Prime) (hpi : 7 ≤ p)
    (hij : 7 < j) (hj : j ≤ n/2) (ht : t < 7) (hd : top n 7 p ∣ n-t)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    (block n 8).factorization p ≤ (block j 4).factorization p +
      (block (n-j) 4).factorization p + (7^8 : ℕ).factorization p := by
  have hv := peak_cost hp (by omega) ht hd
  rw [Nat.log_of_lt (by omega : 6 < p), Nat.mul_zero, Nat.add_zero] at hv
  apply hv.trans
  let d := depth n 7 p
  by_cases h0 : d = 0
  · change (8-t)*d ≤ _
    simp [h0]
  have hdp : 0 < d := Nat.pos_of_ne_zero h0
  by_cases hq : 7 < p^d
  swap
  · have hl := Nat.le_self_pow hdp.ne' p
    have hp7 : p = 7 := by omega
    have hd1 : d ≤ 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by rw [pow_one]; omega)
    subst p
    rw [Nat.Prime.factorization_pow hp]
    change (8-t)*d ≤ _
    exact (Nat.mul_le_mul (Nat.sub_le 8 t) hd1).trans (by simp)
  apply le_trans _ (Nat.le_add_right _ _)
  have hr := residue (by omega : t ≤ n) (by omega : t < p^d) hd
  have hp1 : p ∣ n.choose 7 := E699B3.dvd_choose_of_digit hp (by omega) hdp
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
  have h1 := term hp (by omega : 7 ≤ j) (by omega : j%p^d < 7) (Nat.dvd_sub_mod j : p^d ∣ j-j%p^d)
  have h2 := term hp (by omega : 7 ≤ n-j) ((Nat.le_add_left ((n-j)%p^d) (j%p^d)).trans_lt (hs'.trans_lt ht)) (Nat.dvd_sub_mod (n-j) : p^d ∣ n-j-(n-j)%p^d)
  apply le_trans _ (Nat.add_le_add h1 h2)
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private def toll (n : ℕ) (pos : ℕ → ℕ) :=
  7^8 * ∏ p ∈ indices 7, p^((8-pos p)*depth n 7 p + 35*Nat.log p 6)

private theorem sizes {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    block n 8 ≤ block j 4 * block (n-j) 4 * toll n pos := by
  have ha := block_pos (by omega : 7 ≤ n) 8
  have hb := block_pos (by omega : 7 ≤ j) 4
  have hc := block_pos (by omega : 7 ≤ n-j) 4
  have hpr : 0 < ∏ p ∈ indices 7, p^((8-pos p)*depth n 7 p + 35*Nat.log p 6) :=
    prod_pos (fun _ hp => pow_pos (mem_filter.mp hp).2.pos _)
  have hd' : 0 < toll n pos := Nat.mul_pos (by decide) hpr
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.factorization_prime_le_iff_dvd ha.ne' (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul (by positivity : block j 4 * block (n-j) 4 ≠ 0) hd'.ne',
    Nat.factorization_mul hb.ne' hc.ne']
  rw [toll, Nat.factorization_mul (by decide : (7:ℕ)^8 ≠ 0) hpr.ne']
  simp only [Finsupp.add_apply, E699Whole.prime_product_factorization (indices 7)
    (fun _ h => (mem_filter.mp h).2)]
  by_cases h : p ∈ indices 7
  · rw [ite_eq_left h]
    exact (peak_cost hp (by omega) (ht p) (hd p)).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · have hpi : 7 ≤ p := by simpa [indices, hp] using h
    rw [ite_eq_right h, add_zero]
    exact large hp hpi hij hj (ht p) (hd p) hbad

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 10000 in
theorem ramp {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    n^15 ≤ 2^300 * ∏ p ∈ indices 7, top n 7 p ^ (8-pos p) := by
  have h1 : n^35 ≤ 2^35 * block n 8 := by
    rw [show 35 = ∑ s ∈ range 7, (8-s) by decide +kernel, block, ← prod_pow_eq_pow_sum,
      ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have h2 (x : ℕ) (hx : x ≤ n) : block x 4 ≤ n^10 := by
    rw [show 10 = ∑ s ∈ range 7, (4-s) by decide +kernel, ← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun s _ => Nat.pow_le_pow_left (by omega) _)
  have h3 : toll n pos ≤ 2^256 * ∏ p ∈ indices 7, top n 7 p ^ (8-pos p) := by
    unfold toll top
    simp_rw [pow_add, Nat.mul_comm (8-pos _) _, pow_mul]
    rw [prod_mul_distrib, Nat.mul_comm (∏ p ∈ indices 7, (p ^ depth n 7 p) ^ (8-pos p)), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) 20)
  calc
    _ = n^35 := by rw [← pow_add]
    _ ≤ 2^35 * (block j 4 * block (n-j) 4 * toll n pos) :=
      h1.trans (Nat.mul_le_mul_left _ (sizes hij hj ht hd hbad))
    _ ≤ 2^35 * (n^10 * n^10 * (2^256 * ∏ p ∈ indices 7, top n 7 p ^ (8-pos p))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (h2 j (by omega))
        (h2 (n-j) (by omega))) h3)
    _ = (2^35 * 2^256) * (∏ p ∈ indices 7, top n 7 p ^ (8-pos p)) * n^20 := by
      rw [← pow_add n, show (10 : ℕ)+10 = 20 by decide]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide +kernel))

end Erdos699.Seven
