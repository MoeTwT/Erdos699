module

public import Erdos699.EdgePowers
public import Erdos699.PowerSieve

/-!
# The index factor in a peak bound

The first v_p(i) possible carries in column i are absent. This makes
i times the binomial coefficient divide the lcm of the numerator window.
For a common divisor with restricted prime support we can keep any part
of i supported on the same allowed set.

The short-interval sieve for columns 28, 31 and 34 also bounds arbitrary
weighted peak products. One exceptional base costs at most the largest
weight. The last application uses the asymmetric Padé bounds instead.
-/

@[expose] public section
namespace Erdos699.Peaks.PeakDivisor
open Finset Slots PowerSieve

set_option exponentiation.threshold 1000000
set_option maxHeartbeats 2500000

/-- Kummer's carries start strictly above the order of the index. -/
theorem index_order {n i p : ℕ} (hi : 0 < i) (hn : i ≤ n) (hp : p.Prime) :
    (i * n.choose i).factorization p ≤ depth n i p := by
  have hdepth : i.factorization p ≤ depth n i p := by
    let q := p ^ i.factorization p
    have hq : q ≤ i := Nat.le_of_dvd hi (Nat.ordProj_dvd _ _)
    have ht := (Nat.mod_lt n (show 0 < q from pow_pos hp.pos _)).trans_le hq
    have he := (hp.pow_dvd_iff_le_factorization (by omega : n-n%q ≠ 0)).mp
      (show q ∣ n-n%q from Nat.dvd_sub_mod n)
    exact he.trans (le_sup (f := fun t => (n-t).factorization p) (mem_range.mpr ht))
  rw [Nat.factorization_mul hi.ne' (Nat.choose_ne_zero hn), add_apply,
    Nat.factorization_choose hp hn (show Nat.log p n < Nat.log p n+1 by omega)]
  have hs : (Ico 1 (Nat.log p n+1) |>.filter (fun d => p^d ≤ i%p^d + (n-i)%p^d)) ⊆
      Ico (i.factorization p+1) (depth n i p+1) := by
    intro d hd
    obtain ⟨hm,hc⟩ := mem_filter.mp hd
    have hd' := (mem_Ico.mp hm).1
    have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by omega)
    have hl := Nat.mod_lt (n-i) (show 0 < p^d by omega)
    have lo : i.factorization p < d := by
      by_contra! hd
      rw [Nat.mod_eq_zero_of_dvd ((hp.pow_dvd_iff_le_factorization hi.ne').mpr hd)] at hc
      omega
    have hr := E699Whole.carry_residue hn hq hc
    have ht : n % p^d < i := by have := Nat.mod_le i (p^d); omega
    have he := (hp.pow_dvd_iff_le_factorization (by omega : n-n%p^d ≠ 0)).mp
      (show p^d ∣ n-n%p^d from Nat.dvd_sub_mod n)
    exact mem_Ico.mpr ⟨lo, Nat.lt_succ_of_le (he.trans
      (le_sup (f := fun u => (n-u).factorization p) (mem_range.mpr ht)))⟩
  have h := card_le_card hs
  rw [Nat.card_Ico] at h
  omega

/-- Retain the part of the index supported on primes strictly below it. -/
theorem dvd_mass {n i j d : ℕ} (hi : 0 < i) (hn : i ≤ n) (hd : d ∣ i)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → p < i)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    d * Nat.gcd (n.choose i) (n.choose j) ∣ mass n i := by
  let g := Nat.gcd (n.choose i) (n.choose j)
  have hg : 0 < d*g := Nat.mul_pos (Nat.pos_of_dvd_of_pos hd hi)
    (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hn))
  apply (Nat.factorization_prime_le_iff_dvd hg.ne' (mass_pos n i).ne').mp
  intro p hp
  by_cases h : p ∣ d*g
  · have hpi : p < i := (hp.dvd_mul.mp h).elim (hs p hp)
      (fun he => lt_of_not_ge (fun hle => hbad ⟨p,hp,hle,he⟩))
    have h1 := Nat.factorization_le_factorization_of_dvd_right
      (mul_dvd_mul hd (Nat.gcd_dvd_left (n.choose i) (n.choose j))) hg.ne'
      (Nat.mul_pos hi (Nat.choose_pos hn)).ne' (a := p)
    have h2 : top n i p ∣ mass n i := top_dvd_mass (mem_filter.mpr ⟨mem_range.mpr hpi,hp⟩)
    exact h1.trans ((index_order hi hn hp).trans
      ((hp.pow_dvd_iff_le_factorization (mass_pos n i).ne').mp h2))
  · exact (Nat.factorization_eq_zero_of_not_dvd h).le.trans (Nat.zero_le _)

private theorem small_cofactor {n p : ℕ} (hn : 8192 ≤ n) (hp : p ∈ bases)
    (h : n < 7*peak n p) :
    ∃ u a : ℕ, 1 ≤ u ∧ u ≤ 6 ∧ ¬p ∣ u ∧ u*p^a ≤ n ∧ n ≤ u*p^a + 33 := by
  have hp' := (show ∀ r ∈ bases, Nat.Prime r by decide) p hp
  obtain ⟨t,ht,hd⟩ := witness n p
  let x := n-t
  have hx : x ≠ 0 := by unfold x; omega
  let u := x / p ^ x.factorization p
  have he : u * p ^ x.factorization p = x := by
    rw [Nat.mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self x p
  have hl : peak n p ≤ p ^ x.factorization p :=
    Nat.pow_le_pow_right hp'.pos ((hp'.pow_dvd_iff_le_factorization hx).mp hd)
  have hu : u ≤ 6 := by
    by_contra! ha
    have := Nat.mul_le_mul ha hl
    rw [he] at this
    unfold x at this
    omega
  refine ⟨u,x.factorization p,Nat.ordCompl_pos p hx,hu,Nat.not_dvd_ordCompl hp' hx,?_⟩
  rw [he]
  unfold x
  omega

/-- A single possible exception works simultaneously for all six bases. -/
theorem except_one {n : ℕ} (hn : 8192 ≤ n) :
    ∃ q ∈ bases, ∀ p ∈ bases, p ≠ q → 7 * peak n p ≤ n := by
  by_cases h : ∃ q ∈ bases, n < 7 * peak n q
  · obtain ⟨q,hq,h⟩ := h
    obtain ⟨v,b,hv,hv6,hqv,hy,hy'⟩ := small_cofactor hn hq h
    refine ⟨q,hq,?_⟩
    intro p hp hne
    by_contra! he
    obtain ⟨u,a,hu,hu6,hpu,hx,hx'⟩ := small_cofactor hn hp he
    exact hne (exclusive (a:=a) (b:=b) hp hq hu hu6 hv hv6 hpu hqv
      (by omega) (by omega) (by omega) (by omega))
  exact ⟨2,by decide,fun p hp _ => le_of_not_gt (fun he => h ⟨p,hp,he⟩)⟩

/-- Weighted form of the critical-column saving, including the empty set. -/
theorem weighted {n : ℕ} (hn : 8192 ≤ n) (S : Finset ℕ) (hs : ∀ p ∈ S, p ∈ bases)
    (w : ℕ → ℕ) :
    7 ^ ((∑ p ∈ S, w p) - S.sup w) * (∏ p ∈ S, peak n p ^ w p) ≤ n ^ (∑ p ∈ S, w p) := by
  obtain ⟨q,_,hq⟩ := except_one hn
  let z (p : ℕ) := if p = q then 0 else w p
  have hz : (∑ p ∈ S, w p) - S.sup w ≤ ∑ p ∈ S, z p := by
    have he : (∑ p ∈ S, w p) = (∑ p ∈ S, z p) + ∑ p ∈ S, if p = q then w p else 0 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      by_cases h : p = q <;> simp [z,h]
    rw [sum_ite_eq'] at he
    by_cases h : q ∈ S
    · rw [ite_eq_left h] at he
      have := le_sup (f:=w) h
      omega
    · rw [ite_eq_right h] at he
      omega
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 7) hz)).trans
  rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_le_prod
  intro p hp
  by_cases h : p = q
  · rw [show z p = 0 by simp [z,h], pow_zero, one_mul]
    exact Nat.pow_le_pow_left (peak_le (by omega : 34 ≤ n) p) _
  · rw [show z p = w p by simp [z,h], ← mul_pow]
    exact Nat.pow_le_pow_left (hq p (hs p hp) h) _

/-- Upper bound for a failure, usable with any available peak estimate. -/
theorem scaled_total {n i j d : ℕ} (hi : 0 < i) (hu : i ≤ 34) (hn : i ≤ n)
    (hd : d ∣ i) (hs : ∀ p : ℕ, p.Prime → p ∣ d → p < i)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    d * Nat.gcd (n.choose i) (n.choose j) ≤ total n i :=
  (Nat.le_of_dvd (mass_pos n i) (dvd_mass hi hn hd hs hbad)).trans
    (prod_le_prod fun _ hp => top_le hu (mem_filter.mp hp).2.pos)

/-- For a prime index the index itself is outside the permitted support. -/
def factor (i : ℕ) := if i.Prime then 1 else i

private theorem supported {i : ℕ} (hi : 0 < i) :
    factor i ∣ i ∧ ∀ p : ℕ, p.Prime → p ∣ factor i → p < i := by
  unfold factor
  split
  · exact ⟨one_dvd _,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  · rename_i h
    refine ⟨dvd_refl _,fun p hp hd => (Nat.le_of_dvd hi hd).lt_of_ne ?_⟩
    rintro rfl
    contradiction

/-- The coefficients multiplying the gcd are 1, 28, 7, 294 and 2744
for the five open indices 3, 4, 5, 6 and 8, respectively. -/
theorem small_indices {n i j : ℕ} (hi : 0 < i) (hu : i ≤ 8) (hn : 8192 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    7 ^ ((indices i).card - 1) * (factor i * Nat.gcd (n.choose i) (n.choose j)) ≤
      n ^ (indices i).card := by
  have hs (p : ℕ) (hp : p ∈ indices i) : p ∈ bases :=
    (show ∀ r ∈ indices 8, r ∈ bases by decide +kernel) p
      (mem_filter.mpr ⟨range_mono hu (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have h := weighted hn (indices i) hs (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one, pow_one] at h
  have hsup : (indices i).sup (fun _ => (1 : ℕ)) ≤ 1 := Finset.sup_le fun _ _ => le_rfl
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7)
    (Nat.sub_le_sub_left hsup _)) (scaled_total hi (by omega) (by omega)
      (supported hi).1 (supported hi).2 hbad)).trans h

/-- Keep both the index factor and the exact exponent in the quartic
edge argument. The hypothesis on the row is the same as in Edge.four. -/
theorem quartic {n j : ℕ} (hij : 4 < j) (hj : j ≤ n/2) (hn : 2^1024 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    4^120 * n^269 ≤ j^480 := by
  let g := Nat.gcd (n.choose 4) (n.choose j)
  have hn' : 34 ≤ n := le_trans (by decide +kernel) hn
  have hG : 4*g ≤ total n 4 :=
    scaled_total (by decide) (by decide) (by omega) (dvd_refl 4)
      (by simpa only [show factor 4 = 4 by decide] using (supported (by decide : 0 < 4)).2) hbad
  have hg : (4*g)^1200 ≤ n^2110 := by
    apply (Nat.pow_le_pow_left hG _).trans
    rcases lt_or_ge n (2^32768) with hu | hu
    · have ht := EdgeCRT.middle (i:=4) (j:=4) (d:=1) (c:=0) (ps:=[2,3])
        le_rfl (by decide +kernel) hn' hn hu
      rw [show 3*(indices 4).card - 1 = 5 by decide +kernel, pow_zero, one_mul] at ht
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 5*400 ≤ 2110))
      rw [show 1200 = 3*400 by decide, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left ht _
    exact EdgeLow.tail4 (.inl rfl) hu
  have hB := Nat.choose_pos hij.le
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega : 4 ≤ n))
  have hv : n.choose 4 ≤ g * j.choose 4 :=
    Nat.le_of_dvd (Nat.mul_pos hgp hB) (choose_dvd_gcd_mul hij.le)
  have hx : 4*n^4 ≤ 4*g*j^4 := by
    apply Nat.le_of_mul_le_mul_left _ hB
    rw [mul_left_comm, mul_assoc 4]
    exact (Nat.mul_le_mul_left 4 (choose_mul_pow_le (i:=4) (show j ≤ n by omega))).trans
      ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hv)).trans_eq (by ac_rfl))
  have hy := Nat.pow_le_pow_left hx 1200
  rw [mul_pow, mul_pow (4*g), ← pow_mul, ← pow_mul] at hy
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < n) (n:=2110))
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_left_comm, ← pow_add]
  exact hy.trans (Nat.mul_le_mul_right _ hg)

end Erdos699.Peaks.PeakDivisor
