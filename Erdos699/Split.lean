module

public import Erdos699.Target

/-!
# A bound independent of the second index

Put k + l = i with k ≤ l, and let X = C(j,k) C(n-j,l). If the conjecture
fails, the part of C(n,i) C(n,k) supported on primes greater than i divides X.
On the other hand X ≤ C(n,i) by Vandermonde. Each small prime contributes
at most n to each coefficient. Cancelling C(n,i) leaves C(n,k) ≤ n^(2π(i)).
-/

@[expose] public section
namespace Erdos699
open Finset

private lemma block_of_dvd {p n k : ℕ} (hp : p.Prime) (hd : p ∣ n.choose k) :
    ∃ a < k, p ∣ n - a := by
  have hd' : p ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hd _
  clear hd
  induction k with
  | zero => simp [hp.not_dvd_one] at hd'
  | succ k ih =>
    rw [Nat.descFactorial_succ] at hd'
    rcases hp.dvd_mul.mp hd' with h | h
    · exact ⟨k, Nat.lt_succ_self _, h⟩
    · obtain ⟨a, ha, hd⟩ := ih h
      exact ⟨a, by omega, hd⟩

private lemma blocks_disjoint {p n i k : ℕ} (hp : p.Prime) (hip : i < p)
    (hin : i ≤ n) (hk : k ≤ i) (hd : p ∣ n.choose k) :
    ¬p ∣ (n - k).choose (i - k) := by
  intro hd'
  obtain ⟨a, ha, h₁⟩ := block_of_dvd hp hd
  obtain ⟨b, hb, h₂⟩ := block_of_dvd hp hd'
  have h := Nat.le_of_dvd (show 0 < (n - a) - (n - k - b) by omega)
    (Nat.dvd_sub h₁ h₂)
  omega

private lemma transfer {p n j k : ℕ} (hj : j ≤ n) (hk : k ≤ j)
    (hnd : ¬p ∣ n.choose j) :
    (n.choose k).factorization p ≤ (j.choose k).factorization p := by
  have hd : n.choose k ∣ n.choose j * j.choose k := by
    rw [Nat.choose_mul hk]
    exact dvd_mul_right _ _
  have h := (Nat.factorization_le_iff_dvd (Nat.choose_ne_zero (hk.trans hj))
    (mul_ne_zero (Nat.choose_ne_zero hj) (Nat.choose_ne_zero hk))).2 hd p
  rwa [Nat.factorization_mul (Nat.choose_ne_zero hj) (Nat.choose_ne_zero hk),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at h

private lemma split_dvd {n i j k : ℕ} (hij : i ≤ j) (hj : j ≤ n - i) (hk : k ≤ i) :
    n.choose i ∣ n.choose j * (j.choose k * (n - j).choose (i - k)) := by
  have hkj : k ≤ j := by omega
  have hl : i - k ≤ n - j := by omega
  have he : (n - k).choose (j - k) = (n - k).choose (n - j) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [← mul_assoc, Nat.choose_mul hkj, he, mul_assoc, Nat.choose_mul hl,
    ← mul_assoc, ← Nat.choose_mul hk]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma valuation_split {p n i j k : ℕ} (hp : p.Prime) (hip : i < p)
    (hij : i < j) (hj : j ≤ n / 2) (hk : k ≤ i - k) (hki : k ≤ i)
    (hbad : ¬p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (n.choose i * n.choose k).factorization p ≤
      (j.choose k * (n - j).choose (i - k)).factorization p := by
  have hin : i ≤ n := by omega
  have hjn : j ≤ n := by omega
  have hkj : k ≤ j := by omega
  have hkn : k ≤ n := by omega
  have hln : i - k ≤ n - j := by omega
  have hi0 := Nat.choose_ne_zero hin
  have hk0 := Nat.choose_ne_zero hkn
  have hX := mul_ne_zero (Nat.choose_ne_zero hkj) (Nat.choose_ne_zero hln)
  rw [Nat.factorization_mul hi0 hk0, Finsupp.add_apply]
  by_cases hpk : p ∣ n.choose k
  · have hpi : p ∣ n.choose i := by
      have hd : p ∣ n.choose i * i.choose k := by
        rw [Nat.choose_mul hki]
        exact dvd_mul_of_dvd_left hpk _
      exact (hp.dvd_mul.mp hd).resolve_right
        (hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt hip hki))
    have hnj : ¬p ∣ n.choose j := fun hd => hbad (Nat.dvd_gcd hpi hd)
    have hx := transfer hjn hkj hnj
    have hy := transfer (Nat.sub_le n j) hln
      (show ¬p ∣ n.choose (n - j) by rwa [Nat.choose_symm hjn])
    have hv : (n.choose i).factorization p ≤ (n.choose k).factorization p := by
      have hd : n.choose i ∣ n.choose k * (n - k).choose (i - k) := by
        rw [← Nat.choose_mul hki]
        exact dvd_mul_right _ _
      have hb := Nat.choose_ne_zero (show i - k ≤ n - k by omega)
      have hh := (Nat.factorization_le_iff_dvd hi0 (mul_ne_zero hk0 hb)).2 hd p
      rwa [Nat.factorization_mul hk0 hb, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (blocks_disjoint hp hip hin hki hpk),
        add_zero] at hh
    have hkl : (n.choose k).factorization p ≤ (n.choose (i - k)).factorization p := by
      have hd : n.choose k ∣ n.choose (i - k) * (i - k).choose k := by
        rw [Nat.choose_mul hk]
        exact dvd_mul_right _ _
      have hlu := Nat.choose_ne_zero (show i - k ≤ n by omega)
      have hku := Nat.choose_ne_zero hk
      have hh := (Nat.factorization_le_iff_dvd hk0 (mul_ne_zero hlu hku)).2 hd p
      have hu := hp.coprime_iff_not_dvd.mp
        (hp.coprime_choose_of_lt (show i - k < p by omega) hk)
      rwa [Nat.factorization_mul hlu hku, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hu, add_zero] at hh
    rw [Nat.factorization_mul (Nat.choose_ne_zero hkj) (Nat.choose_ne_zero hln),
      Finsupp.add_apply]
    exact Nat.add_le_add (hv.trans hx) (hkl.trans hy)
  · rw [Nat.factorization_eq_zero_of_not_dvd hpk, add_zero]
    by_cases hpi : p ∣ n.choose i
    · have hnj : ¬p ∣ n.choose j := fun hd => hbad (Nat.dvd_gcd hpi hd)
      have hd := split_dvd (n := n) hij.le (by omega) hki
      have hh := (Nat.factorization_le_iff_dvd hi0
        (mul_ne_zero (Nat.choose_ne_zero hjn) hX)).2 hd p
      rwa [Nat.factorization_mul (Nat.choose_ne_zero hjn) hX, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnj, zero_add] at hh
    · rw [Nat.factorization_eq_zero_of_not_dvd hpi]
      exact Nat.zero_le _

private lemma strip_small {a b i M : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hM : 0 < M)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ i → p ^ a.factorization p ≤ M)
    (hlarge : ∀ p : ℕ, p.Prime → i < p → a.factorization p ≤ b.factorization p) :
    a ≤ M ^ i.primeCounting * b := by
  let S := a.primeFactors.filter (· ≤ i)
  let T := a.primeFactors.filter (fun p => ¬ p ≤ i)
  have hs : S ⊆ Nat.primesLE i := by
    intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨h', Nat.prime_of_mem_primeFactors h⟩
  have ht : T ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    have hpos := (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd ha
      (Nat.dvd_of_mem_primeFactors h)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,
      Nat.dvd_of_factorization_pos (hpos.trans_le
        (hlarge p (Nat.prime_of_mem_primeFactors h) (by omega))).ne', hb⟩
  have h₁ : (∏ p ∈ S, p ^ a.factorization p) ≤ M ^ i.primeCounting := by
    refine (Finset.prod_le_pow_card _ _ _ ?_).trans
      (Nat.pow_le_pow_right hM ((card_le_card hs).trans_eq (Nat.primesLE_card_eq_primeCounting i)))
    intro p hp
    obtain ⟨h, h'⟩ := Nat.mem_primesLE.mp (hs hp)
    exact hsmall p h' h
  have h₂ : (∏ p ∈ T, p ^ a.factorization p) ≤ b := by
    calc
      _ ≤ ∏ p ∈ T, p ^ b.factorization p := by
        refine Finset.prod_le_prod (fun p hp => ?_)
        obtain ⟨h, h'⟩ := mem_filter.mp hp
        have hp' := Nat.prime_of_mem_primeFactors h
        exact Nat.pow_le_pow_right hp'.pos (hlarge p hp' (by omega))
      _ ≤ b := by
        apply Nat.le_of_dvd (Nat.pos_of_ne_zero hb)
        conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hb]
        exact Finset.prod_dvd_prod_of_subset _ _ _ ht
  have hsplit : (∏ p ∈ S, p ^ a.factorization p) * (∏ p ∈ T, p ^ a.factorization p) = a :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).trans
      (Nat.prod_primeFactors_pow_factorization ha).symm
  exact hsplit.symm.le.trans (Nat.mul_le_mul h₁ h₂)

/-- The bound holds simultaneously for every k with 2k ≤ i. -/
theorem split_bound_strict {n i j k : ℕ} (hij : i < j) (hj : j ≤ n / 2) (hk : 2 * k ≤ i)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n.choose k ≤ n ^ (2 * i.primeCounting) := by
  have hki : k ≤ i := by omega
  have hin : i ≤ n := by omega
  have hn : 0 < n := by omega
  have hkj : k ≤ j := by omega
  have hl : i - k ≤ n - j := by omega
  have hw := Nat.choose_ne_zero hin
  have ha := Nat.choose_ne_zero (hki.trans hin)
  have hx := mul_ne_zero (Nat.choose_ne_zero hkj) (Nat.choose_ne_zero hl)
  have hxy : j.choose k * (n - j).choose (i - k) ≤ n.choose i := by
    have h := Nat.add_choose_eq j (n-j) i
    rw [Nat.add_sub_of_le (show j ≤ n by omega)] at h
    rw [h]
    exact Finset.single_le_sum (f := fun kl : ℕ × ℕ => j.choose kl.1 * (n-j).choose kl.2)
      (fun _ _ => Nat.zero_le _) ((Finset.HasAntidiagonal.mem_antidiagonal (a := (k, i-k))).mpr
        (show (k, i-k).1 + (k, i-k).2 = i from Nat.add_sub_of_le hki))
  have ht : n.choose i * n.choose k ≤ (n ^ 2) ^ i.primeCounting *
      (j.choose k * (n - j).choose (i - k)) := by
    refine strip_small (mul_ne_zero hw ha) hx (by positivity) ?_ ?_
    · intro p _ _
      rw [Nat.factorization_mul hw ha, Finsupp.add_apply, pow_add, pow_two]
      exact Nat.mul_le_mul (Nat.pow_factorization_choose_le hn)
        (Nat.pow_factorization_choose_le hn)
    · intro p hp hip
      exact valuation_split hp hip hij hj (by omega) hki
        (fun hd => hbad ⟨p, hp, hip, hd⟩)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hin)
  rw [pow_mul, mul_comm (n.choose i) ((n ^ 2) ^ i.primeCounting)]
  exact ht.trans (Nat.mul_le_mul_left _ hxy)

/-- The same necessary inequality for a counterexample to the original question. -/
theorem split_bound {n i j k : ℕ} (hij : i < j) (hj : j ≤ n / 2) (hk : 2 * k ≤ i)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n.choose k ≤ n ^ (2 * i.primeCounting) := by
  apply split_bound_strict hij hj hk
  rintro ⟨p, hp, hpi, hd⟩
  exact hbad ⟨p, hp, hpi.le, hd⟩

end Erdos699
