module

public import Erdos699.LeeBasic

/-!
# Weighted products on the residue triangle

The triangular vanishing construction is from the work of van Doorn and Rocca.
Here it is proved directly by divisibility of integer products. We work with a
general prime cutoff b. The original question uses b = i - 1 and the strict
variant uses b = i. We do not assume that the argument applies only to large rows.
-/

@[expose] public section
namespace Erdos699
open Finset

/-- If column i has e more carries than column j, the first r levels are silent, and some level at least r + e
has a carry for i and no carry for j. This also handles primes smaller than i. -/
theorem separated_digits_shift {n i j p e r : ℕ} (hr : p ^ r ∣ i) (hp : p.Prime) (hin : i ≤ n) (hjn : j ≤ n)
    (he : e = (n.choose i).factorization p - (n.choose j).factorization p) (hpos : 0 < e) :
    ∃ s t : ℕ, s + t < i ∧ p ^ (r + e) ∣ j - s ∧ p ^ (r + e) ∣ n - j - t ∧ p ^ (r + e) ∣ n - (s + t) := by
  let B := Ico 1 (Nat.log p n + 1)
  let S := B.filter (fun d => p ^ d ≤ i % p ^ d + (n - i) % p ^ d)
  let T := B.filter (fun d => p ^ d ≤ j % p ^ d + (n - j) % p ^ d)
  have hc : e = S.card - T.card := by
    rw [he, Nat.factorization_choose hp hin (Nat.lt_succ_self _),
      Nat.factorization_choose hp hjn (Nat.lt_succ_self _)]
  have hex : ∃ d ∈ S, d ∉ T ∧ r + e ≤ d := by
    by_contra! h
    have hs : S ⊆ T ∪ Ico (r + 1) (r + e) := by
      intro d hd
      by_cases ht : d ∈ T
      · exact mem_union_left _ ht
      · have hdr : r < d := by
          by_contra! hle
          have hm := (mem_filter.mp hd).2
          rw [Nat.dvd_iff_mod_eq_zero.mp ((pow_dvd_pow p hle).trans hr), zero_add] at hm
          exact (Nat.mod_lt _ (pow_pos hp.pos _)).not_ge hm
        exact mem_union_right _ (mem_Ico.mpr ⟨hdr, h d hd ht⟩)
    have hh := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.card_Ico] at hh
    omega
  obtain ⟨d, hd, hnd, hed⟩ := hex
  let q := p ^ d
  have hcarry : q ≤ i % q + (n - i) % q := (mem_filter.mp hd).2
  have hclean : j % q + (n - j) % q < q := by
    by_contra! h
    exact hnd (mem_filter.mpr ⟨(mem_filter.mp hd).1, h⟩)
  have hq : 0 < q := pow_pos hp.pos d
  have h₁ := Nat.mod_lt i hq
  have h₂ := Nat.mod_lt (n - i) hq
  have h₃ := Nat.mod_le i q
  have heq : n % q = (i % q + (n - i) % q) % q := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hin]
  rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt
    (show i % q + (n - i) % q - q < q by omega)] at heq
  have hs : j % q + (n - j) % q = n % q := by
    calc
      _ = (j % q + (n - j) % q) % q := (Nat.mod_eq_of_lt hclean).symm
      _ = n % q := by rw [← Nat.add_mod, Nat.add_sub_of_le hjn]
  have hdvd : p ^ (r + e) ∣ q := pow_dvd_pow p hed
  refine ⟨j % q, (n - j) % q, by omega, hdvd.trans (Nat.dvd_sub_mod _),
    hdvd.trans (Nat.dvd_sub_mod _), ?_⟩
  rw [hs]
  exact hdvd.trans (Nat.dvd_sub_mod n)

/-- If column i has e more carries than column j, some level at least e
has a carry for i and no carry for j. This also handles primes smaller than i. -/
theorem separated_digits {n i j p e : ℕ} (hp : p.Prime) (hin : i ≤ n) (hjn : j ≤ n)
    (he : e = (n.choose i).factorization p - (n.choose j).factorization p) (hpos : 0 < e) :
    ∃ s t : ℕ, s + t < i ∧ p ^ e ∣ j - s ∧ p ^ e ∣ n - j - t ∧ p ^ e ∣ n - (s + t) := by
  simpa only [zero_add] using
    (separated_digits_shift (r := 0) (by simp) hp hin hjn he hpos)

/-- A layer with multiplicities k,k−1,…,1. -/
def layer (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ a ∈ range (k + 1), f a ^ (k - a)

private theorem layer_le {f : ℕ → ℕ} {k n : ℕ} (h : ∀ a ≤ k, f a ≤ n) :
    layer f k ≤ n ^ (k * (k + 1) / 2) := by
  have hs : (∑ a ∈ range (k + 1), (k - a)) = k * (k + 1) / 2 := by
    have ht := Finset.sum_range_reflect (fun a : ℕ => a) (k + 1)
    rw [Finset.sum_range_id] at ht
    simpa only [Nat.add_sub_cancel, mul_comm (k + 1) k] using ht
  rw [← hs, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun a ha =>
    Nat.pow_le_pow_left (h a (Nat.le_of_lt_succ (mem_range.mp ha))) _)

private theorem layer_pos {f : ℕ → ℕ} {k : ℕ} (h : ∀ a ≤ k, 0 < f a) :
    0 < layer f k :=
  Finset.prod_pos (fun a ha => pow_pos (h a (Nat.le_of_lt_succ (mem_range.mp ha))) _)

private theorem layer_dvd {f : ℕ → ℕ} {a k q : ℕ} (h : q ∣ f a) :
    q ^ (k - a) ∣ layer f k := by
  by_cases hk : a ≤ k
  · exact (pow_dvd_pow_of_dvd h _).trans
      (Finset.dvd_prod_of_mem (fun x => f x ^ (k - x)) (mem_range.mpr (by omega : a < k + 1)))
  · simp [Nat.sub_eq_zero_of_le (by omega : k ≤ a)]

def triangle (n i j k : ℕ) : ℕ :=
  layer (fun a => j - a) k * layer (fun a => n - j - a) k *
    layer (fun a => n - (i - 1 - a)) k

private theorem triangle_pos {n i j k : ℕ} (hij : i < j) (hj : j ≤ n / 2) (hk : k ≤ i) :
    0 < triangle n i j k :=
  Nat.mul_pos (Nat.mul_pos (layer_pos (by intros; omega)) (layer_pos (by intros; omega)))
    (layer_pos (by intros; omega))

private theorem triangle_le (n i j k : ℕ) (hj : j ≤ n) :
    triangle n i j k ≤ n ^ (3 * (k * (k + 1) / 2)) := by
  let d := k * (k + 1) / 2
  have h₁ : layer (fun a => j - a) k ≤ n ^ d := layer_le (by intros; omega)
  have h₂ : layer (fun a => n - j - a) k ≤ n ^ d := layer_le (by intros; omega)
  have h₃ : layer (fun a => n - (i - 1 - a)) k ≤ n ^ d := layer_le (by intros; omega)
  rw [mul_comm 3, pow_mul, pow_succ, pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃

/-- Keeping the product of the first two directions together saves 4 per pair. -/
theorem scaled_triangle_le {n i j k : ℕ} (hj : j ≤ n) :
    4 ^ (k * (k + 1) / 2) * triangle n i j k ≤ n ^ (3 * (k * (k + 1) / 2)) := by
  let d := k * (k + 1) / 2
  have hs : (∑ a ∈ range (k + 1), (k - a)) = d := by
    have ht := Finset.sum_range_reflect (fun a : ℕ => a) (k + 1)
    rw [Finset.sum_range_id] at ht
    simpa only [d, Nat.add_sub_cancel, mul_comm (k + 1) k] using ht
  have hq : 4 * (j * (n - j)) ≤ n ^ 2 := by
    zify [hj]
    nlinarith only [sq_nonneg ((n : ℤ) - 2 * j)]
  have hpair : 4 ^ d * (layer (fun a => j - a) k * layer (fun a => n - j - a) k)
      ≤ (n ^ 2) ^ d := by
    unfold layer
    rw [← hs, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib,
      ← prod_mul_distrib]
    apply prod_le_prod
    intro a _
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left 4
      (Nat.mul_le_mul (Nat.sub_le j a) (Nat.sub_le (n - j) a))).trans hq) _
  have h₃ : layer (fun a => n - (i - 1 - a)) k ≤ n ^ d := layer_le (by intros; omega)
  unfold triangle
  rw [← mul_assoc, show 3 * (k * (k + 1) / 2) = 2 * d + d by dsimp [d]; omega,
    pow_add, pow_mul]
  exact Nat.mul_le_mul hpair h₃

private theorem triangle_power {n i j k p e : ℕ} (hp : p.Prime)
    (hij : i < j) (hj : j ≤ n / 2)
    (he : e = (n.choose i).factorization p - (n.choose j).factorization p) :
    (p ^ e) ^ (3 * k + 1 - i) ∣ triangle n i j k := by
  by_cases he0 : e = 0
  · simp [he0]
  obtain ⟨s, t, hr, hsj, ht, hq⟩ :=
    separated_digits hp (by omega : i ≤ n) (by omega : j ≤ n) he (by omega)
  let u := i - 1 - (s + t)
  have hu : p ^ e ∣ n - (i - 1 - u) := by
    rwa [show i - 1 - u = s + t by dsimp [u]; omega]
  have hm : 3 * k + 1 - i ≤ (k - s) + (k - t) + (k - u) := by dsimp [u]; omega
  refine (pow_dvd_pow (p ^ e) hm).trans ?_
  rw [pow_add, pow_add]
  exact mul_dvd_mul (mul_dvd_mul
    (layer_dvd (f := fun a => j - a) hsj)
    (layer_dvd (f := fun a => n - j - a) ht))
    (layer_dvd (f := fun a => n - (i - 1 - a)) (a := u) hu)

/-- An unconditional divisibility for the entire reduced denominator, including
primes smaller than i. No counterexample hypothesis is needed. -/
theorem triangle_divisibility {n i j k : ℕ} (hij : i < j) (hj : j ≤ n / 2) (hk : k ≤ i) :
    (n.choose i / Nat.gcd (n.choose i) (n.choose j)) ^ (3 * k + 1 - i) ∣
      triangle n i j k := by
  have hi0 := Nat.choose_ne_zero (show i ≤ n by omega)
  have hj0 := Nat.choose_ne_zero (show j ≤ n by omega)
  have ht := (triangle_pos hij hj hk).ne'
  have hg := Nat.gcd_dvd_left (n.choose i) (n.choose j)
  have hd := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hg)
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hi0))
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hd.ne') ht).mp
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization ht).mp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm, pow_mul,
    Nat.factorization_div hg, Nat.factorization_gcd hi0 hj0, Finsupp.tsub_apply,
    Finsupp.inf_apply]
  exact triangle_power hp hij hj (by omega)

/-- The scaled estimate holds for the full reduced denominator. -/
theorem scaled_denominator {n i j k : ℕ} (hij : i < j) (hj : j ≤ n / 2) (hk : k ≤ i) :
    4 ^ (k * (k + 1) / 2) * (n.choose i / Nat.gcd (n.choose i) (n.choose j)) ^ (3 * k + 1 - i)
      ≤ n ^ (3 * (k * (k + 1) / 2)) :=
  (Nat.mul_le_mul_left _ (Nat.le_of_dvd (triangle_pos hij hj hk)
    (triangle_divisibility hij hj hk))).trans (scaled_triangle_le (by omega))

/-- A lower bound for the gcd throughout the interior of every row. -/
theorem gcd_growth {n i j k : ℕ} (hij : i < j) (hj : j ≤ n / 2) (hk : k ≤ i) :
    (n.choose i) ^ (3 * k + 1 - i) ≤
      n ^ (3 * (k * (k + 1) / 2)) * Nat.gcd (n.choose i) (n.choose j) ^ (3 * k + 1 - i) := by
  have h := (Nat.le_of_dvd (triangle_pos hij hj hk)
    (triangle_divisibility hij hj hk)).trans (triangle_le n i j k (by omega))
  have hv := Nat.mul_le_mul_right (Nat.gcd (n.choose i) (n.choose j) ^ (3 * k + 1 - i)) h
  rwa [← mul_pow, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hv

/-- Weighted product estimate for a counterexample. -/
theorem triangle_bound {n i j k b : ℕ} (hij : i < j) (hj : j ≤ n / 2)
    (hk : k ≤ i)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ b < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (n.choose i) ^ (3 * k + 1 - i) ≤
      n ^ (3 * (k * (k + 1) / 2) + (3 * k + 1 - i) * b.primeCounting) := by
  let g := Nat.gcd (n.choose i) (n.choose j)
  have hn : 0 < n := by omega
  have hin : i ≤ n := by omega
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hin)).ne'
  have hs : g.primeFactors ⊆ Nat.primesLE b := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt (fun hbp =>
      hbad ⟨p, hpp, hbp, Nat.dvd_of_mem_primeFactors hp⟩), hpp⟩
  have hu : g ≤ n ^ b.primeCounting :=
    (le_pow_card_of_dvd_choose hn.ne' hg hin (Nat.gcd_dvd_left _ _)).trans
      (Nat.pow_le_pow_right hn ((card_le_card hs).trans_eq (Nat.primesLE_card_eq_primeCounting b)))
  rw [pow_add, mul_comm (3 * k + 1 - i) b.primeCounting, pow_mul n b.primeCounting]
  exact (gcd_growth hij hj hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))

/-- A positive exponent gap gives an effective bound on n at fixed i. -/
theorem triangle_row_bound {n i j k b : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hk : k ≤ i)
    (hgap : 3 * (k * (k + 1) / 2) + (3 * k + 1 - i) * b.primeCounting <
      (3 * k + 1 - i) * i)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ b < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n ≤ i ^ ((3 * k + 1 - i) * i) := by
  let m := 3 * k + 1 - i
  let D := 3 * (k * (k + 1) / 2) + m * b.primeCounting
  have hn : 0 < n := by omega
  have hW := triangle_bound hij hj hk hbad
  have hc := choose_mul_pow_le (n := n) (j := i) (i := i) (by omega)
  rw [Nat.choose_self, one_mul] at hc
  have hu := Nat.pow_le_pow_left hc m
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i m] at hu
  have hv : n ^ (m * i) ≤ n ^ D * i ^ (m * i) := hu.trans (Nat.mul_le_mul_right _ hW)
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n ^ D from Nat.pow_pos hn)
  rw [← pow_succ]
  exact (Nat.pow_le_pow_right hn (show D + 1 ≤ m * i from hgap)).trans hv

end Erdos699
