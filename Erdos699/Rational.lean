module

public import Erdos699.OmaDigits
public import Erdos699.OmaThirtyFive
public import Erdos699.Small

/-!
# A uniform obstruction to approximation by rationals

For any prime r we find t < i with r ∤ n−t such that the contributions
of all primes below i to n−t divide i!. The remaining prime powers have
to divide linear forms in n and j. Taking r to divide the denominator
ensures that none of the linear forms vanishes.
-/

@[expose] public section
namespace Erdos699
namespace Rational
open Finset

def primes (i : ℕ) := (range i).filter Nat.Prime

def width (i : ℕ) := max (2 * (primes i).card) ((primes i).card + 2)

theorem width_le {i : ℕ} (hi : 3 ≤ i) : width i ≤ i := by
  have h : 2 * (primes i).card ≤ i := two_mul_card_le fun p hp =>
    ⟨(mem_filter.mp hp).2, mem_range.mp (mem_filter.mp hp).1⟩
  unfold width
  omega

private theorem choices {n i r : ℕ} (hi : 3 ≤ i) (hin : i ≤ n) (hr : r.Prime) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧
      ∀ x ≤ ((primes i).erase r).card, f x < width i ∧ ¬ r ∣ n - f x := by
  have hw := width_le hi
  have h2 := hr.two_le
  by_cases hri : r < i
  · let f := fun x => if r ∣ n - 2 * x then 2 * x + 1 else 2 * x
    have hf (x : ℕ) : 2 * x ≤ f x ∧ f x ≤ 2 * x + 1 := by
      unfold f
      split <;> omega
    refine ⟨f, fun x y he => ?_, ?_⟩
    · have := hf x
      have := hf y
      omega
    intro x hx
    have hm : r ∈ primes i := mem_filter.mpr ⟨mem_range.mpr hri, hr⟩
    have hc := card_erase_add_one hm
    have hs : 2 * (primes i).card ≤ width i := le_max_left _ _
    have hf' := hf x
    refine ⟨by omega, ?_⟩
    unfold f
    split
    · rename_i hd
      intro hd'
      have := Nat.dvd_sub hd hd'
      rw [show n - 2 * x - (n - (2 * x + 1)) = 1 by omega] at this
      exact hr.ne_one (Nat.eq_one_of_dvd_one this)
    · assumption
  · let f := fun x => if x < n % r then x else x + 1
    refine ⟨f, ?_, ?_⟩
    · intro x y he
      unfold f at he
      split at he <;> split at he <;> omega
    intro x hx
    have hc := card_le_card (erase_subset r (primes i))
    have hs : (primes i).card + 2 ≤ width i := le_max_right _ _
    have hf : f x < width i ∧ f x ≠ n % r := by
      unfold f
      split <;> omega
    refine ⟨hf.1, ?_⟩
    intro hd
    have hm := (Nat.modEq_iff_dvd' (by omega : f x ≤ n)).mpr hd
    exact hf.2 ((Nat.mod_eq_of_lt (by omega : f x < r)).symm.trans hm)

private theorem unique {n i t t' p e e' : ℕ} (hin : i ≤ n) (ht : t < i) (ht' : t' < i)
    (he : i < p ^ e) (he' : i < p ^ e') (hd : p ^ e ∣ n - t)
    (hd' : p ^ e' ∣ n - t') : t = t' := by
  have h : ∀ q : ℕ, i < q → q ∣ n - t → q ∣ n - t' → t = t' := by
    intro q hq ha hb
    have h₁ := (Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr ha
    have h₂ := (Nat.modEq_iff_dvd' (by omega : t' ≤ n)).mpr hb
    exact (h₁.trans h₂.symm).eq_of_lt_of_lt (by omega) (by omega)
  rcases le_total e e' with hle | hle
  · exact h _ he hd ((pow_dvd_pow p hle).trans hd')
  · exact h _ he' ((pow_dvd_pow p hle).trans hd) hd'

/-- Each prime below i can spoil at most one position through a power > i. -/
theorem position {n i r : ℕ} (hi : 3 ≤ i) (hin : i ≤ n) (hr : r.Prime) :
    ∃ t < width i, ¬ r ∣ n - t ∧
      ∀ p : ℕ, p.Prime → p < i → ∀ e : ℕ, p ^ e ∣ n - t → p ^ e ≤ i := by
  classical
  obtain ⟨f, hfi, hf⟩ := choices hi hin hr
  let P := (primes i).erase r
  let X := range (P.card + 1)
  have htx (x : ℕ) (hx : x ∈ X) : f x < width i ∧ ¬ r ∣ n - f x :=
    hf x (Nat.le_of_lt_succ (mem_range.mp hx))
  by_contra! h
  have hw : ∀ x ∈ X, ∃ p ∈ P, ∃ e, p ^ e ∣ n - f x ∧ i < p ^ e := by
    intro x hx
    obtain ⟨ht, hr'⟩ := htx x hx
    obtain ⟨p, hp, hpi, e, hd, he⟩ := h _ ht hr'
    have he0 : e ≠ 0 := by rintro rfl; rw [pow_zero] at he; omega
    have hne : p ≠ r := by
      rintro rfl
      exact hr' ((dvd_pow_self _ he0).trans hd)
    exact ⟨p, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_range.mpr hpi, hp⟩⟩, e, hd, he⟩
  choose! p hp using hw
  have hcard : P.card < X.card := by simp [X]
  obtain ⟨x, hx, y, hy, hxy, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := p) (fun x hx => (hp x hx).1)
  obtain ⟨a, ha, ha'⟩ := (hp x hx).2
  obtain ⟨b, hb, hb'⟩ := (hp y hy).2
  rw [he] at ha ha'
  exact hxy (hfi (unique hin ((htx x hx).1.trans_le (width_le hi))
    ((htx y hy).1.trans_le (width_le hi)) ha' hb' ha hb))

private theorem form_pos {n j t a q : ℕ} (ha : a.Coprime q) (ht : ¬ q ∣ n - t) (s : ℕ) :
    0 < Nat.dist (q * (j - s)) (a * (n - t)) := by
  have hne : q * (j - s) ≠ a * (n - t) := fun he =>
    ht (ha.symm.dvd_of_dvd_mul_left ⟨j - s, he.symm⟩)
  rw [Nat.dist_eq_max_sub_min]
  omega

private theorem form_le {n i j t s a q : ℕ} (ht : t < i) (hs : s ≤ t) (ha : a ≤ q) :
    Nat.dist (q * (j - s)) (a * (n - t)) ≤ Nat.dist (q * j) (a * n) + q * i := by
  have h₁ := Nat.mul_le_mul_left q (hs.trans ht.le)
  have h₂ := Nat.mul_le_mul ha ht.le
  rw [Nat.mul_sub, Nat.mul_sub, Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min]
  omega

private theorem large_power {n i j t a q p e : ℕ} (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (ht : t < i) (hp : p.Prime) (hpi : i ≤ p) (hd : p ^ e ∣ n - t) (he : i < p ^ e) :
    p ^ e ∣ ∏ s ∈ range (t + 1), Nat.dist (q * (j - s)) (a * (n - t)) := by
  by_cases he0 : e = 0
  · simp [he0]
  have hn : n % p ^ e = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm
      (Nat.mod_eq_of_lt (by omega))
  have hdiv : p ∣ n.choose i := by
    apply E699B3.dvd_choose_of_digit (e := e) hp (by omega) (by omega)
    rwa [hn, Nat.mod_eq_of_lt he]
  let s := j % p ^ e
  have hs : s ≤ t := by
    by_contra! h
    apply hbad ⟨p, hp, hpi, Nat.dvd_gcd hdiv ?_⟩
    apply E699B3.dvd_choose_of_digit (e := e) hp (by omega) (by omega)
    rwa [hn]
  have hx : p ^ e ∣ q * (j - s) := (Nat.dvd_sub_mod j).mul_left _
  have hy : p ^ e ∣ a * (n - t) := hd.mul_left _
  refine dvd_trans ?_ (dvd_prod_of_mem
    (fun s => Nat.dist (q * (j - s)) (a * (n - t))) (mem_range.mpr (Nat.lt_succ_of_le hs)))
  rcases le_total (q * (j - s)) (a * (n - t)) with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact Nat.dvd_sub hy hx
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact Nat.dvd_sub hx hy

/-- The exponent depends only on the number of primes below the lower index.
The estimate also applies when qj = an exactly. -/
theorem bound {n i j a q : ℕ} (hi : 3 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hq : 2 ≤ q) (ha : a ≤ q) (hc : a.Coprime q) :
    n - i < i.factorial * (Nat.dist (q * j) (a * n) + q * i) ^ width i := by
  obtain ⟨r, hr, hrq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  obtain ⟨t, htw, hrt, hsmall⟩ := position hi (by omega : i ≤ n) hr
  have ht := htw.trans_le (width_le hi)
  have hnt : 0 < n - t := by omega
  let f := fun s => Nat.dist (q * (j - s)) (a * (n - t))
  have hprod : 0 < ∏ s ∈ range (t + 1), f s :=
    prod_pos fun s _ => form_pos hc (fun h => hrt (hrq.trans h)) s
  have hpos := Nat.mul_pos (Nat.factorial_pos i) hprod
  have hd : n - t ∣ i.factorial * ∏ s ∈ range (t + 1), f s := by
    apply (Nat.factorization_prime_le_iff_dvd hnt.ne' hpos.ne').mp
    intro p hp
    let e := (n - t).factorization p
    have he : p ^ e ∣ n - t := (hp.pow_dvd_iff_le_factorization hnt.ne').mpr le_rfl
    apply (hp.pow_dvd_iff_le_factorization hpos.ne').mp
    by_cases hs : p ^ e ≤ i
    · exact (Nat.dvd_factorial (pow_pos hp.pos _) hs).mul_right _
    have hpi := le_of_not_gt (fun hl => hs (hsmall p hp hl e he))
    exact (large_power (a := a) (q := q) hij hj hbad ht hp hpi he (by omega)).mul_left _
  have hsize : 0 < Nat.dist (q * j) (a * n) + q * i := by positivity
  refine lt_of_lt_of_le (by omega : n - i < n - t) ((Nat.le_of_dvd hpos hd).trans ?_)
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.pow_le_pow_right hsize (show t + 1 ≤ width i from htw))
  simpa only [prod_const, card_range] using
    (prod_le_prod (s := range (t + 1)) (f := f) (g := fun _ => Nat.dist (q * j) (a * n) + q * i)
      fun s hs => form_le ht (Nat.le_of_lt_succ (mem_range.mp hs)) ha)

end Rational
open Finset

/-- For every reduced fraction a/q in [0,1], q ≥ 2, and every width D,
there are no exceptions in |qj−an| ≤ D above this explicit row.
This is simultaneous in all lower indices i. -/
theorem rational_strip {n i j a q D : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hq : 2 ≤ q) (ha : a ≤ q) (hc : a.Coprime q) (hd : Nat.dist (q * j) (a * n) ≤ D)
    (hn : 34 + (34).factorial * (D + q * 34) ^ 22 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases h2 : i ≤ 2
  · exact of_le_two hi hij hj h2
  by_cases h35 : 35 ≤ i
  · exact E699Whole.unbounded_columns n i j h35 hij hj
  by_contra hbad
  have h := Rational.bound (by omega) hij hj hbad hq ha hc
  have h34 : i ≤ 34 := by omega
  have hp : (Rational.primes i).card ≤ 11 := by
    have he : (Rational.primes 34).card = 11 := by decide +kernel
    rw [← he]
    exact card_le_card (filter_subset_filter _ (range_mono h34))
  have hw : Rational.width i ≤ 22 := by unfold Rational.width; omega
  have hb := Nat.add_le_add hd (Nat.mul_le_mul_left q h34)
  have hm := (Nat.pow_le_pow_left hb (Rational.width i)).trans
    (Nat.pow_le_pow_right (by positivity) hw)
  have := h.trans_le (Nat.mul_le_mul (Nat.factorial_le h34) hm)
  omega

end Erdos699
