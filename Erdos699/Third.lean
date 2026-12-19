module

public import Erdos699.OmaBand
public import Erdos699.OmaThirtyFive
public import Erdos699.Small

/-!
# A complete band at one third of every row

Keep the numbers n−t with 0 ≤ t < i and 3 ∤ n−t. For i ≥ 3 and
n ≤ 3j+2, 3j ≤ n+i+1, their prime powers of base ≥ i can only be
single primes at most 2i, unless the required common divisor exists.
Bound the smaller primes by one power per prime and products of
index differences. The finite data below contain no candidate rows.
-/

@[expose] public section
namespace Erdos699
namespace Third
open Finset

private def offsets (i r : ℕ) : Finset ℕ := (range i).filter fun t => t % 3 ≠ r
private def low (i : ℕ) := (range i).filter fun p => p.Prime ∧ p ≠ 3
private def high (i : ℕ) := (Icc i (2 * i)).filter fun p => p.Prime ∧ p ≠ 3
private def big (i : ℕ) := ∏ p ∈ high i, p
private def reserve (n i : ℕ) := (∏ p ∈ low i, p ^ Nat.log p n) * big i

private def distances (S : Finset ℕ) (k : ℕ) :=
  ∏ t ∈ S, if t = k then 1 else Nat.dist k t

/-- For i = 3,...,34 and r = 0,1,2 in order, these are the least common
multiples of the distance products with factors of 3 removed. Only
divisibility and upper bounds are used or required of the data. -/
private def costs : List ℕ :=
  [1, 2, 1,
   1, 2, 2,
   2, 2, 4,
   4, 10, 4,
   4, 40, 40,
   40, 40, 280,
   280, 160, 280,
   280, 1120, 1120,
   1120, 1120, 1120,
   1120, 12320, 1120,
   1120, 49280, 49280,
   49280, 49280, 640640,
   640640, 98560, 640640,
   640640, 6406400, 6406400,
   6406400, 6406400, 25625600,
   25625600, 108908800, 25625600,
   25625600, 871270400, 871270400,
   871270400, 871270400, 16554137600,
   16554137600, 8712704000, 16554137600,
   16554137600, 1158789632000, 1158789632000,
   1158789632000, 1158789632000, 1158789632000,
   1158789632000, 26652161536000, 1158789632000,
   1158789632000, 213217292288000, 213217292288000,
   213217292288000, 213217292288000, 1066086461440000,
   1066086461440000, 426434584576000, 1066086461440000,
   1066086461440000, 2132172922880000, 2132172922880000,
   2132172922880000, 2132172922880000, 29850420920320000,
   29850420920320000, 61833014763520000, 29850420920320000,
   29850420920320000, 8656622066892800000, 8656622066892800000,
   8656622066892800000, 8656622066892800000, 268355284073676800000,
   268355284073676800000, 69252976535142400000, 268355284073676800000,
   268355284073676800000, 23615264998483558400000, 23615264998483558400000]

private def expense (i r : ℕ) := costs[((i-3)*3+r)]?.getD 0

private def check (i r : ℕ) : Bool :=
  let S := offsets i r
  let m := S.card
  let z := (low i).card
  let V := expense i r
  decide (0 < V ∧ z < m ∧
    35 ^ m * big i * V < 34 ^ m * (35 * i) ^ (m - z)) &&
    ((List.range i).all fun k => decide (k % 3 ≠ r → distances S k ∣ V * 3 ^ 20))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked {i r : ℕ} (hi : 3 ≤ i) (hu : i ≤ 34) (hr : r < 3) :
    check i r = true := by
  have h : ∀ a ∈ List.range' 3 32, ∀ b ∈ List.range 3, check a b = true := by decide +kernel
  exact h i (List.mem_range'.mpr ⟨i - 3, by omega, by omega⟩) r (List.mem_range.mpr hr)

private theorem off_three {n i t : ℕ} (hin : i ≤ n) (ht : t ∈ offsets i (n % 3)) :
    ¬ 3 ∣ n - t := by
  have hl := mem_range.mp (mem_filter.mp ht).1
  intro h
  exact (mem_filter.mp ht).2 ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr h)

private theorem power {n i j t p e : ℕ} (hi : 3 ≤ i) (hij : i < j) (_hj : j ≤ n / 2)
    (h₁ : n ≤ 3 * j + 2) (h₂ : 3 * j ≤ n + i + 1)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (ht : t ∈ offsets i (n % 3)) (hp : p.Prime) (hd : p ^ e ∣ n - t) :
    p ^ e ∣ reserve n i := by
  by_cases he : e = 0
  · simp [he]
  have hti := mem_range.mp (mem_filter.mp ht).1
  have h3 := off_three (by omega) ht
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact h3 ((dvd_pow_self _ he).trans hd)
  by_cases hpi : p < i
  · have hm : p ∈ low i := mem_filter.mpr ⟨mem_range.mpr hpi, hp, hp3⟩
    have hlog := Nat.le_log_of_pow_le hp.one_lt
      ((Nat.le_of_dvd (by omega : 0 < n - t) hd).trans (Nat.sub_le n t))
    exact ((pow_dvd_pow p hlog).trans
      (dvd_prod_of_mem (fun p : ℕ => p ^ Nat.log p n) hm)).mul_right _
  have hbound : p ^ e ≤ 2 * i := by
    by_contra! h
    have hm : n % p ^ e = t :=
      Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm
        (Nat.mod_eq_of_lt (by omega))
    have hdiv : p ∣ n.choose i := by
      apply E699B3.dvd_choose_of_digit (e := e) hp (by omega) (by omega)
      rwa [hm, Nat.mod_eq_of_lt (by omega : i < p ^ e)]
    let s := j % p ^ e
    have hs : s ≤ t := by
      by_contra! hst
      apply hbad ⟨p, hp, by omega, Nat.dvd_gcd hdiv ?_⟩
      apply E699B3.dvd_choose_of_digit (e := e) hp (by omega) (by omega)
      rwa [hm]
    have hs0 : 0 ≤ s := Nat.zero_le _
    have hx : p ^ e ∣ 3 * (j - s) := (Nat.dvd_sub_mod j).mul_left _
    have hne : 3 * (j - s) ≠ n - t := fun hh => h3 ⟨j - s, hh.symm⟩
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hd hx)
      omega
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hx hd)
      omega
  have he1 : e = 1 := by
    by_contra hn
    have hle := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ e)).trans hbound
    nlinarith [show i ≤ p by omega]
  rw [he1, pow_one] at hbound ⊢
  have hp' : p ∈ high i := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hbound⟩, hp, hp3⟩
  exact (dvd_prod_of_mem (fun p => p) hp').mul_left _

private theorem product_bound {n i B V : ℕ} {S : Finset ℕ} (hs : S.Nonempty)
    (hi : i ≤ n) (ht : ∀ t ∈ S, t < i ∧ ¬ 3 ∣ n - t)
    (hv : 0 < V) (hb : 0 < B)
    (hw : ∀ k ∈ S, distances S k ∣ V * 3 ^ 20)
    (hpow : ∀ p : ℕ, p.Prime → ∀ t ∈ S, p ^ (n - t).factorization p ∣ B) :
    (n - i) ^ S.card ≤ B * V := by
  let f := fun t => n - t
  have hf (t) (h : t ∈ S) : f t ≠ 0 := by
    have := (ht t h).1
    unfold f
    omega
  have hcop : (S.prod f).Coprime 3 := Nat.Coprime.prod_left fun t h =>
    (Nat.prime_three.coprime_iff_not_dvd.mpr (ht t h).2).symm
  have hpos : 0 < B * V * 3 ^ 20 := by positivity
  have hd : S.prod f ∣ B * V * 3 ^ 20 := by
    apply (Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr hf) hpos.ne').mp
    intro p hp
    apply (hp.pow_dvd_iff_le_factorization hpos.ne').mp
    rw [Nat.factorization_prod_apply hf, ← prod_pow_eq_pow_sum]
    obtain ⟨k, hk, hmax⟩ := exists_max_image S (fun t => (f t).factorization p) hs
    let g := fun t : ℕ => if t = k then B else 1
    have hg : S.prod g = B := by simp [g, prod_ite_eq', hk]
    refine dvd_trans (prod_dvd_prod_of_dvd _ (fun t =>
      g t * (if t = k then 1 else Nat.dist k t)) ?_) ?_
    · intro t h
      by_cases htk : t = k
      · subst t
        simpa [g, f] using hpow p hp k hk
      rw [show g t = 1 from ite_eq_right htk, one_mul, ite_eq_right htk]
      have h₁ : p ^ (f t).factorization p ∣ f t :=
        (hp.pow_dvd_iff_le_factorization (hf t h)).mpr le_rfl
      have h₂ : p ^ (f t).factorization p ∣ f k :=
        (hp.pow_dvd_iff_le_factorization (hf k hk)).mpr (hmax t h)
      have ht' := (ht t h).1
      have hk' := (ht k hk).1
      rcases le_total k t with hl | hl
      · rw [Nat.dist_eq_sub_of_le hl, show t - k = f k - f t by unfold f; omega]
        exact Nat.dvd_sub h₂ h₁
      · rw [Nat.dist_eq_sub_of_le_right hl, show k - t = f t - f k by unfold f; omega]
        exact Nat.dvd_sub h₁ h₂
    · rw [prod_mul_distrib, hg, mul_assoc B V]
      exact Nat.mul_dvd_mul (dvd_refl _) (hw k hk)
  refine le_trans ?_ (Nat.le_of_dvd (Nat.mul_pos hb hv)
    ((hcop.pow_right 20).dvd_of_dvd_mul_right hd))
  rw [← prod_const]
  exact prod_le_prod fun t h => Nat.sub_le_sub_left (ht t h).1.le _

private theorem exclude {n i j : ℕ} (hi : 3 ≤ i) (hu : i ≤ 34) (hj' : 12 * i < j)
    (hj : j ≤ n / 2) (h₁ : n ≤ 3 * j + 2) (h₂ : 3 * j ≤ n + i + 1) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  let S := offsets i (n % 3)
  let V := expense i (n % 3)
  have hn : 35 * i ≤ n := by omega
  have hp : 0 < n := by omega
  have H := checked hi hu (Nat.mod_lt n (by decide : 0 < 3))
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at H
  obtain ⟨⟨hv, hs, hc⟩, hw⟩ := H
  have hne : S.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hs)
  have hl : 0 < reserve n i := by
    refine Nat.mul_pos (prod_pos ?_) (prod_pos ?_)
    · intro p h
      exact pow_pos (mem_filter.mp h).2.1.pos _
    · intro p h
      exact (mem_filter.mp h).2.1.pos
  have hr : (n - i) ^ S.card ≤ reserve n i * V := by
    apply product_bound hne (by omega : i ≤ n) _ hv hl
    · intro k hk
      obtain ⟨hk', hnk⟩ := mem_filter.mp hk
      exact hw k (List.mem_range.mpr (mem_range.mp hk')) hnk
    · intro p h t ht
      have hti := mem_range.mp (mem_filter.mp ht).1
      apply power hi (by omega) hj h₁ h₂ hbad ht h
      exact (h.pow_dvd_iff_le_factorization (by omega : n - t ≠ 0)).mpr le_rfl
    · intro t ht
      exact ⟨mem_range.mp (mem_filter.mp ht).1, off_three (by omega) ht⟩
  have hb : reserve n i ≤ n ^ (low i).card * big i := by
    unfold reserve
    apply Nat.mul_le_mul_right
    rw [← prod_const]
    exact prod_le_prod fun p _ => Nat.pow_log_le_self p hp.ne'
  have hc' := hc.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
  have hx := Nat.mul_lt_mul_of_pos_right hc' (pow_pos hp (low i).card)
  apply hx.not_ge
  rw [mul_assoc (34 ^ _) _ _, ← pow_add, Nat.sub_add_cancel hs.le, ← mul_pow]
  calc
    (34 * n) ^ S.card ≤ (35 * (n - i)) ^ S.card := Nat.pow_le_pow_left (by omega) _
    _ ≤ 35 ^ S.card * (n ^ (low i).card * big i * V) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (hr.trans (Nat.mul_le_mul_right _ hb))
    _ = _ := by unfold S V; ring

end Third

/-- This includes j = floor(n/3) and a band on its right. There is no cutoff on n. -/
theorem near_third {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (h₁ : n ≤ 3 * j + 2) (h₂ : 3 * j ≤ n + i + 1) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases h2 : i ≤ 2
  · exact of_le_two hi hij hj h2
  by_cases hl : 35 ≤ i
  · exact E699Whole.unbounded_columns n i j hl hij hj
  by_cases hb : j ≤ 12 * i
  · exact E699H1.twelve_mul n i j hi hij hj hb
  exact Third.exclude (by omega) (by omega) (by omega) hj h₁ h₂

end Erdos699
