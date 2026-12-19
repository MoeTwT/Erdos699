module

public import Erdos699.OmaBand
public import Erdos699.OmaThirtyFive
public import Erdos699.Small

/-!
# Odd factors and the gap from the middle

Put w = n − 2j. A prime power q > i, of base at least i, dividing an odd
number n − t with t < i forces a common divisor unless q divides the
positive odd integer w + 2(j % q) − t. We control all such powers at once.
-/

@[expose] public section
namespace Erdos699
namespace Middle
open Finset

def small (i : ℕ) : Finset ℕ := (range i).filter fun p => p.Prime ∧ p ≠ 2

/-- Potential large odd factors of the gap. Factors at most i are unnecessary. -/
def strip (i w : ℕ) : Finset ℕ :=
  (Icc (w + 1 - i) (w + i - 1)).filter fun d => i < d ∧ d % 2 = 1

def window (i w : ℕ) : ℕ := ∏ d ∈ strip i w, d

def diagonal (i : ℕ) : ℕ := if i.Prime then i else 1

private def budget (n i w : ℕ) : ℕ :=
  diagonal i * (∏ p ∈ small i, p ^ Nat.log p n) * window i w

private theorem window_pos (i w : ℕ) : 0 < window i w := by
  apply prod_pos
  intro d hd
  exact lt_of_le_of_lt (Nat.zero_le i) (mem_filter.mp hd).2.1

private theorem budget_pos {n i w : ℕ} (hi : 0 < i) : 0 < budget n i w := by
  refine Nat.mul_pos (Nat.mul_pos (show 0 < diagonal i by unfold diagonal; split <;> omega) (prod_pos ?_)) (window_pos _ _)
  intro p hp
  exact pow_pos (mem_filter.mp hp).2.1.pos _

private theorem budget_le {n i w : ℕ} (hn : 0 < n) :
    budget n i w ≤ diagonal i * n ^ (small i).card * window i w := by
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  rw [← prod_const]
  exact prod_le_prod fun p _ => Nat.pow_log_le_self p hn.ne'

private theorem distProd {k m : ℕ} (hk : k < m) :
    (∏ r ∈ range m, if r = k then 1 else Nat.dist k r) ∣ (m - 1).factorial := by
  have h : m = k + (m - 1 - k + 1) := by omega
  conv => lhs; rw [h, prod_range_add, prod_range_succ']
  have hleft : (∏ r ∈ range k, if r = k then 1 else Nat.dist k r) = k.factorial := by
    rw [← prod_range_reflect, Nat.factorial_eq_prod_range_add_one]
    apply prod_congr rfl
    intro r hr
    have := mem_range.mp hr
    rw [ite_eq_right (by omega), Nat.dist_eq_sub_of_le_right (by omega)]
    omega
  have hright : (∏ r ∈ range (m - 1 - k),
      if k + (r + 1) = k then 1 else Nat.dist k (k + (r + 1))) = (m - 1 - k).factorial := by
    rw [Nat.factorial_eq_prod_range_add_one]
    apply prod_congr rfl
    intro r _
    rw [ite_eq_right (by omega), Nat.dist_eq_sub_of_le (by omega)]
    omega
  rw [hleft, hright, add_zero, ite_eq_left rfl, mul_one]
  exact Nat.factorial_mul_factorial_dvd_factorial (by omega)

/-- Remove a largest prime power in an arithmetic progression of odd terms.
The remaining powers divide a factorial of the number of gaps. -/
private theorem progression {m N B : ℕ} (hm : 0 < m) (hn : 2 * m ≤ N + 1)
    (ho : N % 2 = 1) (hb : 0 < B)
    (hpow : ∀ p : ℕ, p.Prime → ∀ r < m, p ^ (N - 2 * r).factorization p ∣ B) :
    (∏ r ∈ range m, (N - 2 * r)) ∣ B * (m - 1).factorial := by
  let f := fun r : ℕ => N - 2 * r
  have hf : ∀ r ∈ range m, f r ≠ 0 := by
    intro r hr
    have := mem_range.mp hr
    unfold f
    omega
  apply (Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr hf)
    (Nat.mul_pos hb (Nat.factorial_pos _)).ne').mp
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization (Nat.mul_pos hb (Nat.factorial_pos _)).ne').mp
  rw [Nat.factorization_prod_apply hf, ← prod_pow_eq_pow_sum]
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range m) (fun r => (f r).factorization p)
    ⟨0, mem_range.mpr hm⟩
  let g := fun r : ℕ => if r = k then B else 1
  have hg : (∏ r ∈ range m, g r) = B := by
    simp [g, prod_ite_eq', hk]
  refine dvd_trans (prod_dvd_prod_of_dvd _ (fun r =>
    g r * (if r = k then 1 else Nat.dist k r)) ?_) ?_
  · intro r hr
    by_cases he : r = k
    · subst r
      simpa [g, f] using hpow p hp k (mem_range.mp hk)
    rw [show g r = 1 from ite_eq_right he, one_mul, ite_eq_right he]
    have hr' := mem_range.mp hr
    have hk' := mem_range.mp hk
    have hd : p ^ (f r).factorization p ∣ f r :=
      (hp.pow_dvd_iff_le_factorization (hf r hr)).mpr le_rfl
    have hd' : p ^ (f r).factorization p ∣ f k :=
      (hp.pow_dvd_iff_le_factorization (hf k hk)).mpr (hmax r hr)
    have hcop : (p ^ (f r).factorization p).Coprime 2 :=
      (Nat.coprime_two_right.mpr (show Odd (f r) from Nat.odd_iff.mpr (by unfold f; omega))).coprime_dvd_left hd
    apply hcop.dvd_of_dvd_mul_left
    rcases le_total k r with h | h
    · rw [Nat.dist_eq_sub_of_le h, show 2 * (r - k) = f k - f r by unfold f; omega]
      exact Nat.dvd_sub hd' hd
    · rw [Nat.dist_eq_sub_of_le_right h, show 2 * (k - r) = f r - f k by unfold f; omega]
      exact Nat.dvd_sub hd hd'
  · rw [prod_mul_distrib, hg]
    exact Nat.mul_dvd_mul (dvd_refl _) (distProd (mem_range.mp hk))

private theorem power_dvd {n i j t p e : ℕ} (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (ht : t < i) (ho : (n - t) % 2 = 1) (hp : p.Prime) (hd : p ^ e ∣ n - t) :
    p ^ e ∣ budget n i (n - 2 * j) := by
  by_cases he : e = 0
  · simp [he]
  have hbase := Nat.le_self_pow he p
  have hp2 : p ≠ 2 := by
    have : p ∣ n - t := (dvd_pow_self _ he).trans hd
    rintro rfl
    omega
  by_cases hpi : p < i
  · have hmem : p ∈ small i := mem_filter.mpr ⟨mem_range.mpr hpi, hp, hp2⟩
    have hlog := Nat.le_log_of_pow_le hp.one_lt
      ((Nat.le_of_dvd (by omega : 0 < n - t) hd).trans (Nat.sub_le n t))
    have hf := dvd_prod_of_mem (fun p : ℕ => p ^ Nat.log p n) hmem
    exact ((pow_dvd_pow p hlog).trans hf).mul_left _ |>.mul_right _
  by_cases hqi : p ^ e ≤ i
  · have hq : p ^ e = i := by omega
    have hip : i.Prime := by rwa [show i = p by omega]
    rw [hq, budget, diagonal, ite_eq_left hip]
    exact ((dvd_refl i).mul_right _).mul_right _
  let q := p ^ e
  let w := n - 2 * j
  let s := j % q
  have hq : i < q := by unfold q; omega
  have htq : t < q := by omega
  have htmod : t ≡ n [MOD q] := (Nat.modEq_iff_dvd' (by omega)).mpr hd
  have hnt : n % q = t := Eq.trans htmod.symm (Nat.mod_eq_of_lt htq)
  have hdiv : p ∣ n.choose i := by
    apply E699B3.dvd_choose_of_digit (e := e) hp (by omega) (by omega)
    change n % q < i % q
    rwa [hnt, Nat.mod_eq_of_lt hq]
  have hs : s ≤ t := by
    by_contra! h
    apply hbad ⟨p, hp, by omega, Nat.dvd_gcd hdiv ?_⟩
    apply E699B3.dvd_choose_of_digit (e := e) hp (by omega) (by omega)
    change n % q < s
    rwa [hnt]
  have hn : 2 * j + w = n := by unfold w; omega
  have hmod : 2 * s + w ≡ t [MOD q] := by
    have hh := ((Nat.mod_modEq j q).mul_left 2).add (Nat.ModEq.refl w)
    rw [hn] at hh
    exact hh.trans htmod.symm
  have hgt : t < 2 * s + w := by
    by_contra! h
    have := hmod.eq_of_lt_of_lt (by omega) htq
    omega
  have hd' : q ∣ 2 * s + w - t := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
  have hle := Nat.le_of_dvd (by omega) hd'
  have hm : 2 * s + w - t ∈ strip i w :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
  exact (hd'.trans (dvd_prod_of_mem (fun d => d) hm)).mul_left _

/-- A necessary condition on the distance to the middle, uniform in both indices. -/
theorem gap {n i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (n - i) ^ (i / 2) ≤
      diagonal i * n ^ (small i).card * window i (n - 2 * j) * (i / 2 - 1).factorial := by
  let N := n - (1 - n % 2)
  have hN : N % 2 = 1 := by unfold N; omega
  have hN' : n - 1 ≤ N ∧ N ≤ n := by unfold N; omega
  have hd : (∏ r ∈ range (i / 2), (N - 2 * r)) ∣
      budget n i (n - 2 * j) * (i / 2 - 1).factorial := by
    apply progression (by omega) (by omega) hN (budget_pos (by omega))
    intro p hp r hr
    have h0 : N - 2 * r ≠ 0 := by omega
    have ht : n - (n - (N - 2 * r)) = N - 2 * r := by omega
    apply power_dvd (t := n - (N - 2 * r)) hij hj hbad (by omega) (by omega) hp
    rw [ht]
    exact (hp.pow_dvd_iff_le_factorization h0).mpr le_rfl
  have hp : 0 < budget n i (n - 2 * j) := budget_pos (by omega)
  refine le_trans ?_ ((Nat.le_of_dvd (Nat.mul_pos hp (Nat.factorial_pos _)) hd).trans
    (Nat.mul_le_mul_right _ (budget_le (by omega))))
  rw [← card_range (i / 2), ← prod_const, card_range]
  apply prod_le_prod
  intro r hr
  have := mem_range.mp hr
  omega

set_option maxHeartbeats 1600000 in
private theorem constants {i w : ℕ} (hi : 3 ≤ i) (hu : i ≤ 34) (hw : w ≤ 3) :
    (small i).card ≤ i / 2 ∧
    24 ^ (i / 2) * diagonal i * window i w * (i / 2 - 1).factorial <
      23 ^ (i / 2) * (24 * i) ^ (i / 2 - (small i).card) := by
  have H : ∀ a ∈ List.range' 3 32, ∀ b ∈ List.range 4,
      (small a).card ≤ a / 2 ∧
      24 ^ (a / 2) * diagonal a * window a b * (a / 2 - 1).factorial <
        23 ^ (a / 2) * (24 * a) ^ (a / 2 - (small a).card) := by decide +kernel
  exact H i (List.mem_range'.mpr ⟨i - 3, by omega, by omega⟩) w (List.mem_range.mpr (by omega))

theorem short_gap {n i j : ℕ} (hi : 3 ≤ i) (hu : i ≤ 34) (hj' : 12 * i < j)
    (hj : j ≤ n / 2) (hw : n - 2 * j ≤ 3) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  have h := gap (by omega) (by omega) hj hbad
  obtain ⟨hs, hnum⟩ := constants hi hu hw
  have hn : 24 * i ≤ n := by omega
  have hp : 0 < n := by omega
  have H := lt_of_lt_of_le hnum (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
  have hh := Nat.mul_lt_mul_of_pos_right H (pow_pos hp (small i).card)
  apply hh.not_ge
  rw [mul_assoc (23 ^ _) _ _, ← pow_add, Nat.sub_add_cancel hs, ← mul_pow]
  calc
    (23 * n) ^ (i / 2) ≤ (24 * (n - i)) ^ (i / 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ 24 ^ (i / 2) * (diagonal i * n ^ (small i).card *
        window i (n - 2 * j) * (i / 2 - 1).factorial) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ h
    _ = _ := by ring

end Middle

/-- The two rightmost admissible values of j, for both odd and even rows. -/
theorem near_middle {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hw : n / 2 ≤ j + 1) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases h2 : i ≤ 2
  · exact of_le_two hi hij hj h2
  by_cases hl : 35 ≤ i
  · exact E699Whole.unbounded_columns n i j hl hij hj
  by_cases hb : j ≤ 12 * i
  · exact E699H1.twelve_mul n i j hi hij hj hb
  exact Middle.short_gap (by omega) (by omega) (by omega) hj (by omega)

end Erdos699
