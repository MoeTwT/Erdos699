module

public import Erdos699.OmaThirtyFive
public import Erdos699.Growth

/-!
# Separation of potential counterexample rows

For a fixed prime p, record the small residue of n modulo the p-part of
the gcd and a coarse logarithm of this p-part. Two equal records force the
smaller p-part to divide the difference of the rows. The power gain from
the weighted products absorbs the rounding loss at all primes together.
-/

@[expose] public section

namespace Erdos699
open Finset

/-- Every prime-power part of a divisor of a binomial coefficient occurs
in a single member of the top interval of length i. -/
theorem prime_power_position {g n i p : ℕ} (hi : 0 < i) (hin : i ≤ n)
    (hp : p.Prime) (hg : g ≠ 0) (hd : g ∣ n.choose i) :
    n % p ^ g.factorization p < i ∧ p ^ g.factorization p ≤ n := by
  have ht := (Nat.factorization_le_iff_dvd hg (Nat.choose_ne_zero hin)).mpr hd p
  by_cases hz : (n.choose i).factorization p = 0
  · rw [show g.factorization p = 0 by omega, pow_zero, Nat.mod_one]
    omega
  obtain ⟨s, t, hr, -, -, hw⟩ := separated_digits hp hin (Nat.zero_le n)
    (show (n.choose i).factorization p = _ by simp) (Nat.pos_of_ne_zero hz)
  have hv := (pow_dvd_pow p ht).trans hw
  have he := (Nat.modEq_iff_dvd' (show s + t ≤ n by omega)).mpr hv
  have hr' : n % p ^ g.factorization p = (s + t) % p ^ g.factorization p := he.symm
  have hl := Nat.le_of_dvd (show 0 < n - (s + t) by omega) hv
  exact ⟨hr'.trans_lt ((Nat.mod_le _ _).trans_lt hr), by omega⟩

private abbrev bases := (range 35).filter Nat.Prime

private abbrev Record := ↥bases → Fin 35 × Fin 2049

private def record (k n g : ℕ) : Record := fun p =>
  let q := p.val ^ g.factorization p.val
  (⟨n % q % 35, Nat.mod_lt _ (by decide)⟩,
   ⟨Nat.log 2 q / k % 2049, Nat.mod_lt _ (by decide)⟩)

private structure Candidate (k n g : ℕ) : Prop where
  lo : 2 ^ (1024 * k) ≤ n
  hi : n ≤ 2 ^ (2048 * k)
  pos : g ≠ 0
  gain : n ^ 9 ≤ g ^ 8
  small : ∀ p ∈ g.primeFactors, p < 35
  loc : ∀ p : ℕ, p.Prime → n % p ^ g.factorization p < 35 ∧ p ^ g.factorization p ≤ n

private theorem Candidate.entry {k n g p : ℕ} (h : Candidate k n g) (hk : 0 < k)
    (hp : p.Prime) (hp' : p < 35) :
    ((record k n g ⟨p, mem_filter.mpr ⟨mem_range.mpr hp', hp⟩⟩).1.val, (record k n g ⟨p, mem_filter.mpr ⟨mem_range.mpr hp', hp⟩⟩).2.val) =
      (n % p ^ g.factorization p, Nat.log 2 (p ^ g.factorization p) / k) := by
  have hlog := Nat.log_mono_right (b := 2) ((h.loc p hp).2.trans h.hi)
  rw [Nat.log_pow (by decide)] at hlog
  have hl : Nat.log 2 (p ^ g.factorization p) / k < 2049 :=
    (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  exact Prod.ext (Nat.mod_eq_of_lt (h.loc p hp).1) (Nat.mod_eq_of_lt hl)

private theorem compare_parts {k n g n' g' p : ℕ} (hk : 0 < k) (h : Candidate k n g)
    (h' : Candidate k n' g') (he : record k n g = record k n' g') (hp : p.Prime)
    (hp' : p < 35) :
    p ^ (Nat.gcd g g').factorization p ∣ n' - n ∧
      p ^ g.factorization p ≤ 2 ^ k * p ^ (Nat.gcd g g').factorization p := by
  have heq := h.entry hk hp hp'
  rw [he, h'.entry hk hp hp', Prod.mk.injEq] at heq
  rw [Nat.factorization_gcd h.pos h'.pos, Finsupp.inf_apply]
  have h₁ := (pow_dvd_pow p (min_le_left (g.factorization p) (g'.factorization p))).trans
    (Nat.dvd_sub_mod n)
  have h₂ := (pow_dvd_pow p (min_le_right (g.factorization p) (g'.factorization p))).trans
    (Nat.dvd_sub_mod n')
  rw [heq.1] at h₂
  have hd := Nat.dvd_sub h₂ h₁
  rw [Nat.sub_sub_sub_cancel_right (Nat.mod_le _ _)] at hd
  refine ⟨hd, ?_⟩
  rcases le_total (g.factorization p) (g'.factorization p) with hl | hl
  · rw [min_eq_left hl]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [min_eq_right hl]
  have hw := Nat.lt_div_mul_add (a := Nat.log 2 (p ^ g.factorization p)) hk
  rw [← heq.2] at hw
  have hq := Nat.div_mul_le_self (Nat.log 2 (p ^ g'.factorization p)) k
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p ^ g.factorization p)
  have hu : (Nat.log 2 (p ^ g.factorization p)).succ ≤
      k + Nat.log 2 (p ^ g'.factorization p) := by omega
  have hv := ht.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
  rw [pow_add] at hv
  exact hv.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (pow_ne_zero _ hp.ne_zero)))

private theorem compare_rows {k n g n' g' : ℕ} (hk : 0 < k) (h : Candidate k n g)
    (h' : Candidate k n' g') (he : record k n g = record k n' g') (hn : n < n') :
    g ≤ 2 ^ (35 * k) * (n' - n) := by
  let d := Nat.gcd g g'
  have d0 : d ≠ 0 := (Nat.gcd_pos_of_pos_left g' (Nat.pos_of_ne_zero h.pos)).ne'
  have hnd := (Nat.sub_pos_of_lt hn).ne'
  have hs : d.primeFactors ⊆ g.primeFactors :=
    Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) h.pos
  have hd : d ∣ n' - n := by
    apply (Nat.factorization_prime_le_iff_dvd d0 hnd).mp
    intro p hp
    by_cases hp' : p ∣ d
    · have hm := Nat.mem_primeFactors.mpr ⟨hp, hp', d0⟩
      exact (hp.pow_dvd_iff_le_factorization hnd).mp
        (compare_parts hk h h' he hp (h.small p (hs hm))).1
    rw [Nat.factorization_eq_zero_of_not_dvd hp']
    exact Nat.zero_le _
  have hc : g.primeFactors.card ≤ 35 := by
    rw [← card_range 35]
    exact card_le_card (fun p hp => mem_range.mpr (h.small p hp))
  have hprod : (∏ p ∈ g.primeFactors, p ^ d.factorization p) = d := by
    rw [← prod_subset hs (f := fun p => p ^ d.factorization p) (by
      intro p hp hnp
      have hn' : ¬p ∣ d := fun dvd =>
        hnp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, dvd, d0⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hn', pow_zero])]
    exact (Nat.prod_primeFactors_pow_factorization d0).symm
  calc
    g = ∏ p ∈ g.primeFactors, p ^ g.factorization p := Nat.prod_primeFactors_pow_factorization h.pos
    _ ≤ ∏ p ∈ g.primeFactors, 2 ^ k * p ^ d.factorization p :=
      prod_le_prod (fun p hp => (compare_parts hk h h' he (Nat.prime_of_mem_primeFactors hp)
        (h.small p hp)).2)
    _ = 2 ^ (g.primeFactors.card * k) * d := by
      rw [prod_mul_distrib, prod_const, hprod, ← pow_mul, mul_comm k]
    _ ≤ 2 ^ (35 * k) * (n' - n) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hc))
        (Nat.le_of_dvd (Nat.sub_pos_of_lt hn) hd)

private theorem no_repeat {k a n g n' g' : ℕ} (hk : 0 < k) (ha : 1024 * k ≤ a)
    (h : Candidate k n g) (h' : Candidate k n' g') (hl : 2 ^ a ≤ n)
    (hh : n' ≤ 2 ^ (a + 64 * k)) (he : record k n g = record k n' g') : ¬ n < n' := by
  intro hlt
  have hu := (compare_rows hk h h' he hlt).trans
    (Nat.mul_le_mul_left _ ((Nat.sub_le n' n).trans hh))
  rw [← pow_add] at hu
  have hw := ((Nat.pow_le_pow_left hl 9).trans h.gain).trans (Nat.pow_le_pow_left hu 8)
  rw [← pow_mul, ← pow_mul] at hw
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw
  omega

/-- An exceptional row with smaller index between 4 and 34 inclusive. -/
def MiddleBad (n : ℕ) : Prop :=
  ∃ i j : ℕ, 4 ≤ i ∧ i < 35 ∧ i < j ∧ j ≤ n / 2 ∧
    ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

set_option exponentiation.threshold 2048 in
private theorem candidate_of_bad {k n : ℕ} (hk : 0 < k) (hl : 2 ^ (1024 * k) ≤ n)
    (hu : n ≤ 2 ^ (2048 * k)) (hb : MiddleBad n) : ∃ g : ℕ, Candidate k n g := by
  obtain ⟨i, j, hi, hi', hij, hj, hbad⟩ := hb
  let g := Nat.gcd (n.choose i) (n.choose j)
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega : i ≤ n))).ne'
  have hsize : i ^ 128 ≤ n := by
    have ht := Nat.pow_le_pow_left (show i ≤ 2 ^ 8 by omega) 128
    rw [← pow_mul] at ht
    exact ht.trans ((Nat.pow_le_pow_right (by decide) (by omega : 8 * 128 ≤ 1024 * k)).trans hl)
  refine ⟨g, hl, hu, hg, gcd_power hi hij hj hsize, ?_, ?_⟩
  · intro p hp
    by_contra! h
    exact hbad ⟨p, Nat.prime_of_mem_primeFactors hp, by omega, Nat.dvd_of_mem_primeFactors hp⟩
  · intro p hp
    obtain ⟨ha, hc⟩ := prime_power_position (by omega : 0 < i) (by omega) hp hg
      (show g ∣ n.choose i from Nat.gcd_dvd_left _ _)
    exact ⟨ha.trans hi', hc⟩

/-- Count only the eleven primes below 35. -/
def recordCount : ℕ := (35 * 2049) ^ 11

/-- A bound independent of the position of the interval. -/
theorem middle_spacing {k a : ℕ} (hk : 0 < k) (ha : 1024 * k ≤ a)
    (ha' : a + 64 * k ≤ 2048 * k) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ^ a ≤ n ∧ n ≤ 2 ^ (a + 64 * k) ∧ MiddleBad n) :
    S.card ≤ recordCount := by
  classical
  have hw : ∀ n : ℕ, ∃ g : ℕ, n ∈ S → Candidate k n g := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨hl, hu, hb⟩ := hS n hn
      obtain ⟨g, hg⟩ := candidate_of_bad hk
        ((Nat.pow_le_pow_right (by decide) ha).trans hl)
        (hu.trans (Nat.pow_le_pow_right (by decide) ha')) hb
      exact ⟨g, fun _ => hg⟩
    exact ⟨1, fun h => (hn h).elim⟩
  choose g hg using hw
  let f : ↥S → Record := fun n => record k n.val (g n.val)
  have hf : Function.Injective f := by
    intro n m he
    apply Subtype.ext
    have hn' := hg n.val n.property
    have hb := hg m.val m.property
    have hn := hS n.val n.property
    have hm := hS m.val m.property
    exact le_antisymm (le_of_not_gt (no_repeat hk ha hb hn' hm.1 hn.2.1 he.symm))
      (le_of_not_gt (no_repeat hk ha hn' hb hn.1 hm.2.1 he))
  have hc := Fintype.card_le_of_injective f hf
  have hp : bases.card = 11 := by decide +kernel
  simpa only [Record, Fintype.card_coe, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, hp, recordCount] using hc

/-- A failure in any column from the fourth onwards. -/
def HigherBad (n : ℕ) : Prop :=
  ∃ i j : ℕ, 4 ≤ i ∧ i < j ∧ j ≤ n / 2 ∧
    ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem spacing {k a : ℕ} (hk : 0 < k) (ha : 1024 * k ≤ a)
    (ha' : a + 64 * k ≤ 2048 * k) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ^ a ≤ n ∧ n ≤ 2 ^ (a + 64 * k) ∧ HigherBad n) :
    S.card ≤ recordCount := by
  apply middle_spacing hk ha ha'
  intro n hn
  obtain ⟨hl, hu, i, j, hi, hij, hj, hb⟩ := hS n hn
  exact ⟨hl, hu, i, j, hi, lt_of_not_ge (fun h =>
    hb (E699Whole.unbounded_columns n i j h hij hj)), hij, hj, hb⟩

private theorem slices {k r : ℕ} (hk : 0 < k) (hr : r ≤ 16) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ^ (1024 * k) < n ∧ n ≤ 2 ^ (1024 * k + r * (64 * k)) ∧
      HigherBad n) : S.card ≤ r * recordCount := by
  classical
  induction r generalizing S with
  | zero =>
    have he : S = ∅ := eq_empty_of_forall_notMem fun n hn => by
      obtain ⟨hl, hu, -⟩ := hS n hn
      exact hl.not_ge (by simpa using hu)
    simp [he]
  | succ r ih =>
    let a := 1024 * k + r * (64 * k)
    have he : 1024 * k + (r + 1) * (64 * k) = a + 64 * k := by unfold a; ring
    have ha : 1024 * k ≤ a := Nat.le_add_right _ _
    have hu : a + 64 * k ≤ 2048 * k := by
      rw [← he]
      have ht := Nat.mul_le_mul_right (64 * k) hr
      omega
    have h₁ := ih (by omega) (S.filter fun n => n ≤ 2 ^ a) (by
      intro n hn
      obtain ⟨h, h'⟩ := mem_filter.mp hn
      exact ⟨(hS n h).1, h', (hS n h).2.2⟩)
    have h₂ := spacing hk ha hu (S.filter fun n => ¬ n ≤ 2 ^ a) (by
      intro n hn
      obtain ⟨h, h'⟩ := mem_filter.mp hn
      exact ⟨le_of_not_ge h', he ▸ (hS n h).2.1, (hS n h).2.2⟩)
    have heq := card_filter_add_card_filter_not (s := S) (fun n => n ≤ 2 ^ a)
    rw [Nat.succ_mul]
    omega

set_option exponentiation.threshold 2048 in
/-- There are at most 16 times the fixed record count per doubling of the
number of bits. This covers all lower indices i ≥ 4 and every positive row. -/
theorem higher_count (t : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ 2 ^ (1024 * 2 ^ t) ∧ HigherBad n) :
    S.card ≤ 2 ^ 1024 + t * (16 * recordCount) := by
  classical
  induction t generalizing S with
  | zero =>
    have hsub : S ⊆ Icc 1 (2 ^ 1024) := by
      intro n hn
      obtain ⟨hu, i, j, hi, hij, hj, -⟩ := hS n hn
      exact mem_Icc.mpr ⟨by omega, by simpa using hu⟩
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    simp only [zero_mul, add_zero]
    omega
  | succ t ih =>
    let k := 2 ^ t
    have he : 1024 * 2 ^ (t + 1) = 1024 * k + 16 * (64 * k) := by
      unfold k
      rw [pow_succ]
      ring
    have h₁ := ih (S.filter fun n => n ≤ 2 ^ (1024 * k)) (by
      intro n hn
      obtain ⟨h, h'⟩ := mem_filter.mp hn
      exact ⟨h', (hS n h).2⟩)
    have h₂ := slices (by unfold k; positivity : 0 < k) (by decide : 16 ≤ 16)
      (S.filter fun n => ¬ n ≤ 2 ^ (1024 * k)) (by
        intro n hn
        obtain ⟨h, h'⟩ := mem_filter.mp hn
        exact ⟨lt_of_not_ge h', he ▸ (hS n h).1, (hS n h).2⟩)
    have heq := card_filter_add_card_filter_not (s := S) (fun n => n ≤ 2 ^ (1024 * k))
    rw [Nat.succ_mul]
    omega

end Erdos699
