module

public import Erdos699.RowSix

/-!
# Joint constraints from the first three offsets

For a slope `q * j = a * n`, put `b = q - a`. At offset one a large prime
power divides both `a * b` and `(j-1) * (n-j-1)`. At offset two it divides
either `a * b` or both shifted factors. Hence the same product with weights
two and one absorbs three powers of the first offset and two of the second.
The coprimality of the offsets permits cancellation of the whole quadratic
height of the shifted factors. On even rows the same product absorbs the
third offset once. No reduction of the fraction is required.
-/

@[expose] public section
namespace Erdos699.Row.Adjacent

set_option maxRecDepth 4096

/-- The residues of the two column indices sum to the offset. An endpoint
residue transfers directly to the corresponding numerator of the slope. -/
private theorem labels {n i j q a b t p e : ℕ} (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (ha : q * j = a * n) (hb : q * (n - j) = b * n)
    (ht : 0 < t) (hti : t < i) (hp : p.Prime) (hpi : i ≤ p)
    (hd : p ^ e ∣ n - t) (he : i < p ^ e) :
    ∃ u v : ℕ, u + v = t ∧ p ^ e ∣ j - u ∧ p ^ e ∣ n - j - v ∧
      (u = 0 → p ^ e ∣ a) ∧ (v = 0 → p ^ e ∣ b) := by
  have he0 : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero] at he
    omega
  have hnt : n % p ^ e = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm
      (Nat.mod_eq_of_lt (by omega))
  have hu : j % p ^ e ≤ t := by
    by_contra! h
    apply hbad ⟨p, hp, hpi, Nat.dvd_gcd ?_ ?_⟩
    · apply E699B3.dvd_choose_of_digit hp (by omega) he0
      rw [hnt, Nat.mod_eq_of_lt he]
      exact hti
    · apply E699B3.dvd_choose_of_digit hp (by omega) he0
      rwa [hnt]
  have hc : (p ^ e).Coprime n := by
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hpn
    have h := Nat.dvd_sub hpn ((dvd_pow_self p he0.ne').trans hd)
    rw [show n - (n - t) = t by omega] at h
    exact (not_le_of_gt (hti.trans_le hpi)) (Nat.le_of_dvd ht h)
  let u := j % p ^ e
  have hx : p ^ e ∣ j - u := Nat.dvd_sub_mod _
  have hy : p ^ e ∣ n - j - (t - u) := by
    rw [show n - j - (t - u) = n - t - (j - u) by unfold u; omega]
    exact Nat.dvd_sub hd hx
  refine ⟨u, t - u, Nat.add_sub_of_le hu, hx, hy, ?_, ?_⟩
  · intro h
    rw [h, Nat.sub_zero] at hx
    exact hc.dvd_of_dvd_mul_right (ha ▸ hx.mul_left q : p ^ e ∣ a * n)
  · intro h
    rw [h, Nat.sub_zero] at hy
    exact hc.dvd_of_dvd_mul_right (hb ▸ hy.mul_left q : p ^ e ∣ b * n)

private theorem two_targets {N i B X Y : ℕ} (hs : allowed N i B)
    (h : ∀ p e : ℕ, p.Prime → i ≤ p → p ^ e ∣ N → i < p ^ e →
      p ^ e ∣ X ∧ p ^ e ∣ Y) :
    N ∣ B * X ∧ N ∣ B * Y := by
  have step (p e : ℕ) (hp : p.Prime) (hd : p ^ e ∣ N) : p ^ e ∣ B * X ∧ p ^ e ∣ B * Y := by
    by_cases hm : p < i ∨ p ^ e ≤ i
    · exact ⟨(hs p e hp hd hm).mul_right _, (hs p e hp hd hm).mul_right _⟩
    obtain ⟨hx, hy⟩ := h p e hp (by omega) hd (by omega)
    exact ⟨hx.mul_left _, hy.mul_left _⟩
  exact ⟨(Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p e hp hd => (step p e hp hd).1,
    (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p e hp hd => (step p e hp hd).2⟩

/-- Both offset tests use a single product of degree four in the numerators. -/
theorem joint_dvd {n i j q a b B C : ℕ} (hi : 3 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (ha : q * j = a * n) (hb : q * (n - j) = b * n)
    (hB : allowed (n - 1) i B) (hC : allowed (n - 2) i C) :
    (n - 1) ^ 3 * (n - 2) ^ 2 ∣
      B ^ 3 * C ^ 2 * ((a * b) ^ 2 * ((j - 1) * (n - j - 1))) := by
  have one : n - 1 ∣ B * (a * b) ∧ n - 1 ∣ B * ((j - 1) * (n - j - 1)) := by
    apply two_targets hB
    intro p e hp hpi hd he
    obtain ⟨u, v, huv, hx, hy, hs, ht⟩ := labels hij hj hbad ha hb (by decide) (by omega)
      hp hpi hd he
    rcases show u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(hs rfl).mul_right _, hy.mul_left _⟩
    · exact ⟨(ht rfl).mul_left _, hx.mul_right _⟩
  have two : n - 2 ∣ C * (a * b * (j - 1)) ∧ n - 2 ∣ C * (a * b * (n - j - 1)) := by
    apply two_targets hC
    intro p e hp hpi hd he
    obtain ⟨u, v, huv, hx, hy, hs, ht⟩ := labels hij hj hbad ha hb (by decide) (by omega)
      hp hpi hd he
    by_cases hu : u = 0
    · exact ⟨((hs hu).mul_right _).mul_right _, ((hs hu).mul_right _).mul_right _⟩
    by_cases hv : v = 0
    · exact ⟨((ht hv).mul_left _).mul_right _, ((ht hv).mul_left _).mul_right _⟩
    rw [show u = 1 by omega] at hx
    rw [show v = 1 by omega] at hy
    exact ⟨hx.mul_left _, hy.mul_left _⟩
  have hc : (n - 1).Coprime (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  apply ((hc.pow_left 3).pow_right 2).mul_dvd_of_dvd_of_dvd
  · rw [show (n - 1) ^ 3 = (n - 1) ^ 2 * (n - 1) by ring]
    exact dvd_trans ((mul_dvd_mul (pow_dvd_pow_of_dvd one.1 2) one.2).mul_left (C ^ 2)) (dvd_of_eq (by ring))
  · rw [pow_two (n - 2)]
    exact dvd_trans ((mul_dvd_mul two.1 two.2).mul_left (B ^ 3)) (dvd_of_eq (by ring))

private theorem height {n i j q a D u : ℕ} (hi : 3 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hq : 0 < q) (hs : q * j = a * n) (hD : 0 < D)
    (hw : (n - 1) ^ 3 * (n - 2) ^ 2 * u ∣
      D * ((a * (q - a)) ^ 2 * ((j - 1) * (n - j - 1)))) :
    64 * (n - 1) ^ 3 * u ≤ D * q ^ 4 := by
  let b := q - a
  have ht : q * (n - j) = b * n := by
    unfold b
    rw [Nat.mul_sub, Nat.sub_mul, hs]
  have ha : 0 < a := Nat.pos_of_mul_pos_right (hs ▸ Nat.mul_pos hq (by omega : 0 < j) : 0 < a * n)
  have hb : 0 < b := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hq (by omega : 0 < n-j) : 0 < b * n)
  have hsum : a + b = q := by unfold b at *; omega
  change (n - 1) ^ 3 * (n - 2) ^ 2 * u ∣
    D * ((a * b) ^ 2 * ((j - 1) * (n - j - 1))) at hw
  have h1 : 0 < j - 1 := by omega
  have h2 : 0 < n - j - 1 := by omega
  have hu := Nat.le_of_dvd (by positivity) hw
  have hform : 4 * (a * b) ≤ q ^ 2 := by
    rw [← Nat.mul_assoc, ← hsum]
    exact four_mul_le_sq_add a b
  have hshift : 4 * ((j - 1) * (n - j - 1)) ≤ (n - 2) ^ 2 := by
    rw [← Nat.mul_assoc, show n - 2 = (j - 1) + (n - j - 1) by omega]
    exact four_mul_le_sq_add _ _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < n - 2 by omega) 2)
  calc
    _ = 64 * ((n - 1) ^ 3 * (n - 2) ^ 2 * u) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 64 hu
    _ = D * ((4 * (a * b)) ^ 2 * (4 * ((j - 1) * (n - j - 1)))) := by ring
    _ ≤ D * ((q ^ 2) ^ 2 * (n - 2) ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hform 2) hshift)
    _ = _ := by ring

/-- If `A` and `B` cover the small prime powers of `n-1` and `n-2`,
the denominator has a lower bound of order `n^(3/4)` for fixed budgets. -/
theorem quartic {n i j q a A B : ℕ} (hi : 3 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hq : 0 < q) (hs : q * j = a * n)
    (hA : allowed (n - 1) i A) (hB : allowed (n - 2) i B) (hAp : 0 < A) (hBp : 0 < B) :
    64 * (n - 1) ^ 3 ≤ A ^ 3 * B ^ 2 * q ^ 4 := by
  have ht : q * (n - j) = (q - a) * n := by rw [Nat.mul_sub, Nat.sub_mul, hs]
  simpa only [Nat.mul_one] using height (u := 1) (D := A ^ 3 * B ^ 2) hi hij hj hq hs
    (by positivity) (by rw [Nat.mul_one]; exact joint_dvd hi hij hj hbad hs ht hA hB)

private theorem small {n i t : ℕ} (hn : 2 ≤ n) (ht : t = 1 ∨ t = 2)
    (h4 : 4 ∣ n) (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n) : allowed (n - t) i t := by
  intro p e hpr hd hsmall
  by_cases h0 : e = 0
  · simp [h0]
  have hp0 := hpr.two_le
  have hpe := Nat.le_self_pow h0 p
  have hpt := Nat.dvd_sub (hp p hpr (by omega)) ((dvd_pow_self p h0).trans hd)
  rw [show n - (n - t) = t by omega] at hpt
  have hle := Nat.le_of_dvd (show 0 < t by omega) hpt
  obtain rfl : p = 2 := by omega
  obtain rfl : t = 2 := by omega
  by_cases he : e = 1
  · simp [he]
  have hd4 : 4 ∣ n - 2 := (pow_dvd_pow 2 (show 2 ≤ e by omega)).trans hd
  omega

/-- Uniform conclusion on rows divisible by 4 and every prime up to the
first index. Neither a valuation search nor a slope enumeration is needed. -/
theorem primorial {n i j q a : ℕ} (hi : 3 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h4 : 4 ∣ n) (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n)
    (hq : 0 < q) (hs : q * j = a * n) : 16 * (n - 1) ^ 3 ≤ q ^ 4 := by
  have h := quartic hi hij hj hbad hq hs
    (small (by omega) (.inl rfl) h4 hp) (small (by omega) (.inr rfl) h4 hp)
    (by decide) (by decide)
  omega


/-- On even rows, one more offset can be included at no additional cost
in the degree. Endpoints 0 and 3 contribute a numerator; interior residues
1 and 2 contribute a shifted factor. -/
theorem three_dvd {n i j q a A B C : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (heven : 2 ∣ n) (hs : q * j = a * n)
    (hA : allowed (n - 1) i A) (hB : allowed (n - 2) i B) (hC : allowed (n - 3) i C) :
    (n - 1) ^ 3 * (n - 2) ^ 2 * (n - 3) ∣
      A ^ 3 * B ^ 2 * C * ((a * (q - a)) ^ 2 * ((j - 1) * (n - j - 1))) := by
  let b := q - a
  let T := (a * b) ^ 2 * ((j - 1) * (n - j - 1))
  have ht : q * (n - j) = b * n := by unfold b; rw [Nat.mul_sub, Nat.sub_mul, hs]
  have h12 : (n - 1) ^ 3 * (n - 2) ^ 2 ∣ A ^ 3 * B ^ 2 * T :=
    joint_dvd (by omega) hij hj hbad hs ht hA hB
  have h3 : n - 3 ∣ C * T := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp hd
    by_cases hm : p < i ∨ p ^ e ≤ i
    · exact (hC p e hp hd hm).mul_right _
    obtain ⟨u, v, huv, hx, hy, hu, hv⟩ := labels hij hj hbad hs ht (by decide) (by omega)
      hp (by omega) hd (by omega)
    apply dvd_mul_of_dvd_right
    by_cases hz : u = 0 ∨ v = 0
    · have hab : p ^ e ∣ a * b := hz.elim (fun h => (hu h).mul_right _) (fun h => (hv h).mul_left _)
      exact (hab.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).mul_right _
    rcases show u = 1 ∨ v = 1 by omega with rfl | rfl
    · exact (hx.mul_right _).mul_left _
    · exact (hy.mul_left _).mul_left _
  have h13 : (n - 1).Coprime (n - 3) := by
    rw [show n - 1 = n - 3 + 2 by omega, Nat.coprime_self_add_left]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h23 : (n - 2).Coprime (n - 3) := by
    rw [show n - 2 = n - 3 + 1 by omega, Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  apply ((h13.pow_left 3).mul_left (h23.pow_left 2)).mul_dvd_of_dvd_of_dvd
  · exact dvd_trans (h12.mul_left C) (dvd_of_eq (by unfold T b; ring))
  · exact dvd_trans (h3.mul_left (A ^ 3 * B ^ 2)) (dvd_of_eq (by unfold T b; ring))

/-- Height consequence of the three simultaneous divisibilities. -/
theorem three_offsets {n i j q a A B C : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (heven : 2 ∣ n) (hq : 0 < q) (hs : q * j = a * n)
    (hA : allowed (n - 1) i A) (hB : allowed (n - 2) i B) (hC : allowed (n - 3) i C)
    (hAp : 0 < A) (hBp : 0 < B) (hCp : 0 < C) :
    64 * (n - 1) ^ 3 * (n - 3) ≤ A ^ 3 * B ^ 2 * C * q ^ 4 := by
  exact height (by omega) hij hj hq hs (by positivity)
    (three_dvd hi hij hj hbad heven hs hA hB hC)

private theorem third_small {n i k : ℕ} (hn : 3 ≤ n)
    (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n) (h3 : ¬3 ^ (k + 1) ∣ n - 3) :
    allowed (n - 3) i (3 ^ k) := by
  intro p e hpr hd hsmall
  by_cases h0 : e = 0
  · simp [h0]
  have hpe := Nat.le_self_pow h0 p
  have hpt := Nat.dvd_sub (hp p hpr (by omega)) ((dvd_pow_self p h0).trans hd)
  rw [show n - (n - 3) = 3 by omega] at hpt
  obtain rfl : p = 3 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp hpt
  exact pow_dvd_pow 3 (le_of_not_gt fun h => h3 ((pow_dvd_pow _ h).trans hd))

/-- The full fourth power of every common divisor of the two indices can
be retained, even when it shares factors with the adjacent offsets. -/
theorem cofactor {n i j g k : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h4 : 4 ∣ n) (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n)
    (hgn : g ∣ n) (hgj : g ∣ j) (h3 : ¬3 ^ (k + 1) ∣ n - 3) :
    16 * (n - 1) ^ 3 * (n - 3) * g ^ 4 ≤ 3 ^ k * n ^ 4 := by
  obtain ⟨q, hq⟩ := hgn
  obtain ⟨a, ha⟩ := hgj
  have hq0 : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ (by omega : 0 < n) : 0 < g * q)
  have he : q * j = a * n := by rw [ha, hq]; ring
  have h := three_offsets hi hij hj hbad (by omega) hq0 he
    (small (by omega) (.inl rfl) h4 hp) (small (by omega) (.inr rfl) h4 hp)
    (third_small (by omega) hp h3) (by decide) (by decide) (by positivity)
  have h' : 16 * (n - 1) ^ 3 * (n - 3) ≤ 3 ^ k * q ^ 4 := by
    simp only [one_pow, one_mul, show 2 ^ 2 = (4 : ℕ) by decide] at h
    rw [Nat.mul_assoc 4, Nat.mul_assoc 64] at h
    rw [Nat.mul_assoc 16]
    omega
  refine (Nat.mul_le_mul_right (g ^ 4) h').trans_eq ?_
  rw [hq, mul_pow]
  ring

private theorem ratio {n t c : ℕ} (ht : 0 < t) (hn : t ≤ n)
    (h : c * t ^ 4 < 16 * (t - 1) ^ 3 * (t - 3)) :
    c * n ^ 4 < 16 * (n - 1) ^ 3 * (n - 3) := by
  have hpart (r : ℕ) : (t - r) * n ≤ (n - r) * t := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm t n]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hn) _
  apply Nat.lt_of_mul_lt_mul_right
  calc
    c * n ^ 4 * t ^ 4 = c * t ^ 4 * n ^ 4 := by ring
    _ < 16 * (t - 1) ^ 3 * (t - 3) * n ^ 4 := Nat.mul_lt_mul_of_pos_right h (pow_pos (ht.trans_le hn) _)
    _ = 16 * (((t - 1) * n) ^ 3 * ((t - 3) * n)) := by ring
    _ ≤ 16 * (((n - 1) * t) ^ 3 * ((n - 3) * t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (hpart 1) 3) (hpart 3))
    _ = _ := by ring

/-- Each power of three up to `c * g^4` forces the next power into `n-3`,
where the numerical value of `c` is checked once at the starting row `t`. -/
theorem lift_three {n i j g k t c : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h4 : 4 ∣ n) (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n)
    (hgn : g ∣ n) (hgj : g ∣ j)
    (ht : 0 < t) (hn : t ≤ n) (hc : c * t ^ 4 < 16 * (t - 1) ^ 3 * (t - 3))
    (hk : 3 ^ k ≤ c * g ^ 4) : 3 ^ (k + 1) ∣ n - 3 := by
  by_contra h3
  have hg := Nat.pos_of_dvd_of_pos hgn (ht.trans_le hn)
  apply (Nat.not_lt_of_ge (cofactor hi hij hj hbad h4 hp hgn hgj h3))
  calc
    _ ≤ c * g ^ 4 * n ^ 4 := Nat.mul_le_mul_right _ hk
    _ = c * n ^ 4 * g ^ 4 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (ratio ht hn hc) (pow_pos hg _)

/-- The first CRT restriction uses only 1 as a common divisor. -/
theorem third_power {n i j : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h4 : 4 ∣ n) (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n) :
    27 ∣ n - 3 := by
  have h3 := hp 3 Nat.prime_three (by omega)
  exact lift_three (k := 2) (t := 12) (c := 9) hi hij hj hbad h4 hp (one_dvd _) (one_dvd _)
    (by decide) (by omega) (by decide) (by decide)

private theorem at_zero {n i j p : ℕ} (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hi : 0 < i) (hp : p.Prime) (hip : i < p) (hpn : p ∣ n) : p ∣ j := by
  by_contra hn
  apply hbad ⟨p, hp, hip.le, Nat.dvd_gcd ?_ ?_⟩
  · apply E699B3.dvd_choose_of_digit (e := 1) hp (by omega) (by decide)
    rwa [pow_one, Nat.mod_eq_zero_of_dvd hpn, Nat.mod_eq_of_lt hip]
  · apply E699B3.dvd_choose_of_digit (e := 1) hp (by omega) (by decide)
    rw [pow_one, Nat.mod_eq_zero_of_dvd hpn]
    exact Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hn)

/-- With a prime above the index in the row, the slope has a nontrivial
common factor. The estimate now uses `12 * p^4` in place of 9. -/
theorem large_prime {n i j p k : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h4 : 4 ∣ n) (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n)
    (hpr : p.Prime) (hip : i < p) (hpn : p ∣ n) (hk : 3 ^ k ≤ 12 * p ^ 4) :
    3 ^ (k + 1) ∣ n - 3 := by
  have h3 := third_power hi hij hj hbad h4 hp
  exact lift_three (t := 24) (c := 12) hi hij hj hbad h4 hp hpn
    (at_zero hij hj hbad (by omega) hpr hip hpn) (by decide) (by omega) (by decide) hk

private theorem primes_four {n : ℕ} (h : 12 ∣ n) : ∀ p : ℕ, p.Prime → p ≤ 4 → p ∣ n := by
  intro p hp hle
  exact dvd_trans (show p ∣ 12 by interval_cases p <;> first | decide | contradiction) h

private theorem primes_six {n i : ℕ} (hi : i ≤ 6) (h : 60 ∣ n) :
    ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n := by
  intro p hp hle
  have hp2 := hp.two_le
  have hp6 := hle.trans hi
  exact dvd_trans (show p ∣ 60 by interval_cases p <;> decide) h

/-- For index four, eight of the nine multiples of 12 modulo 108 are impossible. -/
theorem four_class {n j : ℕ} (hij : 4 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j))
    (h : 12 ∣ n) : n % 108 = 84 := by
  have h3 := third_power le_rfl hij hj hbad (by omega) (primes_four h)
  omega

/-- For indices five and six, the corresponding modulus is 540. -/
theorem five_six_class {n i j : ℕ} (hi : i = 5 ∨ i = 6) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h : 60 ∣ n) : n % 540 = 300 := by
  have h3 := third_power (by omega) hij hj hbad (by omega) (primes_six (by omega) h)
  omega

theorem four_large_prime {n j p : ℕ} (hij : 4 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j))
    (h : 12 ∣ n) (hpr : p.Prime) (hip : 4 < p) (hpn : p ∣ n) :
    19683 ∣ n - 3 :=
  large_prime (k := 8) le_rfl hij hj hbad (by omega) (primes_four h) hpr hip hpn
    (le_trans (by decide : 3 ^ 8 ≤ 12 * 5 ^ 4) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hip 4)))

theorem five_six_large_prime {n i j p : ℕ} (hi : i = 5 ∨ i = 6) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h : 60 ∣ n) (hpr : p.Prime) (hip : i < p) (hpn : p ∣ n) :
    59049 ∣ n - 3 := by
  have hp6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬Nat.Prime 6) hpr
  exact large_prime (k := 9) (by omega) hij hj hbad (by omega) (primes_six (by omega) h)
    hpr hip hpn (le_trans (by decide : 3 ^ 9 ≤ 12 * 7 ^ 4)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)))

/-- Below this explicit denominator threshold a candidate row must divide
the denominator budget itself. Otherwise a prime at least five divides both
indices, forcing the row to reach 19686. -/
theorem divides_budget {n i j Q : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h4 : 4 ∣ n) (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n)
    (hQ : allowed n i Q) (hpos : 0 < Q) (hcut : Q ^ 4 < 16 * 19685 ^ 3) :
    n ∣ Q := by
  have hjQ : n ∣ Q * j := by
    simpa [Nat.dist_eq_max_sub_min] using
      support (a := 0) (q := 1) (t := 0) hij hj hbad (by omega) hQ hpos
  have hn : n < 19686 := by
    obtain ⟨a, ha⟩ := hjQ
    rw [Nat.mul_comm n a] at ha
    have hu := primorial (by omega) hij hj hbad h4 hp hpos ha
    by_contra! h
    exact (Nat.not_le_of_lt hcut) ((Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_left (show 19685 ≤ n - 1 by omega) 3)).trans hu)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hpr hd
  by_cases hpi : p < i
  · exact hQ p e hpr hd (.inl hpi)
  by_cases he : e = 0
  · simp [he]
  by_cases hgj : p ∣ j
  · have hpn := (dvd_pow_self _ he).trans hd
    have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hpr
    have h3 := third_power hi hij hj hbad h4 hp
    have h9 := lift_three (t := 24) (c := 12) (k := 8) hi hij hj hbad h4 hp hpn hgj
      (by decide) (by omega) (by decide) (le_trans (by decide : 3 ^ 8 ≤ 12 * 5 ^ 4)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)))
    change 19683 ∣ n - 3 at h9
    omega
  exact ((hpr.coprime_iff_not_dvd.mpr hgj).pow_left e).dvd_of_dvd_mul_right (hd.trans hjQ)

private theorem digit {n i j t p : ℕ} (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hp : p.Prime) (ht : t < i) (hip : i < p) (hn : n % p = t) : j % p ≤ t := by
  by_contra! h
  apply hbad ⟨p, hp, hip.le, Nat.dvd_gcd ?_ ?_⟩
  · apply E699B3.dvd_choose_of_digit (e := 1) hp (by omega) (by decide)
    rwa [pow_one, hn, Nat.mod_eq_of_lt hip]
  · apply E699B3.dvd_choose_of_digit (e := 1) hp (by omega) (by decide)
    rwa [pow_one, hn]

/-- For index four the only remaining row dividing 3072 is 192.
The single prime 191 excludes it. -/
theorem four_power {n j : ℕ} (hij : 4 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j))
    (h : 12 ∣ n) : 2048 ∣ n := by
  have hr := four_class hij hj hbad h
  by_contra h2
  have hQ : allowed n 4 3072 := by
    have ht := usable (e := 10) (f := 1) (.inl rfl) h2 (show ¬9 ∣ n by omega)
    rw [show n % 6 = 0 by omega] at ht
    exact ht
  have hd := divides_budget le_rfl hij hj hbad (by omega) (primes_four h) hQ
    (by decide) (by decide)
  have hn := Nat.le_of_dvd (by decide : 0 < 3072) hd
  have hlist : ∀ u : Fin 29, 108 * u.val + 84 ∣ 3072 → 108 * u.val + 84 = 192 := by
    decide +kernel
  specialize hlist ⟨n / 108, by omega⟩
  change 108 * (n / 108) + 84 ∣ 3072 → 108 * (n / 108) + 84 = 192 at hlist
  rw [show 108 * (n / 108) + 84 = n by omega] at hlist
  obtain rfl := hlist hd
  have hx := digit (p := 191) (t := 1) hij hj hbad (by decide) (by decide) (by decide) (by decide)
  omega

private theorem exclude_1920 {n i j : ℕ} (hi : i = 5 ∨ i = 6) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h : 60 ∣ n) (hQ : allowed n i 1920) : False := by
  have hr := five_six_class hi hij hj hbad h
  have hd := divides_budget (by omega) hij hj hbad (by omega) (primes_six (by omega) h) hQ
    (by decide) (by decide)
  have hn := Nat.le_of_dvd (by decide : 0 < 1920) hd
  have hlist : ∀ u : Fin 4, 540 * u.val + 300 ∣ 1920 → 540 * u.val + 300 = 1920 := by
    decide +kernel
  specialize hlist ⟨n / 540, by omega⟩
  change 540 * (n / 540) + 300 ∣ 1920 → 540 * (n / 540) + 300 = 1920 at hlist
  rw [show 540 * (n / 540) + 300 = n by omega] at hlist
  obtain rfl := hlist hd
  have hx := digit (p := 101) (t := 1) hij hj hbad (by decide) (by omega) (by omega) (by decide)
  have hy := digit (p := 137) (t := 2) hij hj hbad (by decide) (by omega) (by omega) (by decide)
  have hu : j / 137 ≤ 7 := by omega
  generalize he : j / 137 = v at hu
  interval_cases v <;> omega

/-- At index five a single factor of five suffices for the slope budget. -/
theorem five_power {n j : ℕ} (hij : 5 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.gcd (n.choose 5) (n.choose j))
    (h : 60 ∣ n) : 256 ∣ n := by
  have hr := five_six_class (.inl rfl) hij hj hbad h
  by_contra h2
  apply exclude_1920 (.inl rfl) hij hj hbad h
  have ht := usable (e := 7) (f := 1) (.inr rfl) h2 (show ¬9 ∣ n by omega)
  rw [show n % 6 = 0 by omega] at ht
  exact ht

/-- At index six either the two-power is large or five occurs at least twice. -/
theorem six_power {n j : ℕ} (hij : 6 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 6 ≤ p ∧ p ∣ Nat.gcd (n.choose 6) (n.choose j))
    (h : 60 ∣ n) : 256 ∣ n ∨ 25 ∣ n := by
  have hr := five_six_class (.inr rfl) hij hj hbad h
  by_contra! hno
  apply exclude_1920 (.inr rfl) hij hj hbad h
  have ht := Six.usable (e := 7) (f := 1) (g := 1) (.inl rfl) hno.1 (show ¬9 ∣ n by omega) hno.2
  rw [show n % 30 = 0 by omega] at ht
  exact ht

end Erdos699.Row.Adjacent
