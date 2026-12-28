module

public import Erdos699.RowAdjacent
import all Erdos699.RowAdjacent

/-!
# Iterating the adjacent-offset obstruction

The quartic product at the unreduced slope is divisible by 24. Taking
account of those factors forces a sixth power of 3 into the third offset.
For each bounded two-adic exponent, an inverse gives a lower bound for
the remaining cofactor. Its fourth power in turn forces a higher power
of 3, so the same inverse can be read at increasing precision.
-/

@[expose] public section
namespace Erdos699.Row.Adjacent

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem fixed_factor {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (hs : 12 ∣ x + y) :
    24 ∣ (x * y) ^ 2 * ((x - 1) * (y - 1)) := by
  apply (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd
  · by_cases h : 2 ∣ x
    · have h4 : 4 ∣ x * y := mul_dvd_mul h (show 2 ∣ y by omega)
      have h16 : 16 ∣ (x * y) ^ 2 := pow_dvd_pow_of_dvd h4 2
      exact ((show 8 ∣ 16 by decide).trans h16).mul_right _
    apply dvd_mul_of_dvd_right
    rcases show (4 ∣ x - 1 ∧ 2 ∣ y - 1) ∨ (2 ∣ x - 1 ∧ 4 ∣ y - 1) by omega with h | h
    · exact mul_dvd_mul h.1 h.2
    · exact mul_dvd_mul h.1 h.2
  · rcases show 3 ∣ x ∨ 3 ∣ x - 1 ∨ 3 ∣ y - 1 by omega with h | h | h
    · exact ((h.mul_right y).trans (dvd_pow_self _ (by decide : 2 ≠ 0))).mul_right _
    · exact (h.mul_right _).mul_left _
    · exact (h.mul_left _).mul_left _

private theorem lift_factor {p k d X Y : ℕ} (hp : p.Prime) (h : X ∣ Y)
    (hx : ¬p ^ (k + 1) ∣ X) (hy : p ^ (k + d) ∣ Y) : X * p ^ d ∣ Y := by
  by_cases hy0 : Y = 0
  · rw [hy0]; exact dvd_zero _
  obtain ⟨u, rfl⟩ := h
  obtain ⟨hx0, hu0⟩ := mul_ne_zero_iff.mp hy0
  have h1 := (hp.pow_dvd_iff_le_factorization hy0).mp hy
  rw [Nat.factorization_mul hx0 hu0, add_apply] at h1
  have h2 := mt (hp.pow_dvd_iff_le_factorization hx0).mpr hx
  exact mul_dvd_mul (dvd_refl X) ((hp.pow_dvd_iff_le_factorization hu0).mpr (by omega))

/-- Uniform sixth power, including rows supported on the small primes alone. -/
theorem six_threes {n i j : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h4 : 4 ∣ n) (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n) : 729 ∣ n - 3 := by
  have h3 := third_power hi hij hj hbad h4 hp
  have hn : 24 ≤ n := by omega
  by_contra hnot
  let X := (n - 1) ^ 3 * (n - 2) ^ 2 * (n - 3)
  let T := (j * (n - j)) ^ 2 * ((j - 1) * (n - j - 1))
  have ht : 24 ∣ T := fixed_factor (by omega) (by omega) (by omega)
  have hd : X ∣ 972 * T := three_dvd hi hij hj hbad (by omega) (Nat.mul_comm n j)
    (small (by omega) (.inl rfl) h4 hp) (small (by omega) (.inr rfl) h4 hp)
    (third_small (k := 5) (by omega) hp hnot)
  have hx2 : ¬2 ^ 3 ∣ X := by
    intro h
    have hc1 := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ n - 1 by omega)).pow_left 3
    have hc3 := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ n - 3 by omega)).pow_left 3
    have h8 : 8 ∣ (n - 2) ^ 2 :=
      (hc1.pow_right 3).dvd_of_dvd_mul_left (hc3.dvd_of_dvd_mul_right h)
    have he := Nat.mod_eq_zero_of_dvd h8
    rw [Nat.pow_mod] at he
    rcases show (n - 2) % 8 = 2 ∨ (n - 2) % 8 = 6 by omega with hu | hu <;>
      rw [hu] at he <;> contradiction
  have hx3 : ¬3 ^ 6 ∣ X * 2 ^ 3 := by
    intro h
    have hc1 := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ n - 1 by omega)).pow_left 6
    have hc2 := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ n - 2 by omega)).pow_left 6
    have hc8 : Nat.Coprime (3 ^ 6) (2 ^ 3) := by decide
    exact hnot (((hc1.pow_right 3).mul_right (hc2.pow_right 2)).dvd_of_dvd_mul_left
      (hc8.dvd_of_dvd_mul_right h))
  have hd' := mul_dvd_mul (dvd_refl 972) ht
  have h8 := lift_factor (k := 2) (d := 3) Nat.prime_two hd hx2
    ((by decide : 2 ^ (2 + 3) ∣ 972 * 24).trans hd')
  have h24 := lift_factor (k := 5) (d := 1) Nat.prime_three h8 hx3
    ((by decide : 3 ^ (5 + 1) ∣ 972 * 24).trans hd')
  have hu : 64 * (n - 1) ^ 3 * ((n - 3) * 24) ≤ 972 * n ^ 4 := by
    apply height (by omega) hij hj (by omega) (Nat.mul_comm n j) (by decide)
    exact dvd_trans (dvd_of_eq (by unfold X; ring)) h24
  have hr := ratio (t := 24) (c := 12) (by decide) hn (by decide)
  rw [show 64 * (n - 1) ^ 3 * ((n - 3) * 24) = 96 * (16 * (n - 1) ^ 3 * (n - 3)) by ring] at hu
  omega


/-- A single inverse modulo `3^72` supplies all four lower bounds. -/
private abbrev Checked (a z : ℕ) : Prop :=
  a % 243 ≠ 1 ∧ (a * z) % 3 ^ 72 = 1 ∧ 7 ≤ z % 3 ^ 8 ∧
    301 ≤ z % 3 ^ 9 ∧ 271826021 ≤ z % 3 ^ 23 ∧ 10 ^ 18 ≤ z % 3 ^ 72

private def inverse (c e : ℕ) : ℕ :=
  ((3 ^ 72 + 1) / 2) ^ e * c % 3 ^ 72

private theorem table_four : ∀ e : Fin 162, 2 ≤ e.val →
    Checked (2 ^ e.val) (inverse 1 e.val) := by
  decide +kernel

private theorem table_five : ∀ e : Fin 139, 2 ≤ e.val →
    Checked (5 * 2 ^ e.val) (inverse ((4 * 3 ^ 72 + 1) / 5) e.val) := by
  decide +kernel

private theorem crt {n a g z k : ℕ} (hn : n = 3 * a * g) (hn0 : 3 ≤ n)
    (hz : (a * z) % 3 ^ 72 = 1) (hk : k ≤ 72) (hd : 3 ^ (k + 1) ∣ n - 3) :
    z % 3 ^ k ≤ g := by
  have hn' : n = 3 * (a * g) := hn.trans (Nat.mul_assoc _ _ _)
  have hu : 3 ^ k ∣ a * g - 1 := by
    rw [hn', pow_succ', show 3 * (a * g) - 3 = 3 * (a * g - 1) by omega] at hd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd
  have hc : 1 ≡ a * g [MOD 3 ^ k] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ a * g)).mpr hu
  have hz' : a * z ≡ 1 [MOD 3 ^ 72] :=
    Eq.trans hz (Nat.mod_eq_of_lt (by decide : 1 < 3 ^ 72)).symm
  have he : z ≡ g [MOD 3 ^ k] := calc
    z ≡ a * g * z [MOD 3 ^ k] := by simpa only [one_mul] using hc.mul_right z
    _ = a * z * g := Nat.mul_right_comm _ _ _
    _ ≡ g [MOD 3 ^ k] := by
      simpa only [one_mul] using (hz'.of_dvd (pow_dvd_pow 3 hk)).mul_right g
  exact (show z % 3 ^ k = g % 3 ^ k from he).trans_le (Nat.mod_le _ _)

/-- From `n = 3*a*g` the adjacent-offset bound forces `g^3 ≤ 3*a`.
The iterated congruences give an incompatible lower bound for `g`. -/
private theorem iteration {n i j a g z : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h4 : 4 ∣ n) (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n)
    (hn : n = 3 * a * g) (hgj : g ∣ j) (ho : ¬2 ∣ g) (ha : a ≤ 5 * 2 ^ 162)
    (hz : Checked a z) : False := by
  obtain ⟨hs, hinv, hu, hv, hw, hx⟩ := hz
  have h6 := six_threes hi hij hj hbad h4 hp
  have hgn : g ∣ n := hn ▸ dvd_mul_left _ _
  have h3 : ¬3 ∣ g := by
    intro h
    have h9 : 9 ∣ n := by
      rw [hn, Nat.mul_assoc]
      exact mul_dvd_mul (dvd_refl 3) (h.mul_left _)
    omega
  have hg : 5 ≤ g := by
    by_contra! h
    have h1 : g = 1 := by omega
    rw [h1, Nat.mul_one] at hn
    omega
  have step (L k : ℕ) (hle : L ≤ g) (hnum : 3 ^ k ≤ 12 * L ^ 4) (hk : k ≤ 72) :
      z % 3 ^ k ≤ g := by
    apply crt hn (by omega) hinv hk
    exact lift_three (t := 24) (c := 12) hi hij hj hbad h4 hp hgn hgj (by decide)
      (by omega) (by decide) (hnum.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)))
  have h7 := hu.trans (step 5 8 hg (by decide) (by decide))
  have h301 := hv.trans (step 7 9 h7 (by decide) (by decide))
  have h271 := hw.trans (step 301 23 h301 (by decide) (by decide))
  have hbig := hx.trans (step 271826021 72 h271 (by decide) (by decide))
  obtain ⟨b, hb⟩ := hgj
  have hq : 0 < 3 * a := Nat.pos_of_mul_pos_right (hn ▸ (by omega : 0 < n) : 0 < 3 * a * g)
  have hslope : 3 * a * j = b * n := by rw [hb, hn]; ring
  have hupp := primorial (by omega) hij hj hbad h4 hp hq hslope
  have hsmall : n ^ 3 ≤ (3 * a) ^ 4 := by
    have hle := Nat.pow_le_pow_left (show n ≤ 2 * (n - 1) by omega) 3
    rw [mul_pow] at hle
    omega
  rw [hn, mul_pow, pow_succ (3 * a) 3] at hsmall
  have hupp' := Nat.le_of_mul_le_mul_left hsmall (pow_pos hq 3)
  have hl := Nat.pow_le_pow_left hbig 3
  omega

set_option maxHeartbeats 210000
set_option Elab.async false

private theorem force {n i j C m : ℕ} (hi : 4 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h4 : 4 ∣ n) (hp : ∀ p : ℕ, p.Prime → p ≤ i → p ∣ n)
    (hC : 3 * C ∣ n) (hco : Nat.Coprime (3 * C) 2) (hc : C ≤ 5) (hm : m ≤ 162)
    (hallow : ∀ e : ℕ, ¬2 ^ (e + 1) ∣ n → allowed n i (3 * (C * 2 ^ e)))
    (htab : ∀ e : Fin m, 2 ≤ e.val → ∃ z, Checked (C * 2 ^ e.val) z) : 2 ^ m ∣ n := by
  let e := n.factorization 2
  have hne : n ≠ 0 := by omega
  have hpow : 2 ^ e ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr le_rfl
  have he : ¬2 ^ (e + 1) ∣ n := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hne]
    exact Nat.not_succ_le_self _
  have he2 : 2 ≤ e := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (show 2 ^ 2 ∣ n from h4)
  by_cases hle : m ≤ e
  · exact (pow_dvd_pow 2 hle).trans hpow
  obtain ⟨z, hz⟩ := htab ⟨e, by omega⟩ he2
  let Q := 3 * (C * 2 ^ e)
  have hd : Q ∣ n := by
    unfold Q
    rw [← Nat.mul_assoc]
    exact (hco.pow_right e).mul_dvd_of_dvd_of_dvd hC hpow
  obtain ⟨g, hg⟩ := hd
  have hQ : 0 < Q := Nat.pos_of_mul_pos_right (hg ▸ (by omega : 0 < n) : 0 < Q * g)
  have hgj : g ∣ j := by
    have hdj : n ∣ Q * j := by
      simpa [Nat.dist_eq_max_sub_min] using
        support (a := 0) (q := 1) (t := 0) hij hj hbad (by omega) (hallow e he) hQ
    rw [hg] at hdj
    exact (Nat.mul_dvd_mul_iff_left hQ).mp hdj
  have ho : ¬2 ∣ g := by
    intro h
    apply he
    rw [hg, pow_succ]
    exact mul_dvd_mul ((dvd_mul_left (2 ^ e) C).mul_left 3) h
  exact (iteration hi hij hj hbad h4 hp hg hgj ho
    (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide) (by omega))) hz).elim

/-- Every exceptional multiple of twelve at index four has at least 162
factors of two. -/
theorem four_lift {n j : ℕ} (hij : 4 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j))
    (h : 12 ∣ n) : 2 ^ 162 ∣ n := by
  have hr := four_class hij hj hbad h
  refine force (C := 1) le_rfl hij hj hbad (by omega) (primes_four h) (by omega)
    (by decide) (by decide) le_rfl ?_ ?_
  · intro e he
    have ht := usable (e := e) (f := 1) (.inl rfl) he (show ¬9 ∣ n by omega)
    rw [show n % 6 = 0 by omega] at ht
    simpa [scale, extra, Nat.mul_comm] using ht
  · intro e he
    exact ⟨inverse 1 e.val, by simpa only [one_mul] using table_four e he⟩

private theorem five_six_lift {n i j : ℕ} (hi : i = 5 ∨ i = 6) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h : 60 ∣ n) (h5 : i = 5 ∨ ¬25 ∣ n) : 2 ^ 139 ∣ n := by
  have hr := five_six_class hi hij hj hbad h
  refine force (C := 5) (by omega) hij hj hbad (by omega) (primes_six (by omega) h)
    (by omega) (by decide) le_rfl (by decide) ?_ ?_
  · intro e he
    rcases hi with rfl | rfl
    · have ht := usable (e := e) (f := 1) (.inr rfl) he (show ¬9 ∣ n by omega)
      rw [show n % 6 = 0 by omega] at ht
      simpa [scale, extra, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using ht
    · have ht := Six.usable (e := e) (f := 1) (g := 1) (.inl rfl) he (show ¬9 ∣ n by omega)
        (show ¬25 ∣ n by omega)
      rw [show n % 30 = 0 by omega] at ht
      simpa [Six.denom, Six.base, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using ht
  · intro e he
    exact ⟨_, table_five e he⟩

/-- The factor of five already present at index five is included in the slope. -/
theorem five_lift {n j : ℕ} (hij : 5 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.gcd (n.choose 5) (n.choose j))
    (h : 60 ∣ n) : 2 ^ 139 ∣ n :=
  five_six_lift (.inl rfl) hij hj hbad h (.inl rfl)

/-- At index six the same conclusion holds unless five occurs twice. -/
theorem six_lift {n j : ℕ} (hij : 6 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 6 ≤ p ∧ p ∣ Nat.gcd (n.choose 6) (n.choose j))
    (h : 60 ∣ n) : 2 ^ 139 ∣ n ∨ 25 ∣ n := by
  by_cases h5 : 25 ∣ n
  · exact Or.inr h5
  exact Or.inl (five_six_lift (.inr rfl) hij hj hbad h (.inr h5))

private theorem residue {n Q : ℕ} (hn : 3 ≤ n) (hQ : Q ∣ n) (h3 : 729 ∣ n - 3)
    (hpos : 0 < Q) (hco : Nat.Coprime Q 729) (he : 3 * Q % 729 = 3) :
    n % (Q * 729) = 3 * Q := by
  have hmod : n ≡ 3 * Q [MOD Q * 729] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
    constructor
    · exact (Nat.mod_eq_zero_of_dvd hQ).trans (Nat.mod_eq_zero_of_dvd (dvd_mul_left Q 3)).symm
    · have h : 3 ≡ n [MOD 729] := (Nat.modEq_iff_dvd' hn).mpr h3
      exact Eq.trans h.symm he.symm
  exact Eq.trans hmod (Nat.mod_eq_of_lt (by omega : 3 * Q < Q * 729))

/-- The first admissible class after combining both prime-power restrictions. -/
theorem four_crt {n j : ℕ} (hij : 4 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j))
    (h : 12 ∣ n) : n % (2 ^ 162 * 729) = 3 * 2 ^ 162 :=
  residue (Q := 2 ^ 162) (by omega) (four_lift hij hj hbad h)
    (six_threes le_rfl hij hj hbad (by omega) (primes_four h))
    (pow_pos (by decide) _) ((show Nat.Coprime 2 729 by decide +kernel).pow_left 162) (by decide +kernel)

/-- At index six the second power of five is the sole additional branch. -/
theorem five_six_crt {n i j : ℕ} (hi : i = 5 ∨ i = 6) (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (h : 60 ∣ n) : n % (5 * 2 ^ 139 * 729) = 15 * 2 ^ 139 ∨ (i = 6 ∧ 25 ∣ n) := by
  by_cases he : i = 6 ∧ 25 ∣ n
  · exact Or.inr he
  have hn : 3 ≤ n := by omega
  have h3 := six_threes (by omega) hij hj hbad (by omega) (primes_six (by omega) h)
  have h2 := five_six_lift hi hij hj hbad h (by omega)
  have hQ := ((show Nat.Coprime 5 2 by decide).pow_right 139).mul_dvd_of_dvd_of_dvd
    ((by decide : 5 ∣ 60).trans h) h2
  left
  rw [show 15 * 2 ^ 139 = 3 * (5 * 2 ^ 139) by rw [← Nat.mul_assoc]]
  exact residue (Q := 5 * 2 ^ 139) hn hQ h3 (by positivity)
    ((show Nat.Coprime 5 729 by decide +kernel).mul_left ((show Nat.Coprime 2 729 by decide +kernel).pow_left 139))
    (by decide +kernel)

end Erdos699.Row.Adjacent
