module

public import Erdos699.CubicValuation

/-!
# The three residue classes on (n - 2) / 2

This is the conclusion in Plasma AI's "Cubic residue groups" note. For
the outer classes we use a short product identity: if M = AB with A | x,
B | x-1 and 3x(x-1) = 2aM(2M+1), the two positive integers

  D = (3x + 2aM) / A²,      E = (3(x-1) - 2aM) / B²

have product 4a(3-a) = 8. The supplementary law for 2 then gives a
contradiction modulo 16, with no Pell-equation or parity case analysis.
-/

@[expose] public section
namespace Erdos699I3

private lemma divisor_square {h n A : ℕ} (he : n = 2 ^ h) (h3 : 3 ∣ n - 1)
    (hn : 2 ≤ n) (hA : A ∣ n - 2) (ho : Odd A) : A ^ 2 ≡ 1 [MOD 16] := by
  have hmod : n ≡ 1 [MOD 3] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr h3).symm
  have heven : h = 2 * (h / 2) := by
    by_contra h'
    have hm : n ≡ 2 [MOD 3] := by
      rw [he, show h = 2 * (h / 2) + 1 by omega, pow_succ, pow_mul]
      simpa using (((show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow (h / 2)).mul_right 2)
    exact absurd (hm.symm.trans hmod) (by decide)
  have hc : 2 ≡ (2 ^ (h / 2)) ^ 2 [MOD A] := by
    rw [← pow_mul, mul_comm (h / 2), ← heven, ← he]
    exact (Nat.modEq_iff_dvd' hn).mpr hA
  have hcop := (Nat.coprime_two_left.mpr ho).pow_left (h / 2)
  have hjac : jacobiSym 2 A = 1 := by
    have heq : (2 : ℤ) % A = (↑(2 ^ (h / 2) : ℕ) : ℤ) ^ 2 % A := by
      exact_mod_cast (show 2 % A = (2 ^ (h / 2)) ^ 2 % A from hc)
    rw [jacobiSym.mod_left' heq, jacobiSym.sq_one' (by
      rw [Int.gcd_natCast_natCast]; exact hcop)]
  rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight] at hjac
  have h8 : A % 8 = 1 ∨ A % 8 = 7 := by split_ifs at hjac <;> omega
  have hm : A ≡ 1 [MOD 16] ∨ A ≡ 7 [MOD 16] ∨ A ≡ 9 [MOD 16] ∨ A ≡ 15 [MOD 16] := by
    unfold Nat.ModEq; omega
  rcases hm with h | h | h | h <;> exact (h.pow 2).trans (by decide)

private lemma eight_impossible {a M A B D E : ℕ} (ha : a = 1 ∨ a = 2)
    (hm : M % 16 = 15) (hA : A ^ 2 ≡ 1 [MOD 16]) (hB : B ^ 2 ≡ 1 [MOD 16])
    (he : D * E = 8) (hd : A ^ 2 * D = B ^ 2 * E + 3 + 4 * a * M) : False := by
  have heq : D ≡ E + 3 + 4 * a * M [MOD 16] := by
    have ht := (hA.mul_right D).symm
    rw [one_mul, hd] at ht
    exact ht.trans (by simpa using (((hB.mul_right E).add_right 3).add_right (4 * a * M)))
  have hD : D ≤ 8 := Nat.le_of_dvd (by decide) ⟨E, he.symm⟩
  unfold Nat.ModEq at heq
  rcases ha with rfl | rfl <;> interval_cases D <;> omega

private lemma outer_identity {a M x A B : ℕ} (ha : a = 1 ∨ a = 2)
    (hm : M % 16 = 15) (hx : 1 ≤ x) (hx' : x ≤ 2 * M + 1)
    (hAB : A * B = M) (hAx : A ∣ x) (hBx : B ∣ x - 1)
    (hA : A ^ 2 ≡ 1 [MOD 16]) (hB : B ^ 2 ≡ 1 [MOD 16])
    (he : 3 * (x * (x - 1)) = 2 * a * M * (2 * M + 1)) : False := by
  let y := x - 1
  have hxy : x = y + 1 := by dsimp [y]; omega
  have ht : 3 * (x * y) = 2 * a * M * (2 * M + 1) := he
  have hy : 2 * a * M ≤ 3 * y := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x by omega)
    exact (Nat.mul_le_mul_left _ hx').trans_eq (by rw [← ht]; ring)
  let U := 3 * x + 2 * a * M
  let V := 3 * y - 2 * a * M
  have hv : V + 2 * a * M = 3 * y := Nat.sub_add_cancel hy
  have hU : A ^ 2 ∣ U := by
    have hh : U = 3 * x ^ 2 - 4 * a * M ^ 2 := by
      apply Nat.eq_sub_of_add_eq
      unfold U
      rw [hxy] at ht ⊢
      linarith only [ht]
    rw [hh]
    exact Nat.dvd_sub ((pow_dvd_pow_of_dvd hAx 2).mul_left _)
      ((pow_dvd_pow_of_dvd (show A ∣ M from ⟨B, hAB.symm⟩) 2).mul_left _)
  have hV : B ^ 2 ∣ V := by
    have hh : V = 4 * a * M ^ 2 - 3 * y ^ 2 := by
      apply Nat.eq_sub_of_add_eq
      rw [hxy] at ht
      linarith only [ht, hv]
    rw [hh]
    exact Nat.dvd_sub ((pow_dvd_pow_of_dvd (show B ∣ M by rw [← hAB]; exact Nat.dvd_mul_left _ _) 2).mul_left _)
      ((pow_dvd_pow_of_dvd hBx 2).mul_left _)
  have huv : U * V = 8 * M ^ 2 := by
    unfold U
    rw [hxy] at ht ⊢
    rcases ha with rfl | rfl <;>
      nlinarith only [ht, hv, congrArg (fun z => z * y) hv, congrArg (fun z => z * M) hv]
  obtain ⟨D, hD⟩ := hU
  obtain ⟨E, hE⟩ := hV
  have hde : D * E = 8 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < M ^ 2 from Nat.pow_pos (by omega))
    rw [mul_comm _ 8, ← huv, hD, hE, ← hAB]
    ring
  apply eight_impossible ha hm hA hB hde
  rw [← hD, ← hE]
  unfold U
  linarith only [hxy, hv]

private lemma outer_required {n x M u h : ℕ} (hn : n = 2 ^ h * u) (ho : Odd u)
    (hm : M % 16 = 15) (hM : 2 * M = n - 2)
    (hx : 3 < x) (hx' : x + 3 < n) (hu : u ∣ 3 * x)
    (hL : n - 1 ∣ 3 * (x * (x - 1))) : ¬ M ∣ x * (x - 1) := by
  intro hbad
  have hMo : Odd M := Nat.odd_iff.mpr (by omega)
  have h2 : 2 ∣ x * (x - 1) := by
    rcases (show 2 ∣ x ∨ 2 ∣ x - 1 by omega) with h | h
    · exact h.mul_right _
    · exact h.mul_left _
  have hS : n - 2 ∣ x * (x - 1) :=
    hM ▸ (Nat.coprime_two_left.mpr hMo).mul_dvd_of_dvd_of_dvd h2 hbad
  have hLS : (n - 1).Coprime (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have hlow : 0 < x * (x - 1) := Nat.mul_pos (by omega) (by omega)
  have hhigh : x * (x - 1) < (n - 1) * (n - 2) :=
    Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have h3 : 3 ∣ n - 1 := by
    by_contra h3'
    have hh := (Nat.prime_three.coprime_iff_not_dvd.mpr h3').symm.dvd_of_dvd_mul_left hL
    exact hhigh.not_ge (Nat.le_of_dvd hlow (hLS.mul_dvd_of_dvd_of_dvd hh hS))
  obtain ⟨a, ha⟩ := hLS.mul_dvd_of_dvd_of_dvd hL (hS.mul_left 3)
  have ha' : a = 1 ∨ a = 2 := by
    have hlt : a < 3 := by
      apply Nat.lt_of_mul_lt_mul_left (a := (n - 1) * (n - 2))
      rw [← ha, mul_comm _ 3]
      exact Nat.mul_lt_mul_of_pos_left hhigh (by decide)
    have hpos : a ≠ 0 := by intro hz; rw [hz, mul_zero] at ha; omega
    omega
  have hun : u ∣ n := ⟨2 ^ h, by rw [mul_comm]; exact hn⟩
  have hc1 : u.Coprime (n - 1) := by
    apply Nat.Coprime.of_dvd_left hun
    rw [Nat.coprime_self_sub_right (by omega : 1 ≤ n)]
    exact Nat.coprime_one_right _
  have hc2 : u.Coprime (n - 2) := by
    have hd := Nat.dvd_sub ((Nat.gcd_dvd_left u (n - 2)).trans hun)
      (Nat.gcd_dvd_right u (n - 2))
    rw [show n - (n - 2) = 2 by omega] at hd
    have hh := Nat.dvd_gcd (Nat.gcd_dvd_left u (n - 2)) hd
    rw [(Nat.coprime_two_right.mpr ho).gcd_eq_one] at hh
    exact Nat.eq_one_of_dvd_one hh
  have hua : u ∣ a := by
    apply (hc1.mul_right hc2).dvd_of_dvd_mul_left
    rw [← ha, ← mul_assoc]
    exact hu.mul_right _
  have hu1 : u = 1 := by
    have := Nat.le_of_dvd (show 0 < a by omega) hua
    have := Nat.odd_iff.mp ho
    omega
  rw [hu1, mul_one] at hn
  let A := M.gcd x
  let B := M.gcd (x - 1)
  have hcop : x.Coprime (x - 1) := by
    rw [Nat.coprime_self_sub_right (by omega : 1 ≤ x)]
    exact Nat.coprime_one_right _
  have hab : A * B = M := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hbad
  have hsquare : ∀ z : ℕ, z ∣ M → z ^ 2 ≡ 1 [MOD 16] := by
    intro z hz
    apply divisor_square hn h3 (by omega)
    · rw [← hM]
      exact hz.mul_left _
    · exact Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr hMo).of_dvd_left hz)
  refine outer_identity ha' hm (by omega : 1 ≤ x) (by omega) hab (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_right _ _) (hsquare _ (Nat.gcd_dvd_left _ _))
    (hsquare _ (Nat.gcd_dvd_left _ _)) ?_
  rw [ha, show n - 1 = 2 * M + 1 by omega, ← hM]
  ring

private lemma middle_required {n j c M : ℕ} (hn : n = j + c) (hj : 3 < j) (hc : j < c)
    (hm : M % 16 = 15) (hM : 2 * M = n - 2) (hL : n - 1 ∣ 3 * (j * c)) :
    ¬ M ∣ j * c := by
  intro hbad
  have hcop : (n - 1).Coprime M := by
    apply Nat.Coprime.of_dvd_right (show M ∣ n - 2 by rw [← hM]; exact Nat.dvd_mul_left _ _)
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  obtain ⟨a, ha⟩ := hcop.mul_dvd_of_dvd_of_dvd hL (hbad.mul_left 3)
  have hq : 3 * (j * c) < (n - 1) * M * 2 := by
    rw [show n - 1 = 2 * M + 1 by omega]
    have hsum : j + c = 2 * M + 2 := by omega
    have hd : 4 * (j * c) ≤ (2 * M + 2) ^ 2 := by
      rw [← hsum]
      zify
      nlinarith only [sq_nonneg ((j : ℤ) - c)]
    nlinarith only [hd, show 15 ≤ M by omega]
  have ha1 : a = 1 := by
    rw [ha] at hq
    have hlt := Nat.lt_of_mul_lt_mul_left hq
    have hp : 0 < j * c := Nat.mul_pos (by omega) (by omega)
    have : a ≠ 0 := by intro hz; rw [hz, mul_zero] at ha; omega
    omega
  rw [ha1, mul_one] at ha
  have hm8 : (n - 1) * M ≡ 7 * 7 [MOD 8] :=
    (show n - 1 ≡ 7 [MOD 8] by unfold Nat.ModEq; omega).mul
      (show M ≡ 7 [MOD 8] by unfold Nat.ModEq; omega)
  rw [← ha] at hm8
  have hf := ((show j ≡ j % 8 [MOD 8] from (Nat.mod_mod _ _).symm).mul
    (show c ≡ c % 8 [MOD 8] from (Nat.mod_mod _ _).symm)).mul_left 3
  have hh := hf.symm.trans hm8
  have hh' : c % 8 = (8 - j % 8) % 8 := by omega
  rw [hh'] at hh
  have ht := Nat.mod_lt j (by decide : 0 < 8)
  interval_cases j % 8 <;> contradiction


private lemma pick_group {M a b : ℕ} (h : M ∣ a * b) (hn : ¬M ∣ b) :
    ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ∣ a :=
  Nat.Prime.not_coprime_iff_dvd.mp fun hc => hn (hc.dvd_of_dvd_mul_left h)

/-- Each label 0, 1 and 2 occurs at an odd prime in the second neighbor. -/
theorem i3_all_labels {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∀ t : ℕ, t ≤ 2 → ∃ p : ℕ, p.Prime ∧ p ∣ (n - 2) / 2 ∧ p ∣ j - t := by
  obtain ⟨-, hj', h1, h2⟩ := i3_constraints hj hjn hg
  have h18 := i3_two_power hj hjn hg
  let M := (n - 2) / 2
  let c := n - j
  have hm : M % 16 = 15 := by dsimp [M]; omega
  have hM : 2 * M = n - 2 := by dsimp [M]; omega
  have hM' : M ∣ n - 2 := by rw [← hM]; exact Nat.dvd_mul_left _ _
  have hc : j + c = n := by dsimp [c]; omega
  have h0 : n ≠ 0 := by omega
  obtain ⟨h, u, ho, hn⟩ := Nat.exists_eq_two_pow_mul_odd h0
  have hu : u ∣ n := ⟨2 ^ h, by rw [mul_comm]; exact hn⟩
  have huj : u ∣ 3 * j := by
    have hd : u ∣ 3 ^ e3 n * cpart n := by
      apply ((Nat.coprime_two_right.mpr ho).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
      rwa [← mul_assoc, decomp]
    have ht : cpart n ∣ j := by
      simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
    exact hd.trans (Nat.mul_dvd_mul (by simpa using (pow_dvd_pow 3 (e3_le n))) ht)
  have huc : u ∣ 3 * c := by
    apply (Nat.dvd_add_right huj).mp
    rw [← mul_add, hc]
    exact hu.mul_left _
  have h1jc : n - 1 ∣ 3 * (j * c) := by
    apply (Nat.dvd_add_left h1).mp
    rw [← mul_add, ← mul_add, show c + (j - 1) = n - 1 by omega]
    exact (Nat.dvd_mul_left _ _).mul_left _
  have h1c : n - 1 ∣ 3 * (c * (c - 1)) := by
    apply (Nat.dvd_add_left h1jc).mp
    rw [← mul_add, mul_comm j c, ← mul_add, show c - 1 + j = n - 1 by omega]
    exact (Nat.dvd_mul_left _ _).mul_left _
  have hmul : M ∣ j * (j - 1) * (j - 2) := (hM'.mul_left _).trans h2
  have haj : M ∣ j * c * (j - 1) := by
    apply (Nat.dvd_add_left hmul).mp
    rw [mul_right_comm j c, ← mul_add, show c + (j - 2) = n - 2 by omega]
    exact hM'.mul_left _
  have hac : M ∣ j * c * (c - 1) := by
    apply (Nat.dvd_add_left haj).mp
    rw [← mul_add, show c - 1 + (j - 1) = n - 2 by omega]
    exact hM'.mul_left _
  intro t ht
  interval_cases t
  · rw [mul_assoc] at hac
    exact pick_group hac (outer_required hn ho hm hM (by omega : 3 < c) (by omega) huc h1c)
  · rw [mul_comm (j * c)] at haj
    exact pick_group haj (middle_required hc.symm hj (by omega) hm hM h1jc)
  · rw [mul_comm (j * (j - 1))] at hmul
    exact pick_group hmul (outer_required hn ho hm hM hj (by omega) huj h1)

/-- In particular (n - 2) / 2 has at least three distinct prime divisors. -/
theorem i3_three_primes {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    3 ≤ ((n - 2) / 2).primeFactors.card := by
  have h := i3_all_labels hj hjn hg
  obtain ⟨p, hp, hpm, hpj⟩ := h 0 (by decide)
  obtain ⟨q, hq, hqm, hqj⟩ := h 1 (by decide)
  obtain ⟨r, hr, hrm, hrj⟩ := h 2 (by decide)
  have h4 := (i3_constraints hj hjn hg).1
  have hm : (n - 2) / 2 ≠ 0 := by omega
  have hpq : p ≠ q := by
    rintro rfl
    have hd := Nat.dvd_sub hpj hqj
    rw [show j - 0 - (j - 1) = 1 by omega] at hd
    exact hp.not_dvd_one hd
  have hqr : q ≠ r := by
    rintro rfl
    have hd := Nat.dvd_sub hqj hrj
    rw [show j - 1 - (j - 2) = 1 by omega] at hd
    exact hq.not_dvd_one hd
  have hpr : p ≠ r := by
    rintro rfl
    have hd := Nat.dvd_sub hpj hrj
    rw [show j - 0 - (j - 2) = 2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    rw [show p = 2 by omega] at hpm
    omega
  have hs : ({p, q, r} : Finset ℕ) ⊆ ((n - 2) / 2).primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩, Nat.mem_primeFactors.mpr ⟨hq, hqm, hm⟩,
      Nat.mem_primeFactors.mpr ⟨hr, hrm, hm⟩⟩
  simpa [hpq, hqr, hpr] using Finset.card_le_card hs

end Erdos699I3
