module

public import Erdos699.CubicFifthLocal
public import Erdos699.CubicFifthCases
public import Erdos699.CubicFifthRoot

/-!
# Excluding all three exceptional quintics

These exclusions have no row cutoff. The lower bound on the row in the
slope theorem comes from the separate polynomial height estimates.
-/

@[expose] public section
namespace Erdos699I3
namespace Quintic

private lemma nat_residue {n r p : ℕ} (h : (n:ℤ) ≡ (r:ℤ) [ZMOD p]) :
    n ≡ r [MOD p] := Int.natCast_modEq_iff.mp h

private lemma constraints {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    cpart n ∣ j ∧ (n:ℤ)-1 ∣ 3*((j:ℤ)*(j-1)) ∧ (n:ℤ)-2 ∣ (j:ℤ)*(j-1)*(j-2) := by
  obtain ⟨_,_,h1,h2⟩ := i3_constraints hj hjn hg
  have ht := (Nat.dvd_mul_left (n-2) (n-1)).trans h2
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega,
    show 1 ≤ j by omega] at h1 ht
  refine ⟨?_,h1,ht⟩
  simpa using cpart_dvd_prod (k := 0) (by decide) (by omega) (show j ≤ n by omega) hg

theorem no_F {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    F n j ≠ 0 := by
  intro hf
  obtain ⟨hc,h1,h2⟩ := constraints hj hjn hg
  obtain ⟨h,u,he,hu⟩ := F_rows (by omega : n ≠ 0) hc hf
  rcases F_local (by omega : 2 < (n:ℤ)) h1 h2 hf with hn | hn
  · have hr : n ≡ 601 [MOD 625] := nat_residue (by norm_num; exact hn)
    rcases hu with rfl | rfl
    · exact F_1_1 he hr hf
    · exact F_1_3 he hr hf
  · have hr : n ≡ 2002 [MOD 3125] := nat_residue (by norm_num; exact hn)
    rcases hu with rfl | rfl
    · exact F_2_1 he hr hf
    · exact F_last hj he (F_2_3 he hr) hf

theorem no_G {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    G n j ≠ 0 := by
  intro hf
  obtain ⟨hc,h1,h2⟩ := constraints hj hjn hg
  obtain ⟨h,u,he,hu⟩ := G_rows (by omega : n ≠ 0) hc hf
  rcases G_local (by omega : 2 < (n:ℤ)) h1 h2 hf with hn | hn
  · have hr : n ≡ 51 [MOD 625] := nat_residue (by norm_num; exact hn)
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact G_1_1 he hr hf
    · exact G_1_3 he hr hf
    · exact G_1_9 he hr hf
    · exact G_1_27 he hr hf
    · exact G_1_81 he hr hf
    · exact G_1_243 he hr hf
  · have hr : n ≡ 2252 [MOD 3125] := nat_residue (by norm_num; exact hn)
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact G_2_1 he hr hf
    · exact G_2_3 he hr hf
    · exact G_2_9 he hr hf
    · exact G_2_27 he hr hf
    · exact G_2_81 he hr hf
    · exact G_2_243 he hr hf

theorem no_K {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    K n j ≠ 0 := by
  intro hf
  obtain ⟨hc,h1,h2⟩ := constraints hj hjn hg
  obtain ⟨h,u,he,hu⟩ := K_rows (by omega : n ≠ 0) hc hf
  rcases K_local (by omega : 2 < (n:ℤ)) h1 h2 hf with hn | hn
  · have hr : n ≡ 326 [MOD 625] := nat_residue (by norm_num; exact hn)
    rcases hu with rfl | rfl
    · exact K_1_1 he hr hf
    · exact K_1_3 he hr hf
  · have hr : n ≡ 502 [MOD 3125] := nat_residue (by norm_num; exact hn)
    rcases hu with rfl | rfl
    · exact K_2_1 he hr hf
    · exact K_2_3 he hr hf

end Quintic

set_option exponentiation.threshold 1536 in
/-- Uniform separation from every rational slope, with no parity,
exceptional-slope or coprimality hypotheses. -/
theorem i3_slope_nine_elevenths {n j q a : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hq : 1 ≤ q) (haq : 2*a ≤ q) (hn : 2^212*q^60 ≤ n) :
    n^9 < 2^67*q*(Nat.dist (q*j) (a*n))^11 := by
  by_cases h5a : 5*a = q
  · have hn' : 2^212*5^60 ≤ n := le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : 5 ≤ q) 60)) hn
    apply SlopeElim.scale (l := 1) (k := a) (by decide) (by simp) h5a.symm _ hq
    by_contra! he
    exact Quintic.no_F hj hjn hg (Quintic.one hj hjn hg hn' he)
  by_cases h5b : 5*a = 2*q
  · have hn' : 2^212*5^60 ≤ n := le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : 5 ≤ q) 60)) hn
    apply SlopeElim.scale (l := 2) (k := a/2) (by decide) (by omega) (by omega) _ hq
    by_contra! he
    exact (Quintic.two hj hjn hg hn' he).elim (Quintic.no_G hj hjn hg) (Quintic.no_K hj hjn hg)
  exact i3_generic_nine_elevenths hj hjn hg hq haq hn h5a h5b

/-- The resulting uniform lower bound on the remainder of every active prime power. -/
theorem i3_digit_nine_elevenths {n j p k : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hp : p.Prime) (hne : p ≠ 2) (hactive : p ∣ n.choose 3)
    (hq : 1 ≤ n / p ^ k) (hn : 2 ^ 212 * (n / p ^ k) ^ 60 ≤ n) :
    n ^ 9 < 2 ^ 67 * (n / p ^ k) * ((n / p ^ k) * (n % p ^ k)) ^ 11 := by
  let P := p ^ k
  let q := n / P
  let a := j / P
  have hP : 0 < P := pow_pos hp.pos _
  have haq : 2 * a ≤ q := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self j P)).trans hjn
  have hnd : ¬ p ∣ n.choose j := fun h => hne (hg p hp (Nat.dvd_gcd hactive h))
  have hr : j % P ≤ n % P :=
    digit_lemma hp (Nat.mod_le n P) (Nat.mod_lt n hP) (Nat.dvd_sub_mod n) (by omega) hnd
  have hdist : Nat.dist (q * j) (a * n) ≤ q * (n % P) := by
    have hj' : q * j = q * (P * a) + q * (j % P) := by
      rw [← mul_add, show P * a + j % P = j from Nat.div_add_mod j P]
    have hn' : a * n = q * (P * a) + a * (n % P) := by
      rw [show q * (P * a) = a * (P * q) by ring, ← mul_add,
        show P * q + n % P = n from Nat.div_add_mod n P]
    rw [hj', hn', Nat.dist_eq_max_sub_min]
    have hs := Nat.mul_le_mul_left q hr
    have ht := Nat.mul_le_mul_right (n % P) (show a ≤ q by omega)
    omega
  exact (i3_slope_nine_elevenths hj hjn hg hq haq hn).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdist 11))

end Erdos699I3
