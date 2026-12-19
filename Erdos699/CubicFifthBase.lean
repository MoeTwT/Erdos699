module

public import Erdos699.CubicSlopeNine

/-!
# The three exceptional quintics

The first one comes from the slope 1/5 and the other two from 2/5.
The nonzero linear factors are harmless in the range 3 < j ≤ n/2.
-/

@[expose] public section
namespace Erdos699I3.Quintic
open SlopeElim
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def F (n j : ℤ) : ℤ :=
  (((((-3125 * j +
      (3125*n + 6250)) * j +
      ((-1250*n - 2500)*n - 5625)) * j +
      (((250*n + 1500)*n - 3125)*n + 4500)) * j +
      ((((-25*n - 100)*n - 575)*n + 2800)*n - 2100)) * j +
      (((((1*n + 18)*n - 131)*n + 300)*n - 284)*n + 96))

def G (n j : ℤ) : ℤ :=
  (((((-3125 * j +
      (6250*n + 3125)) * j +
      ((-5000*n - 625)*n - 3750)) * j +
      (((2000*n - 1125)*n - 1250)*n + 3500)) * j +
      ((((-400*n + 275)*n + 1425)*n - 200)*n - 1100)) * j +
      (((((32*n + 51)*n - 1042)*n + 2775)*n - 2788)*n + 972))

def K (n j : ℤ) : ℤ :=
  (((((-3125 * j +
      (6250*n + 0)) * j +
      ((-5000*n + 2500)*n - 625)) * j +
      (((2000*n - 3000)*n + 1250)*n - 250)) * j +
      ((((-400*n + 400)*n + 2800)*n - 5200)*n + 2400)) * j +
      (((((32*n - 224)*n + 608)*n - 800)*n + 512)*n - 128))

theorem F_congr {p n j r t : ℤ} (hn : n ≡ r [ZMOD p]) (hj : j ≡ t [ZMOD p]) :
    F n j ≡ F r t [ZMOD p] := by unfold F; gcongr

theorem G_congr {p n j r t : ℤ} (hn : n ≡ r [ZMOD p]) (hj : j ≡ t [ZMOD p]) :
    G n j ≡ G r t [ZMOD p] := by unfold G; gcongr

theorem K_congr {p n j r t : ℤ} (hn : n ≡ r [ZMOD p]) (hj : j ≡ t [ZMOD p]) :
    K n j ≡ K r t [ZMOD p] := by unfold K; gcongr

private lemma slopeF {n j : ℤ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (h : S 5 3 (10*j-2*(n-1)-5) (n-1) = -64*432*(n-1)^3*(n-1-1)^2) :
    F n j = 0 := by
  apply mul_left_cancel₀ (show -320*(j-2*n+2) ≠ 0 by omega)
  unfold S C₂ C₁ C₀ at h
  unfold F
  linear_combination h

private lemma slopeG {n j : ℤ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (h : S 5 1 (10*j-4*(n-1)-5) (n-1) = -64*63*(n-1)^3*(n-1-1)^2) :
    G n j = 0 := by
  apply mul_left_cancel₀ (show -320*(j-n+1) ≠ 0 by omega)
  unfold S C₂ C₁ C₀ at h
  unfold G
  linear_combination h

private lemma slopeK {n j : ℤ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (h : S 5 1 (10*j-4*(n-1)-5) (n-1) = -64*(-1152)*(n-1)^3*(n-1-1)^2) :
    K n j = 0 := by
  apply mul_left_cancel₀ (show -320*(j-n) ≠ 0 by omega)
  unfold S C₂ C₁ C₀ at h
  unfold K
  linear_combination h

theorem one {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hn : 2^212*5^60 ≤ n) (he : 2^67*5*(Nat.dist (5*j) (1*n))^11 ≤ n^9) :
    F n j = 0 := by
  obtain ⟨ha,hb⟩ := produce_nat (q := 5) (a := 1) hj hjn hg (by decide) (by decide) hn he
  norm_num at ha hb
  exact slopeF (by omega) (by omega) (fifth_one (by omega) ha hb)

theorem two {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hn : 2^212*5^60 ≤ n) (he : 2^67*5*(Nat.dist (5*j) (2*n))^11 ≤ n^9) :
    G n j = 0 ∨ K n j = 0 := by
  obtain ⟨ha,_⟩ := produce_nat (q := 5) (a := 2) hj hjn hg (by decide) (by decide) hn he
  norm_num at ha
  exact (fifth_two ha).imp (slopeG (by omega) (by omega)) (slopeK (by omega) (by omega))

private lemma rows {n k l : ℕ} (hn : n ≠ 0)
    (hd : cpart n ∣ 2^k*3^l) :
    ∃ h u : ℕ, n = 2^h*u ∧ (u ∣ 3^l ∨ u = 3) := by
  have hp := (Nat.prime_two.coprime_iff_not_dvd.mpr (cpart_odd hn)).symm
  have ht := (hp.pow_right k).dvd_of_dvd_mul_left hd
  have he := decomp n
  rcases e3_cases n with h | h
  · rw [h, pow_zero, mul_one] at he
    exact ⟨_, _, he.symm, Or.inl ht⟩
  · have hn3 : ¬ 3 ∣ cpart n :=
      fun h3 => not_nine_dvd_of_e3 hn h (nine_dvd_of_three_dvd_cpart hn h3)
    have hs := (Nat.prime_three.coprime_iff_not_dvd.mpr hn3).symm.pow_right l
    have hw : cpart n = 1 := Nat.eq_one_of_dvd_one (hs.dvd_of_dvd_mul_left
      (show cpart n ∣ 3^l*1 by simpa using ht))
    rw [hw, h, pow_one, mul_one] at he
    exact ⟨_, 3, he.symm, Or.inr rfl⟩

private lemma constant {n j : ℕ} {f : ℤ → ℤ → ℤ}
    (hf : f n j = 0) (hj : cpart n ∣ j)
    (hc : ∀ {p n j r t : ℤ}, n ≡ r [ZMOD p] → j ≡ t [ZMOD p] → f n j ≡ f r t [ZMOD p]) :
    (cpart n : ℤ) ∣ f 0 0 := by
  have hn := cpart_dvd n
  zify at hn hj
  have h := hc (Int.modEq_zero_iff_dvd.mpr hn) (Int.modEq_zero_iff_dvd.mpr hj)
  rw [hf] at h
  exact Int.modEq_zero_iff_dvd.mp h.symm

theorem F_rows {n j : ℕ} (hn : n ≠ 0) (hc : cpart n ∣ j) (hf : F n j = 0) :
    ∃ h u : ℕ, n = 2^h*u ∧ (u = 1 ∨ u = 3) := by
  have h := constant hf hc F_congr
  have hd : cpart n ∣ 2^5*3^1 := by zify; convert h using 1; decide
  obtain ⟨a,u,he,hu⟩ := rows hn hd
  refine ⟨a,u,he,?_⟩
  rcases hu with h | h
  · exact Nat.prime_three.eq_one_or_self_of_dvd u (by simpa using h)
  · exact Or.inr h

theorem G_rows {n j : ℕ} (hn : n ≠ 0) (hc : cpart n ∣ j) (hf : G n j = 0) :
    ∃ h u : ℕ, n = 2^h*u ∧ (u = 1 ∨ u = 3 ∨ u = 9 ∨ u = 27 ∨ u = 81 ∨ u = 243) := by
  have h := constant hf hc G_congr
  have hd : cpart n ∣ 2^2*3^5 := by zify; convert h using 1; decide
  obtain ⟨a,u,he,hu⟩ := rows hn hd
  have hu' : u ∣ 243 := hu.elim id (fun h => h ▸ (by decide : 3 ∣ 243))
  have hh : ∀ v : Fin 244, v.val ∣ 243 →
      v.val = 1 ∨ v.val = 3 ∨ v.val = 9 ∨ v.val = 27 ∨ v.val = 81 ∨ v.val = 243 := by
    decide +kernel
  exact ⟨a,u,he,hh ⟨u, by have := Nat.le_of_dvd (by decide : 0 < 243) hu'; omega⟩ hu'⟩

theorem K_rows {n j : ℕ} (hn : n ≠ 0) (hc : cpart n ∣ j) (hf : K n j = 0) :
    ∃ h u : ℕ, n = 2^h*u ∧ (u = 1 ∨ u = 3) := by
  have h := constant hf hc K_congr
  have hd : cpart n ∣ 2^7*3^0 := by
    zify
    apply dvd_neg.mp
    convert h using 1
    decide
  obtain ⟨a,u,he,hu⟩ := rows hn hd
  exact ⟨a,u,he,hu.imp Nat.eq_one_of_dvd_one id⟩

end Erdos699I3.Quintic
