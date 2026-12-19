module

public import Erdos699.CubicSlopeHeight
public import Erdos699.CubicSlopeResultant
public import Erdos699.CubicSlope

/-!
# Nine-elevenths separation away from the two fifths

The two exact integer cancellation identities reduce all slopes to the
center, quarters, thirds, and fifths. The first three are already covered.
The final two lemmas here describe the remaining equations at the fifths.
-/

@[expose] public section
namespace Erdos699I3
namespace SlopeElim
set_option exponentiation.threshold 1536

theorem produce {n j m a : ℤ} (hj : 3 < j) (hjn : 2*j < n)
    (h1 : n-1 ∣ 3*(j*(j-1))) (h2 : n-2 ∣ j*(j-1)*(j-2))
    (hm : 1 ≤ m) (ha : 0 ≤ a) (ha' : 2*a ≤ m)
    (hn : 2^212*m^60 ≤ n) (hd : n^2 < 8*|m*j-a*n|^3)
    (he : 2^67*m*|m*j-a*n|^11 ≤ n^9) :
    A m (m-2*a) (2*m*j-2*a*(n-1)-m) (n-1) = 0 ∧
    B m (m-2*a) (2*m*j-2*a*(n-1)-m) (n-1) = 0 := by
  let b := m-2*a
  let x := 2*m*j-2*a*(n-1)-m
  let d := |m*j-a*n|
  have hm0 : 0 < m := by omega
  have hbig : 2^211*m^60 ≤ n := le_trans (mul_le_mul_of_nonneg_right (by decide) (by positivity)) hn
  have hmd : m ≤ d := by
    have hh : 8*m^3 ≤ n := le_trans (by gcongr <;> norm_num) hbig
    have hs : n ≤ n^2 := by simpa using pow_le_pow_right₀ (by omega : 1 ≤ n) (by decide : (1:ℕ) ≤ 2)
    by_contra! h
    have hv := pow_le_pow_left₀ (show 0 ≤ d by unfold d; positivity) h.le 3
    unfold d at hv
    linarith only [hv, hh, hs, hd]
  have hb : |b| ≤ m := by unfold b; rw [abs_le]; omega
  have hxd : d ≤ |x| ∧ |x| ≤ 3*d := by
    have h := abs_add_le x b
    have h' := abs_sub (2*(m*j-a*n)) b
    rw [show x+b = 2*(m*j-a*n) by unfold x b; ring, abs_mul, abs_of_pos (by decide : (0:ℤ)<2)] at h
    rw [show 2*(m*j-a*n)-b = x by unfold x b; ring, abs_mul, abs_of_pos (by decide : (0:ℤ)<2)] at h'
    unfold d at *
    omega
  have hc : 2^210*m^60 ≤ n-1 := by
    have hv : 0 < m^60 := by positivity
    omega
  have hl : (n-1)^2 ≤ 8*|x|^3 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ d by unfold d; positivity) hxd.1 3
    unfold d at hh
    linarith only [hh, hd, show 1 ≤ n by omega]
  have hu : 2^42*m*|x|^11 ≤ (n-1)^9 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxd.2 11) hm0.le
    have hv := pow_le_pow_left₀ (by omega : 0 ≤ 2*n) (show 2*n ≤ 3*(n-1) by omega) 9
    unfold d at hh
    linarith only [hh, hv, he, show 0 ≤ m*|m*j-a*n|^11 by positivity]
  have hr : R m b x (n-1) = 0 := by
    unfold R
    rw [show n-1-1 = n-2 by ring]
    by_contra hne
    have hv := EvenSlope.value_bound hj hjn h1 h2 hm0 (by omega : 0 ≤ 2*a) ha' hbig hne
    rw [show 2*m*j-2*a*n = 2*(m*j-a*n) by ring, abs_mul, abs_of_pos (by decide : (0:ℤ)<2)] at hv
    linarith only [hv, he, show 0 ≤ m*|m*j-a*n|^11 by positivity]
  have hs : (n-1)^3*(n-1-1)^2 ∣ 27*S m b x (n-1) := by
    obtain ⟨hd',hz'⟩ := EvenSlope.arithmetic (m := m) (a := 2*a) rfl rfl rfl h1 h2
    apply quotient
    · rwa [show n-1 = 1+(n-2) by ring]
    · rwa [show n-1-1 = n-2 by ring]
  exact equations hm (by omega) hb (hmd.trans hxd.1) hc hl hu hs hr

theorem produce_nat {n j q a : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hq : 1 ≤ q) (haq : 2*a ≤ q) (hn : 2^212*q^60 ≤ n)
    (he : 2^67*q*(Nat.dist (q*j) (a*n))^11 ≤ n^9) :
    let b := (q:ℤ)-2*a
    let x := 2*(q:ℤ)*j-2*a*((n:ℤ)-1)-q
    A q b x (n-1) = 0 ∧ B q b x (n-1) = 0 := by
  obtain ⟨_, hlt, h1, h2⟩ := i3_constraints hj hjn hg
  have ht := (Nat.dvd_mul_left (n-2) (n-1)).trans h2
  have hn0 : 2^18*q^6 ≤ n := le_trans (by gcongr <;> norm_num) hn
  have hd := i3_rational_bound hj hjn hg hq haq hn0
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega, show 1 ≤ j by omega]
    at hj hlt h1 ht hq haq hn hd he
  rw [EvenSlope.cast_dist, Nat.cast_mul, Nat.cast_mul] at hd he
  exact produce hj hlt h1 ht hq (by omega) haq hn hd he

theorem scale {n j q a k l : ℕ} (hl : 1 ≤ l) (ha : a = l*k) (hq : q = 5*k)
    (h : n^9 < 2^67*5*(Nat.dist (5*j) (l*n))^11) (hp : 1 ≤ q) :
    n^9 < 2^67*q*(Nat.dist (q*j) (a*n))^11 := by
  have hk : 1 ≤ k := by omega
  have hd : Nat.dist (5*j) (l*n) ≤ Nat.dist (q*j) (a*n) := by
    rw [hq, ha, show 5*k*j = k*(5*j) by ring, show l*k*n = k*(l*n) by ring, Nat.dist_mul_left]
    exact Nat.le_mul_of_pos_left _ hk
  have _ := hl
  exact h.trans_le (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hd _))

private lemma smaller {n j q a k : ℕ} (ha : 1 ≤ a) (hq : q = k*a)
    (h : n^9 < 2^67*k*(Nat.dist (k*j) n)^11) :
    n^9 < 2^67*q*(Nat.dist (q*j) (a*n))^11 := by
  have hd : Nat.dist (k*j) n ≤ Nat.dist (q*j) (a*n) := by
    rw [hq, show k*a*j = a*(k*j) by ring, Nat.dist_mul_left]
    exact Nat.le_mul_of_pos_left _ ha
  have hm : k ≤ q := hq.symm ▸ Nat.le_mul_of_pos_right k ha
  exact h.trans_le (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hd _))

end SlopeElim

set_option exponentiation.threshold 1536 in
/-- Every slope except the two fifths satisfies a nine-elevenths gap.
There is no parity or lowest-terms requirement. -/
theorem i3_generic_nine_elevenths {n j q a : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hq : 1 ≤ q) (haq : 2*a ≤ q) (hn : 2^212*q^60 ≤ n)
    (h5a : 5*a ≠ q) (h5b : 5*a ≠ 2*q) :
    n^9 < 2^67*q*(Nat.dist (q*j) (a*n))^11 := by
  have hn' : 2^212 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity : 0 < q^60)).trans hn
  by_cases h2a : 2*a = q
  · apply SlopeElim.smaller (by omega) h2a.symm
    have h := i3_even_slope (q := 2) (a := 1) hj hjn hg (by decide) (by decide)
      (by decide) (by omega)
    rw [one_mul] at h
    exact h.trans_le (Nat.mul_le_mul_right _ (by decide))
  by_cases h3a : 3*a = q
  · apply SlopeElim.smaller (by omega) h3a.symm
    have hq3 := Nat.pow_le_pow_left (by omega : 3 ≤ q) 60
    exact (i3_third_slope hj hjn hg (by omega)).trans_le (Nat.mul_le_mul_right _ (by decide))
  by_cases h4a : 4*a = q
  · apply SlopeElim.smaller (by omega) h4a.symm
    have hq4 := Nat.pow_le_pow_left (by omega : 4 ≤ q) 60
    have h := i3_even_slope (q := 4) (a := 1) hj hjn hg (by decide) (by decide)
      (by decide) (by omega)
    rw [one_mul] at h
    exact h.trans_le (Nat.mul_le_mul_right _ (by decide))
  by_contra! he
  obtain ⟨hA,hB⟩ := SlopeElim.produce_nat hj hjn hg hq haq hn he
  have hh := SlopeElim.exceptional (by omega : 1 ≤ (q:ℤ)) (by omega : 1 ≤ (q:ℤ)-2*a)
    (by omega : 2 ≤ (n:ℤ)-1) hA hB
  omega

end Erdos699I3
