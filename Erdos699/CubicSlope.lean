module

public import Erdos699.CubicSlopeLeading
public import Erdos699.CubicThreeSlope
public import Erdos699.CubicRational
public import Erdos699.CubicEdge

/-!
# Four-fifths separation from every rational slope

There is no parity or coprimality requirement on the fraction. At the four
exceptional slopes, use the estimates at the edge, at one third and at even
denominators. At every other slope the leading term cannot cancel.
-/

@[expose] public section
namespace Erdos699I3
namespace Slope

private lemma weaken {n q d : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (h : n^9 < 2^67*q*d^11) : n^4 < 2^64*q*d^5 := by
  by_contra! he
  have hd : d ≤ n := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (Nat.zero_le _)
    exact ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2^64*q)).trans he).trans
      (Nat.pow_le_pow_right hn (by decide))
  have hw : 2^67*q*d^11 ≤ (2^64*q*d^5)^2*n := by
    calc
      _ = 2^67*q*1*d^10*d := by ring
      _ ≤ 2^128*q*q*d^10*n := by gcongr; norm_num
      _ = _ := by ring
  have hh := hw.trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_left he 2))
  linarith only [h, hh]

private lemma scale {n j a q k : ℕ} (ha : 1 ≤ a) (_hk : 1 ≤ k) (hq : q = k*a)
    (h : n^9 < 2^67*k*(Nat.dist (k*j) n)^11) :
    n^9 < 2^67*q*(Nat.dist (q*j) (a*n))^11 := by
  have hd : Nat.dist (k*j) n ≤ Nat.dist (q*j) (a*n) := by
    rw [hq, show k*a*j = a*(k*j) by ring, Nat.dist_mul_left]
    exact Nat.le_mul_of_pos_left _ ha
  exact h.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (hq.symm ▸ Nat.le_mul_of_pos_right k ha)) (Nat.pow_le_pow_left hd _))

private lemma large {n m d : ℤ} (hm : 1 ≤ m) (hn : 2^212*m^60 ≤ n)
    (hd : n^2 < 8*d^3) : 2^32*m^7 ≤ d := by
  have hm0 : 0 < m := by omega
  have hn1 : 1 ≤ n := by have h : 0 < m^60 := by positivity
                         omega
  by_contra! h
  have hh : 8*d^3 ≤ n^2 := by
    have hd0 : 0 ≤ d := by
      by_contra! hneg
      have ht : d^3 < 0 := by simpa using (show Odd (3:ℕ) by decide).pow_neg hneg
      linarith only [hd, ht, sq_nonneg n]
    calc
      _ ≤ 8*(2^32*m^7)^3 := by gcongr
      _ = 2^99*m^21 := by ring
      _ ≤ 2^212*m^60 := by gcongr <;> norm_num
      _ ≤ n := hn
      _ ≤ n^2 := by simpa using pow_le_pow_right₀ hn1 (by decide : (1:ℕ) ≤ 2)
  exact hd.not_ge hh

private lemma generic {n j m a : ℤ} (hj : 3 < j) (hjn : 2*j < n)
    (h1 : n-1 ∣ 3*(j*(j-1))) (h2 : n-2 ∣ j*(j-1)*(j-2))
    (hm : 1 ≤ m) (ha : 0 < a) (h2a : 2*a < m) (h3a : 3*a ≠ m) (h4a : 4*a ≠ m)
    (hn : 2^212*m^60 ≤ n) (hd : n^2 < 8*|m*j-a*n|^3)
    (he : 2^64*m*|m*j-a*n|^5 ≤ n^4) :
    n^9 < 2^67*m*|m*j-a*n|^11 := by
  let b := m-2*a
  let x := 2*m*j-2*a*(n-1)-m
  let d := |m*j-a*n|
  have hb : 1 ≤ b := by unfold b; omega
  have hb' : b < m := by unfold b; omega
  have hb2 : 2*b ≠ m := by unfold b; omega
  have hb3 : 3*b ≠ m := by unfold b; omega
  have hm0 : 0 < m := by omega
  have hd' : 2^32*m^7 ≤ d := large hm hn hd
  have hmd : m ≤ d := by
    have h : m ≤ m^7 := by simpa using pow_le_pow_right₀ hm (by decide : (1:ℕ) ≤ 7)
    omega
  have hxd : d ≤ |x| ∧ |x| ≤ 3*d := by
    have h := abs_add_le x b
    have h' := abs_sub (2*(m*j-a*n)) b
    rw [show x+b = 2*(m*j-a*n) by unfold x b; ring, abs_mul, abs_of_pos (by decide : (0:ℤ)<2),
      abs_of_pos (by omega : 0 < b)] at h
    rw [show 2*(m*j-a*n)-b = x by unfold x b; ring, abs_mul, abs_of_pos (by decide : (0:ℤ)<2),
      abs_of_pos (by omega : 0 < b)] at h'
    unfold d at *
    omega
  have hr : 2^32*m*|x|^5 ≤ n^4 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxd.2 5) hm0.le
    unfold d at hh
    linarith only [he, hh, show 0 ≤ m*|m*j-a*n|^5 by positivity]
  have hc : 2^160*m^30 ≤ n := by
    apply le_trans _ hn
    gcongr <;> norm_num
  have hn' : 2^211*m^60 ≤ n := by
    apply le_trans _ hn
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hne := EvenSlope.Leading.nonzero hb hb' hb2 hb3 rfl (by omega : 4 ≤ n)
    (hmd.trans hxd.1) (hd'.trans hxd.1) hr hc
  have hh := EvenSlope.value_bound (m := m) (a := 2*a) hj hjn h1 h2 hm0 (by omega)
    h2a.le hn' hne
  rw [show 2*m*j-2*a*n = 2*(m*j-a*n) by ring, abs_mul, abs_of_pos (by decide : (0:ℤ)<2)] at hh
  linarith only [hh, show 0 ≤ m*|m*j-a*n|^11 by positivity]

end Slope

/-- Uniform four-fifths separation about an arbitrary rational slope. -/
theorem i3_slope_four_fifths {n j q a : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hq : 1 ≤ q) (haq : 2*a ≤ q) (hn : 2^212*q^60 ≤ n) :
    n^4 < 2^64*q*(Nat.dist (q*j) (a*n))^5 := by
  have hn' : 2^212 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity : 0 < q^60)).trans hn
  by_cases ha : a = 0
  · rw [ha, zero_mul, Nat.dist_zero_right]
    exact (i3_edge hj hjn hg).trans_le
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hq) 5))
  have ha' : 1 ≤ a := by omega
  by_cases h2a : 2*a = q
  · apply Slope.weaken (by omega) hq
    apply Slope.scale ha' (by decide : 1 ≤ 2) h2a.symm
    have h := i3_even_slope (q := 2) (a := 1) hj hjn hg (by decide) (by decide)
      (by decide) (by omega)
    rw [one_mul] at h
    exact h.trans_le (Nat.mul_le_mul_right _ (by decide))
  by_cases h3a : 3*a = q
  · apply Slope.weaken (by omega) hq
    apply Slope.scale ha' (by decide : 1 ≤ 3) h3a.symm
    have hq3 := Nat.pow_le_pow_left (by omega : 3 ≤ q) 60
    exact (i3_third_slope hj hjn hg (by omega)).trans_le (Nat.mul_le_mul_right _ (by decide))
  by_cases h4a : 4*a = q
  · apply Slope.weaken (by omega) hq
    apply Slope.scale ha' (by decide : 1 ≤ 4) h4a.symm
    have hq4 := Nat.pow_le_pow_left (by omega : 4 ≤ q) 60
    have h := i3_even_slope (q := 4) (a := 1) hj hjn hg (by decide) (by decide)
      (by decide) (by omega)
    rw [one_mul] at h
    exact h.trans_le (Nat.mul_le_mul_right _ (by decide))
  have hn0 : 2^18*q^6 ≤ n := by
    apply le_trans _ hn
    gcongr <;> norm_num
  have hd := i3_rational_bound hj hjn hg hq haq hn0
  obtain ⟨_, hlt, h1, h2⟩ := i3_constraints hj hjn hg
  have ht := (Nat.dvd_mul_left (n-2) (n-1)).trans h2
  by_contra! he
  apply (Slope.weaken (n := n) (by omega) hq (d := Nat.dist (q*j) (a*n)) _).not_ge he
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega, show 1 ≤ j by omega]
    at hj hlt h1 ht hq ha' haq h2a h3a h4a hn hd he ⊢
  rw [EvenSlope.cast_dist, Nat.cast_mul, Nat.cast_mul] at hd he ⊢
  exact Slope.generic hj hlt h1 ht hq (by omega) (by omega) h3a h4a hn hd he

/-- The resulting uniform lower bound on the remainder of every active prime power. -/
theorem i3_digit_four_fifths {n j p k : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hp : p.Prime) (hne : p ≠ 2) (hactive : p ∣ n.choose 3)
    (hq : 1 ≤ n / p ^ k) (hn : 2 ^ 212 * (n / p ^ k) ^ 60 ≤ n) :
    n ^ 4 < 2 ^ 64 * (n / p ^ k) * ((n / p ^ k) * (n % p ^ k)) ^ 5 := by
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
  exact (i3_slope_four_fifths hj hjn hg hq haq hn).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdist 5))

end Erdos699I3
