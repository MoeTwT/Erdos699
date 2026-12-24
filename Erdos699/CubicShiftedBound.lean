module

public import Erdos699.CubicShiftedCube

/-!
# A cubic bound for the shifted gcd

The dyadic part of n is too big to be exhausted by D = gcd(n,j²−1).
After division by D, both coefficients of the shifted cubic are odd.
The non-cube theorem forbids the smallest possible pair, and in the
denominator-three case the first coefficient cannot be a multiple of three.
-/

@[expose] public section
namespace Erdos699I3
namespace Shifted

variable {n j B L K Y V D h : ℕ}

private theorem four_dvd (hd : 2^h ∣ n) (hn : D ∣ n)
    (hs : 2*D < 2^h) (hp : 0 < n) : 4*D ∣ n := by
  have hpD := Nat.pos_of_dvd_of_pos hn hp
  obtain ⟨m,rfl⟩ := hn
  by_cases ho : Odd m
  · have hh : 2^h ∣ D :=
      ((Nat.coprime_two_left.mpr ho).pow_left h).dvd_of_dvd_mul_right hd
    have := Nat.le_of_dvd hpD hh
    omega
  obtain ⟨k,hk⟩ : 2 ∣ m := by rw [Nat.odd_iff] at ho; omega
  rw [hk,mul_left_comm,← mul_assoc] at hd
  by_cases hko : Odd k
  · have hh : 2^h ∣ 2*D :=
      ((Nat.coprime_two_left.mpr hko).pow_left h).dvd_of_dvd_mul_right hd
    exact False.elim (hs.not_ge (Nat.le_of_dvd (by omega) hh))
  obtain ⟨l,hl⟩ : 2 ∣ k := by rw [Nat.odd_iff] at hko; omega
  exact ⟨l,by rw [hk,hl]; ring⟩

private theorem Data.parts (d : Data n j B L K Y V) (hj : 3 < j) (hjn : 2*j ≤ n)
    (hb : B ∣ n-2) (hd : 2^h ∣ n) (hh : 100000*n^2 < (2^h)^3)
    (he : D=n.gcd (j^2-1)) :
    ∃ w z, V=D*w ∧ Y=D*z ∧ Odd w ∧ Odd z := by
  have hn : D ∣ n := he ▸ Nat.gcd_dvd_left _ _
  have hjd : D ∣ j^2-1 := he ▸ Nat.gcd_dvd_right _ _
  have hp := Nat.pos_of_dvd_of_pos hn (by omega : 0 < n)
  have hi : j^2-1+(j-1)*(n-j-1)=n*(j-1) := by
    zify [show 1 ≤ j by omega, show 1 ≤ n-j by omega, show j ≤ n by omega,
      show 1 ≤ j^2 by nlinarith]
    ring
  have hbn : B.Coprime n := by
    obtain ⟨a,ha⟩ := hb
    rw [show n=2+B*a by omega,mul_comm B a]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_two_right.mpr d.bodd)
  have hc : n.Coprime (n-1) :=
    (Nat.coprime_self_sub_right (by omega : 1 ≤ n)).mpr (Nat.coprime_one_right _)
  have hv : D ∣ V := by
    have h1 : D ∣ (j-1)*(n-j-1) := (Nat.dvd_add_right hjd).mp (hi.symm ▸ hn.mul_right _)
    apply ((hbn.of_dvd_right hn).symm.pow_right 2).dvd_of_dvd_mul_right
    apply (hc.of_dvd_left hn).dvd_of_dvd_mul_left
    rw [← d.right]
    exact h1.mul_left _
  have h2 : D ∣ 2*Y := by
    have hr := d.row
    rw [mul_add] at hr
    exact (Nat.dvd_add_right ((hv.mul_right _).mul_left 2)).mp (hr ▸ hn.mul_right K)
  have hs : 2*D < 2^h := by
    obtain ⟨hy,_,hb2⟩ := d.coarse
    have hD := Nat.le_of_dvd (show 0 < 2*Y by have := d.kpos; have := d.sum; omega) h2
    have hB : B < n := by nlinarith
    have h3 := Nat.mul_lt_mul_of_lt_of_lt hb2 hB
    by_contra! he'
    have ht := Nat.pow_le_pow_left (show 2^h ≤ 20*B by omega) 3
    linarith only [ht,hh,h3,show 0 ≤ n^2 by positivity]
  have h4 := four_dvd hd hn hs (by omega)
  have h2n : 2*D ∣ n := dvd_trans (Nat.mul_dvd_mul_right (by decide : 2 ∣ 4) D) h4
  have hy : D ∣ Y := by
    apply (Nat.dvd_add_right (hv.mul_right (B^3))).mp
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [← d.row]
    exact h2n.mul_right _
  obtain ⟨w,hw⟩ := hv
  obtain ⟨z,hz⟩ := hy
  have hw' : Odd w := by
    by_contra hno
    have hdiv : 2 ∣ w := by rw [Nat.odd_iff] at hno; omega
    have hv' : 2*D ∣ V := by rw [hw,mul_comm D]; exact Nat.mul_dvd_mul_right hdiv _
    have hl : L ∣ n-1 := by
      rcases d.lval with h|h
      · rw [h]; exact one_dvd _
      · rw [h]; exact (d.third h).1
    have h1 : 2*D ∣ (j-1)*(n-j-1) := by
      apply ((hc.of_dvd_left h2n).of_dvd_right hl).dvd_of_dvd_mul_left
      rw [d.right]
      exact (hv'.mul_right _).mul_left _
    have h2j : 2*D ∣ j^2-1 := (Nat.dvd_add_left h1).mp (hi.symm ▸ h2n.mul_right _)
    have hdd : 2*D ∣ D := by rw [he] at *; exact Nat.dvd_gcd h2n h2j
    have := Nat.le_of_dvd hp hdd
    omega
  have hz' : Odd z := by
    have hdiv : 2 ∣ w*B^3+z := by
      apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2*D by omega)
      rw [show 2*D*2=4*D by ring,show 2*D*(w*B^3+z)=n*K by rw [d.row,hw,hz]; ring]
      exact h4.mul_right _
    have ho : Odd (w*B^3) := hw'.mul d.bodd.pow
    rw [Nat.odd_iff] at ho ⊢
    omega
  exact ⟨w,z,hw,hz,hw',hz'⟩

private theorem Data.cubic (d : Data n j B L K Y V) (hj : 3 < j) (hjn : 2*j ≤ n)
    (hb : B ∣ n-2) (hd : 2^h ∣ n) (hh : 100000*n^2 < (2^h)^3)
    (he : D=n.gcd (j^2-1)) :
    80*D^3 < 243*n ∧ (¬3 ∣ n-1 → 16*D^3 < 3*n) := by
  obtain ⟨w,z,hw,hz,ho,ho'⟩ := d.parts hj hjn hb hd hh he
  have hwz : w ≠ z := by
    intro h
    apply d.not_cube hd hh 1 1 (by decide) (by decide)
    rw [hw,hz,h]
  have hmul : 16*D^3*(w*z^2)<9*L^3*n := by
    have hy := d.y_bound
    have h1 := Nat.mul_lt_mul_of_lt_of_lt d.size (Nat.pow_lt_pow_left hy (by decide : 2 ≠ 0))
    rw [hw,hz] at h1
    apply Nat.lt_of_mul_lt_mul_right (a := B^2)
    linarith only [h1]
  rw [Nat.odd_iff] at ho ho'
  have hmon : w ≤ w*z^2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)
  have hmon' : z^2 ≤ w*z^2 := Nat.le_mul_of_pos_left _ (by omega)
  rcases d.lval with hl|hl
  · have h3 : 3 ≤ w*z^2 := by
      by_cases h : 3 ≤ z
      · nlinarith only [h,hmon']
      omega
    rw [hl] at hmul
    have hh' : 16*D^3 < 3*n := by linarith only [hmul,Nat.mul_le_mul_left (16*D^3) h3]
    exact ⟨by omega,fun _ => hh'⟩
  obtain ⟨hn,hk⟩ := d.third hl
  have hw3 : w ≠ 3 := by
    intro h
    have h1 : 3 ∣ V*B^3 := by rw [hw,h,mul_comm D]; exact (dvd_mul_right _ _).mul_right _
    have h2 : 3 ∣ (n-1)*K := hn.mul_right _
    rw [Nat.sub_mul,one_mul] at h2
    have hr := d.row
    rw [d.sum,hl] at hr
    omega
  have h5 : 5 ≤ w*z^2 := by
    by_cases h : 3 ≤ z
    · nlinarith only [h,hmon']
    omega
  rw [hl] at hmul
  exact ⟨by linarith only [hmul,Nat.mul_le_mul_left (16*D^3) h5],fun h => (h hn).elim⟩

end Shifted

theorem i3_shifted_profile {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let B := ((n-2)/2).gcd (j-1)
    ∃ L K Y V, Shifted.Data n j B L K Y V ∧
      ∀ a b : ℕ, 0 < a → 0 < b → V*b^3 ≠ Y*a^3 := by
  obtain ⟨L,K,Y,V,d⟩ := Shifted.extract hj hjn hg
  obtain ⟨_,hd,hh⟩ := Shifted.dyadic hj hjn hg
  exact ⟨L,K,Y,V,d,d.not_cube hd hh⟩

theorem i3_shifted_bound {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let D := n.gcd (j^2-1)
    80*D^3 < 243*n ∧ (¬3 ∣ n-1 → 16*D^3 < 3*n) := by
  obtain ⟨L,K,Y,V,d⟩ := Shifted.extract hj hjn hg
  obtain ⟨_,hd,hh⟩ := Shifted.dyadic hj hjn hg
  have h4 := (i3_constraints hj hjn hg).1
  exact d.cubic hj hjn ((Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ n-2))) hd hh rfl

end Erdos699I3
