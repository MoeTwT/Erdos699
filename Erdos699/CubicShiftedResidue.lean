module

public import Erdos699.CubicOrderResidue
public import Erdos699.CubicShiftedBound
import all Erdos699.CubicOrderResidue
import all Erdos699.CubicOrderBoundary
import all Erdos699.CubicShiftedBound
import all Erdos699.CubicLabelLarge

/-!
# Coupling the shifted and unshifted residue tests

The products V Y² and K W of the two quotient arguments agree modulo
nine in the denominator-three case. In particular a square row rules
out all shifted residual products below twenty-three in that case.
-/

@[expose] public section
namespace Erdos699I3
namespace Shifted

variable {n j B L K Y V D h w z : ℕ}

private theorem Data.sixteen (d : Data n j B L K Y V)
    (hd : 2^h ∣ n) (hh : 100000*n^2 < (2^h)^3)
    (hn : D ∣ n) (hy : D ∣ Y) : 16*D ∣ n := by
  obtain ⟨hY,_,hB⟩ := d.coarse
  have hp := d.bpos
  have hpn : 0 < n := by omega
  have hpd := Nat.pos_of_dvd_of_pos hn hpn
  have hle : D ≤ Y := Nat.le_of_dvd (by have := d.sum; have := d.kpos; omega) hy
  have hsmall : 8*D < 2^h := by
    have hBn : B < n := by nlinarith
    have h3 := Nat.mul_lt_mul_of_lt_of_lt hB hBn
    by_contra! hh'
    have ht := Nat.pow_le_pow_left (show 2^h ≤ 40*B by omega) 3
    linarith only [ht,hh,h3,Nat.zero_le (n^2)]
  obtain ⟨m,hm⟩ := hn
  obtain ⟨t,v,hv,he⟩ := Nat.exists_eq_two_pow_mul_odd
    (show m ≠ 0 by rintro rfl; rw [mul_zero] at hm; omega)
  have ht : 4 ≤ t := by
    by_contra! hs
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 3 by omega)
    rw [hm,he,← mul_assoc] at hd
    have ht' := ((Nat.coprime_two_left.mpr hv).pow_left h).dvd_of_dvd_mul_right hd
    have hle' := Nat.le_of_dvd (show 0 < D*2^t by positivity) ht'
    linarith only [hle',hsmall,Nat.mul_le_mul_left D hu]
  rw [hm,he,← mul_assoc,mul_comm D]
  exact (Nat.mul_dvd_mul_right (pow_dvd_pow 2 ht) D).mul_right v

private theorem Data.eight (d : Data n j B L K Y V)
    (hd : 2^h ∣ n) (hh : 100000*n^2 < (2^h)^3) (hn : D ∣ n)
    (hw : V=D*w) (hz : Y=D*z) : 8 ∣ w*B+z := by
  have hD := d.sixteen hd hh hn ⟨z,hz⟩
  have hp := Nat.pos_of_dvd_of_pos hn (by have := d.coarse; omega)
  have h1 : 8 ∣ w*B^3+z := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2*D by omega)
    rw [show 2*D*8=16*D by ring,show 2*D*(w*B^3+z)=n*K by rw [d.row,hw,hz]; ring]
    exact hD.mul_right K
  have h2 : B^2 ≡ 1 [MOD 8] := Cover.odd_square d.bodd
  have h3 : B^3 ≡ B [MOD 8] := by simpa [pow_succ] using h2.mul_right B
  exact (((h3.mul_left w).add_right z).dvd_iff (dvd_refl _)).mp h1

private theorem Data.nine (d : Data n j B 3 K Y V)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hb : B=((n-2)/2).gcd (j-1)) :
    (n%9=4 ∧ V*Y^2%9=4) ∨ (n%9=7 ∧ V*Y^2%9=5) := by
  obtain ⟨A,K₀,V₀,x⟩ := Order.of_bad hj hjn hg
  rw [← hb] at x
  obtain ⟨hn,hk⟩ := d.third rfl
  have hrow := x.row
  have hb' := d.bpos
  have hpn : 0 < n-1 := by omega
  have hap := x.apos
  have hK : K₀=K := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < 2*B*(n-1)*A by positivity)
    have h1 := d.left
    rw [show n-2=2*A*B by linarith only [hrow,show n-2+2=n by omega]] at h1
    have hu := congrArg (fun z : ℕ => 2*B*z) (x.unshift hj hjn)
    linarith only [h1,hu]
  have hV : V₀=V := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < (n-1)*B^2 by positivity)
    linarith only [d.right,x.shifted]
  subst K₀
  subst V₀
  obtain ⟨W,_,he,_,_⟩ := x.auxiliary
  have h1 : V*Y^2+27=K*W+9*B*K*V := by
    rw [d.sum]
    have hle : K ≤ 3*B := by have := x.small; omega
    zify [hle] at he ⊢
    have h2 := x.product
    zify at h2
    linear_combination -K*he+9*h2
  have h2 : V*Y^2%9=K*W%9 := by
    rw [show 9*B*K*V=9*(B*K*V) by ring] at h1
    omega
  rcases x.firstResidue hj hjn (i3_constraints hj hjn hg).2.2.2 hn he with h|h
  · have ha : ¬3 ∣ A := by intro h'; have := h'.mul_right B; omega
    have hy : ¬3 ∣ Y := by have := d.sum; omega
    have hv : ¬3 ∣ V := by
      intro h'
      have := h'.mul_right (B^2)
      have hp := x.product
      exact hk ((Nat.prime_three.coprime_iff_not_dvd.mpr ha).dvd_of_dvd_mul_left (by omega))
    have hco := (Nat.prime_three.coprime_iff_not_dvd.mpr hv).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hy).pow_right 2)
    exact False.elim ((Nat.prime_three.coprime_iff_not_dvd.mp hco) (by omega))
  · omega

private theorem lowerOne (ho : Odd w) (ho' : Odd z) (hne : w ≠ z)
    (h8 : 8 ∣ w*B+z) :
    3 ≤ w*z^2 ∧ (B%8=1 → 7 ≤ w*z^2) ∧ (B%8=3 → 5 ≤ w*z^2) ∧
      (B%8=7 → 9 ≤ w*z^2) := by
  have hw := Nat.odd_iff.mp ho
  have hz := Nat.odd_iff.mp ho'
  by_cases h : 3 ≤ z
  · have hs : 9 ≤ w*z^2 := (Nat.pow_le_pow_left h 2).trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hz1 : z=1 := by omega
  subst z
  have h : w*B ≡ w*(B%8) [MOD 8] :=
    (show B ≡ B%8 [MOD 8] from (Nat.mod_mod _ _).symm).mul_left _
  unfold Nat.ModEq at h
  norm_num
  refine ⟨by omega,fun hb => ?_,fun hb => ?_,fun hb => ?_⟩ <;> rw [hb] at h <;> omega

private theorem lowerThree (ho : Odd w) (ho' : Odd z)
    (h8 : 8 ∣ w*B+z) (h9 : w*z^2%9=4 ∨ w*z^2%9=5) :
    5 ≤ w*z^2 ∧ (B%8=1 → 23 ≤ w*z^2) ∧ (B%8=5 → 59 ≤ w*z^2) ∧
      (B%8=7 → 41 ≤ w*z^2) ∧ (w*z^2<23 → B%8=3) := by
  have hw := Nat.odd_iff.mp ho
  have hz := Nat.odd_iff.mp ho'
  have h : w*B ≡ w*(B%8) [MOD 8] :=
    (show B ≡ B%8 [MOD 8] from (Nat.mod_mod _ _).symm).mul_left _
  unfold Nat.ModEq at h
  by_cases h1 : z=1
  · subst z
    norm_num at h9 ⊢
    have : w%9=4 ∨ w%9=5 := h9
    have hb : B%8=1 ∨ B%8=3 ∨ B%8=5 ∨ B%8=7 := by
      have hu : Odd (w*B) := Nat.odd_iff.mpr (by omega)
      have := Nat.odd_iff.mp (Nat.odd_mul.mp hu).2
      omega
    rcases hb with hh|hh|hh|hh <;> rw [hh] at h <;> omega
  have hz5 : 5 ≤ z := by
    by_contra! he
    have hz3 : z=3 := by omega
    rw [hz3] at h9
    omega
  have hs : 25 ≤ w*z^2 := (Nat.pow_le_pow_left hz5 2).trans (Nat.le_mul_of_pos_left _ (by omega))
  by_cases h59 : 59 ≤ w*z^2
  · omega
  have hw1 : w=1 := by
    by_contra h'
    have := Nat.mul_le_mul (show 3 ≤ w by omega) (Nat.pow_le_pow_left hz5 2)
    omega
  rw [hw1,one_mul] at h8 h9 hs h59 ⊢
  have hz7 : z ≤ 7 := by nlinarith
  rcases (show z=5 ∨ z=7 by omega) with hz'|hz' <;> subst z <;> omega

private theorem Data.nineScaled (d : Data n j B 3 K Y V)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hb : B=((n-2)/2).gcd (j-1))
    (hw : V=D*w) (hz : Y=D*z) :
    ¬9 ∣ n-1 ∧ (w*z^2%9=4 ∨ w*z^2%9=5) ∧
      ((n+3*D)%9≠1 → w*z^2≠5) := by
  have hk := (d.third rfl).2
  have hd : ¬3 ∣ D := by
    intro he
    have := he.mul_right z
    have := d.sum
    omega
  have h9 := d.nine hj hjn hg hb
  rw [show V*Y^2=D^3*(w*z^2) by rw [hw,hz]; ring,Nat.mul_mod (D^3) (w*z^2)] at h9
  have hv : (D%3=1 ∧ D^3%9=1) ∨ (D%3=2 ∧ D^3%9=8) := by
    have h : D^3 ≡ (D%9)^3 [MOD 9] := (show D ≡ D%9 [MOD 9] from (Nat.mod_mod _ _).symm).pow 3
    unfold Nat.ModEq at h
    have := Nat.mod_lt D (by decide : 0<9)
    generalize he : D%9=b at *
    interval_cases b <;> norm_num at h <;> omega
  rcases hv with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] at h9 <;> omega

end Shifted

/-- The low residues and lower bounds for the shifted coefficients,
simultaneously in the original variables. -/
theorem i3_shifted_residues {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let D := n.gcd (j^2-1)
    let B := ((n-2)/2).gcd (j-1)
    ∃ L K Y V w z, Shifted.Data n j B L K Y V ∧ V=D*w ∧ Y=D*z ∧
      Odd w ∧ Odd z ∧ 8 ∣ w*B+z ∧ 16*D^3*(w*z^2)<9*L^3*n ∧
      (L=1 → 3 ≤ w*z^2 ∧ (B%8=1 → 7 ≤ w*z^2) ∧ (B%8=3 → 5 ≤ w*z^2) ∧
        (B%8=7 → 9 ≤ w*z^2)) ∧
      (L=3 → ¬9 ∣ n-1 ∧ (w*z^2%9=4 ∨ w*z^2%9=5) ∧
        ((n+3*D)%9≠1 → 13 ≤ w*z^2) ∧ (B%8=1 → 23 ≤ w*z^2) ∧
        (B%8=5 → 59 ≤ w*z^2) ∧ (B%8=7 → 41 ≤ w*z^2) ∧ (w*z^2<23 → B%8=3)) := by
  obtain ⟨L,K,Y,V,d⟩ := Shifted.extract hj hjn hg
  obtain ⟨_,hd,hh⟩ := Shifted.dyadic hj hjn hg
  let D := n.gcd (j^2-1)
  let B := ((n-2)/2).gcd (j-1)
  have h4 := (i3_constraints hj hjn hg).1
  have hb : B ∣ n-2 := (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ n-2))
  obtain ⟨w,z,hw,hz,ho,ho'⟩ := d.parts hj hjn hb hd hh (rfl : D=n.gcd (j^2-1))
  have h8 := d.eight hd hh (Nat.gcd_dvd_left _ _) hw hz
  have hne : w ≠ z := by
    intro h
    apply d.not_cube hd hh 1 1 (by decide) (by decide)
    rw [hw,hz,h]
  have hmul : 16*D^3*(w*z^2)<9*L^3*n := by
    have h1 := Nat.mul_lt_mul_of_lt_of_lt d.size (Nat.pow_lt_pow_left d.y_bound (by decide : 2 ≠ 0))
    rw [hw,hz] at h1
    apply Nat.lt_of_mul_lt_mul_right (a := B^2)
    unfold B
    linarith only [h1]
  refine ⟨L,K,Y,V,w,z,d,hw,hz,ho,ho',h8,hmul,
    fun _ => Shifted.lowerOne ho ho' hne h8,?_⟩
  rintro rfl
  obtain ⟨h9,hu,h5⟩ := d.nineScaled hj hjn hg rfl hw hz
  obtain ⟨hmin,h1,hb5,h7,h3⟩ := Shifted.lowerThree ho ho' h8 hu
  refine ⟨h9,hu,?_,h1,hb5,h7,h3⟩
  intro h
  have := Nat.odd_iff.mp (ho.mul (ho'.pow (n:=2)))
  have := h5 h
  omega

/-- In particular a square row or the extra factor of three in n-1
gives a stronger bound on the complete shifted gcd. -/
theorem i3_shifted_residue_bounds {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let D := n.gcd (j^2-1)
    let B := ((n-2)/2).gcd (j-1)
    (B%8=1 → 368*D^3 < 243*n) ∧
    (B%8=5 → 944*D^3 < 243*n) ∧
    (B%8=7 → 656*D^3 < 243*n) ∧
    ((n+3*D)%9≠1 → 208*D^3 < 243*n) ∧
    ((¬3 ∣ n-1 ∨ 9 ∣ n-1) → 16*D^3 < 3*n) ∧
    (IsSquare n → 368*D^3 < 243*n ∧
      ((¬3 ∣ n-1 ∨ 9 ∣ n-1) → 112*D^3 < 9*n)) := by
  obtain ⟨L,K,Y,V,w,z,d,_,_,_,_,_,hm,h1,h3⟩ := i3_shifted_residues hj hjn hg
  have ha (q : ℕ) (hq : q ≤ w*z^2) : 16*(n.gcd (j^2-1))^3*q < 9*L^3*n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hq) hm
  have hs : IsSquare n → ((n-2)/2).gcd (j-1)%8=1 ∨ ((n-2)/2).gcd (j-1)%8=7 := by
    apply Label.square_residue (Nat.odd_iff.mp d.bodd)
    symm
    apply (Nat.modEq_iff_dvd' (by omega : 2 ≤ n)).mpr
    have h4 := (i3_constraints hj hjn hg).1
    exact (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ n-2))
  rcases d.lval with rfl|rfl
  · obtain ⟨hmin,hb1,_,hb7⟩ := h1 rfl
    have h0 := ha 3 hmin
    norm_num at h0
    refine ⟨by omega,by omega,by omega,by omega,by omega,fun h => ⟨by omega,?_⟩⟩
    have h7 : 7 ≤ w*z^2 := (hs h).elim hb1 (fun he => by have := hb7 he; omega)
    intro _
    linarith only [ha 7 h7]
  obtain ⟨h9,_,h13,hb1,hb5,hb7,_⟩ := h3 rfl
  have hn := (d.third rfl).1
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,by omega,fun h => ⟨?_,by omega⟩⟩
  · linarith only [ha 23 (hb1 h)]
  · linarith only [ha 59 (hb5 h)]
  · linarith only [ha 41 (hb7 h)]
  · linarith only [ha 13 (h13 h)]
  have h23 : 23 ≤ w*z^2 := (hs h).elim hb1 (fun he => by have := hb7 he; omega)
  linarith only [ha 23 h23]

end Erdos699I3
