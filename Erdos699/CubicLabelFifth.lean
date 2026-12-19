module

public import Erdos699.CubicLabelCover

/-!
# A fifth-power bound for factors of a composite middle group

Only the chosen prime power must support a Lucas digit. The other
factors of B can have arbitrary size, and need not be coprime to it.
-/

@[expose] public section
namespace Erdos699I3.Label

private theorem product_mod {P a b u v : ℕ} (ha : a ≡ u [MOD P^3])
    (hb : b ≡ v [MOD P^3]) (hpb : P ∣ b) (hpu : P ∣ u) :
    a*b ≡ u*v [MOD P^4] := by
  have h (x : ℕ) (hx : P ∣ x) : P^4 ∣ x * P^3 := by
    rw [show P^4=P*P^3 by ring]
    exact Nat.mul_dvd_mul hx dvd_rfl
  exact (Nat.ModEq.of_dvd (show P^4 ∣ P^3*b by rw [mul_comm]; exact h b hpb) (ha.mul_right' b)).trans
    (Nat.ModEq.of_dvd (h u hpu) (hb.mul_left' u))

private theorem fifth_size {B P z a b u v : ℕ} (hB : 1 ≤ B) (hPB : P ∣ B)
    (hz : 0 < z) (hd : P^3 ∣ z) (hs : u+v=2*B)
    (hab : a*b ≡ u*v [MOD P^4])
    (he : (1+2*B+z)*z=2*B*(a*b)) :
    P^5 ≤ z+4*B^4 := by
  have hmul : P^5 ∣ 2*B*P^4 := by
    rw [show P^5=P*P^4 by ring]
    exact Nat.mul_dvd_mul (hPB.trans (dvd_mul_left _ _)) dvd_rfl
  have hsq : P^5 ∣ z^2 := by
    apply dvd_trans (show P^5 ∣ (P^3)^2 by rw [← pow_mul]; exact pow_dvd_pow _ (by decide))
    exact pow_dvd_pow_of_dvd hd _
  have h1 : z+2*B*z ≡ 2*B*(u*v) [MOD P^5] := by
    have hh := Nat.ModEq.of_dvd hmul (hab.mul_left' (2*B))
    rw [← he,show (1+2*B+z)*z=(z+2*B*z)+z^2 by ring] at hh
    exact (show z+2*B*z ≡ z+2*B*z+z^2 [MOD P^5] by
      simpa using ((Nat.modEq_zero_iff_dvd.mpr hsq).symm.add_left (z+2*B*z))).trans hh
  have h2 : 2*B*z ≡ 4*B^2*(u*v) [MOD P^5] := by
    have hd' : P^5 ∣ 4*B^2*z := by
      rw [show P^5=P^2*P^3 by ring]
      exact Nat.mul_dvd_mul ((pow_dvd_pow_of_dvd hPB 2).trans (dvd_mul_left _ _)) hd
    have hh := h1.mul_left (2*B)
    rw [show 2*B*(z+2*B*z)=2*B*z+4*B^2*z by ring,show 2*B*(2*B*(u*v))=4*B^2*(u*v) by ring] at hh
    exact (show 2*B*z ≡ 2*B*z+4*B^2*z [MOD P^5] by
      simpa using ((Nat.modEq_zero_iff_dvd.mpr hd').symm.add_left (2*B*z))).trans hh
  have h := (h2.symm.add_left z).trans h1
  have hlt : 2*B*(u*v)<z+4*B^2*(u*v) := by
    have := Nat.mul_le_mul_right (u*v) (show 2*B ≤ 4*B^2 by nlinarith)
    omega
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp h.symm)
  have huv : u*v ≤ B^2 := by
    have h := four_mul_le_sq_add u v
    rw [hs] at h
    nlinarith only [h]
  have hm := Nat.mul_le_mul_left (4*B^2) huv
  rw [show 4*B^2*B^2=4*B^4 by ring] at hm
  omega

theorem fifth_lucas {n j B P p a : ℕ} (hp : p.Prime) (heq : P=p^a)
    (hPB : P ∣ B) (hB : 23 ≤ B) (hP : 2*B+2<P^3) (hP' : 2 ≤ P)
    (hj : 3 < j) (hjn : 2*j ≤ n) (hn : 2*B+2 < n)
    (hnd : ¬p ∣ n.choose j) (hM : B ∣ n-2) (hJ : B ∣ j-1)
    (he : 2*B*(j*(n-j))=(n-1)*(n-2)) : P^5 < n+4*B^4 := by
  let c := n-j
  let m := 2*B+2
  have hcn : j+c=n := by unfold c; omega
  have hc : B ∣ c-1 := by
    rw [show c-1=n-2-(j-1) by omega]
    exact Nat.dvd_sub hM hJ
  have hm : m < n := hn
  have ht : (n-1)*(n-m) = 2*B*((j-1)*(c-1)) := by
    unfold m
    zify [show 1 ≤ n by omega,show 1 ≤ j by omega,show 1 ≤ c by omega,
      show 2 ≤ n by omega, hn.le,show j ≤ n by omega] at he ⊢
    unfold c
    rw [Nat.cast_sub (by omega : j ≤ n)]
    linear_combination -he
  have hco : B.Coprime (n-1) := by
    apply Nat.Coprime.of_dvd_left hM
    rw [show n-1=n-2+1 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hb3 : B^3 ∣ n-m := by
    apply (hco.pow_left 3).dvd_of_dvd_mul_left
    rw [ht,show B^3=B*(B*B) by ring]
    exact Nat.mul_dvd_mul (dvd_mul_left _ _) (Nat.mul_dvd_mul hJ hc)
  have hd := (pow_dvd_pow_of_dvd hPB 3).trans hb3
  have hP3 : P^3=p^(a*3) := by rw [heq,pow_mul]
  have hf : j%P^3 ≤ m := by
    rw [hP3] at hd hP ⊢
    exact digit_lemma hp hm.le hP hd (by omega) hnd
  have hp3 : P ∣ P^3 := dvd_pow_self _ (by decide)
  have hij : j%P^3 ≡ 1 [MOD P] :=
    (Nat.ModEq.of_dvd hp3 (Nat.mod_mod _ _)).trans
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ j)).mpr (hPB.trans hJ)).symm
  have hj1 : 1 ≤ j%P^3 := by
    unfold Nat.ModEq at hij
    rw [Nat.mod_eq_of_lt (by omega : 1 < P)] at hij
    have := Nat.mod_le (j%P^3) P
    omega
  let u := j%P^3-1
  have hpu : P ∣ u := (Nat.modEq_iff_dvd' hj1).mp hij.symm
  have hu : u ≤ 2*B := by
    unfold u m at *
    by_contra! h
    have hs : j%P^3-1=2*B+1 := by omega
    rw [hs] at hpu
    have hh := (Nat.dvd_add_right (hPB.trans (dvd_mul_left B 2))).mp hpu
    have := Nat.eq_one_of_dvd_one hh
    omega
  let v := 2*B-u
  have hs : u+v=2*B := Nat.add_sub_of_le hu
  have ha : j-1 ≡ u [MOD P^3] :=
    Nat.ModEq.sub_right (by omega) hj1 (Nat.mod_mod _ _).symm
  have hb : c-1 ≡ v [MOD P^3] := by
    apply Nat.ModEq.add_left_cancel ha
    rw [hs,show j-1+(c-1)=n-2 by omega]
    exact ((Nat.modEq_iff_dvd' (by omega : 2*B ≤ n-2)).mpr
      (show P^3 ∣ n-2-2*B by rw [show n-2-2*B=n-m by unfold m; omega]; exact hd)).symm
  have hw := product_mod ha hb (hPB.trans hc) hpu
  have hle := fifth_size (by omega : 1 ≤ B) hPB (Nat.sub_pos_of_lt hm) hd hs hw
    (by rw [show 1+2*B+(n-m)=n-1 by unfold m; omega]; exact ht)
  unfold m at hle
  omega

end Erdos699I3.Label

namespace Erdos699I3

/-- Uniform for every prime-power divisor of the middle group, including
proper divisors of a group with several distinct prime factors. -/
theorem i3_middle_fifth {n j p a B : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ q : ℕ, q.Prime → q ∣ Nat.gcd (n.choose 3) (n.choose j) → q = 2)
    (hb : B = ((n-2)/2).gcd (j-1)) (hp : p.Prime) (ha : p^a ∣ B)
    (he : 2*B*(j*(n-j))=(n-1)*(n-2)) : (p^a)^5 < n+4*B^4 := by
  have h4 := (i3_constraints hj hjn hg).1
  have hB : 23 ≤ B := hb ▸ i3_middle_twenty_three hj hjn hg
  have hm : B ∣ (n-2)/2 := hb ▸ Nat.gcd_dvd_left _ _
  have hM : B ∣ n-2 := hm.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ n-2))
  have hJ : B ∣ j-1 := hb ▸ Nat.gcd_dvd_right _ _
  have ho := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (n-2)/2%2=1)) hm
  have hpow : 0 < p^a := pow_pos hp.pos _
  by_cases hP : (p^a)^3 ≤ 2*B+2
  · have h1 := Nat.pow_le_pow_right hpow (show 5 ≤ 3*2 by decide)
    rw [pow_mul] at h1
    have h2 := Nat.pow_le_pow_left hP 2
    have h3 : 2*B+2 ≤ 2*B^2 := by nlinarith only [hB]
    have h5 := Nat.pow_le_pow_left h3 2
    rw [show (2*B^2)^2=4*B^4 by ring] at h5
    omega
  have hbig : 4 ≤ p^a := by
    by_contra! h
    have := Nat.pow_le_pow_left (show p^a ≤ 3 by omega) 3
    omega
  have hpB : p ∣ B := (dvd_pow_self _ (show a ≠ 0 by
    rintro rfl
    norm_num at hbig)).trans ha
  have hp2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ hpB)
  have hcase : 5 ≤ p ∨ p=3 ∧ 9 ∣ n-2 := by
    by_cases h : 5 ≤ p
    · exact Or.inl h
    have ht := hp.two_le
    have h3 : p=3 := by
      interval_cases p <;> first | rfl | contradiction
    have ha2 : 2 ≤ a := by
      by_contra! h
      rw [h3] at hbig
      interval_cases a <;> norm_num at hbig
    right
    refine ⟨h3,dvd_trans ?_ (ha.trans hM)⟩
    rw [h3]
    exact Nat.pow_dvd_pow 3 ha2
  have hact := prime_dvd_choose_three hp (by decide : 2 ≤ 2) (by omega) (hpB.trans hM) hcase
  have hnd : ¬p ∣ n.choose j := fun h => hp2 (hg p hp (Nat.dvd_gcd hact h))
  have hs := i3_second_middle hj hjn hg hM hJ
  have hn : 2*B+2 < n := by nlinarith only [hs,hB]
  exact Label.fifth_lucas hp rfl ha hB (by omega) (by omega) hj hjn hn hnd hM hJ he

end Erdos699I3
