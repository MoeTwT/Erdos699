module
public import Erdos699.CubicMiddleSeven

/-!
# A seventh-power gap for the conic with r = 3 and gcd(n,j) = 1

The middle residue means B³ divides n/2-j. The equation for n/2 is
therefore determined modulo B⁷. Its unique lift is negative as an
ordinary integer, and the next representative gives the lower bound.
-/

@[expose] public section
namespace Erdos699I3.Label

private def root (B : ℤ) : ℤ := 1+B+B^3-2*B^4+6*B^5-18*B^6

private theorem seventh_residue {B D j : ℤ} (hm : B ∣ D-1)
    (hd : B^3 ∣ D-j) (he : (2-B)*D^2-3*D+1 = -B*(D-j)^2) :
    B^7 ∣ D-root B := by
  obtain ⟨s,hs⟩ := hm
  obtain ⟨y,hy⟩ := hd
  let W := (2-B)*(D+root B)-3
  have hw : IsCoprime B W := by
    refine ⟨D+root B-2*(s+1+B^2-2*B^3+6*B^4-18*B^5),1,?_⟩
    unfold W root
    linear_combination 2*hs
  apply (hw.pow_left (m := 7)).dvd_of_dvd_mul_right
  have he' : (2-B)*D^2-3*D+1 = -B^7*y^2 := by rw [he,hy]; ring
  refine ⟨-y^2+57-72*B+136*B^2-276*B^3+540*B^4-864*B^5+324*B^6,?_⟩
  unfold W root
  linear_combination he'

private theorem seventh_size {B D : ℤ} (hb : 36 ≤ B) (hp : 0 < D)
    (hd : B^7 ∣ D-root B) : B^7 < 2*D := by
  have h1 : 1+B+B^3 < 2*B^4 := by
    have h2 : B ≤ B^3 := by simpa using pow_le_pow_right₀ (by omega : 1 ≤ B) (by decide : 1 ≤ 3)
    nlinarith only [h2,hb,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^3)]
  have h2 : 6*B^5 < 18*B^6 := by
    nlinarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^5),
      show 0 < B^5 by positivity]
  have h3 : 2*B^4 ≤ 6*B^5 := by
    nlinarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^4),
      show 0 < B^4 by positivity]
  have h4 : 36*B^6 ≤ B^7 := by
    nlinarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^6)]
  unfold root at hd
  have hh := Int.le_of_dvd (by omega) hd
  have hpos : 0 < B^3 := by positivity
  omega

theorem seventh_power {p a n j B : ℕ} (hp : p.Prime) (hB : B=p^a) (hb : 3 ≤ B)
    (ho : Odd B) (hj : 3 < j) (hjn : 2*j ≤ n) (hn : 2*B+2 < n)
    (h4 : 4 ∣ n) (hl : 10^20 < n)
    (hnd : ¬p ∣ n.choose j) (hM : B ∣ n-2) (hJ : B ∣ j-1)
    (he : 2*B*(j*(n-j))=(n-1)*(n-2)) : B^7 < n := by
  by_cases hsmall : B < 36
  · have := Nat.pow_le_pow_left hsmall.le 7
    omega
  obtain ⟨hn',hj'⟩ := lift_middle hp hB hb hj hjn hn hnd hM hJ he
  let D := n/2
  have hD : n = 2*D := by unfold D; omega
  have hco := (Nat.coprime_two_right.mpr ho).pow_left 3
  have hdn : D ≡ B+1 [MOD B^3] := by
    have h0 := Nat.ModEq.of_dvd (show B^3 ∣ B^4 from pow_dvd_pow B (by decide)) hn'
    have h1 : 2*B+2+2*B^3 ≡ 2*(B+1) [MOD B^3] := by
      rw [mul_add 2 B 1,mul_one]
      simp
    rw [hD] at h0
    exact Nat.ModEq.cancel_left_of_coprime hco (h0.trans h1)
  have hd : B^3 ∣ D-j := (Nat.modEq_iff_dvd' (show j ≤ D by omega)).mp (hj'.trans hdn.symm)
  have hm : B ∣ D-1 := by
    apply (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left
    rw [Nat.mul_sub,mul_one,← hD]
    exact hM
  have he' : (2-(B:ℤ))*(D:ℤ)^2-3*D+1 = -(B:ℤ)*(D-(j:ℤ))^2 := by
    rw [hD] at he
    zify [show j ≤ 2*D by omega,show 1 ≤ 2*D by omega,show 2 ≤ 2*D by omega] at he
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -he
  have hh := seventh_residue (B := B) (D := D) (j := j)
    (by have h : (B:ℤ) ∣ ((D-1 : ℕ):ℤ) := by exact_mod_cast hm
        rwa [Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one] at h)
    (by have h : ((B:ℤ)^3) ∣ ((D-j : ℕ):ℤ) := by exact_mod_cast hd
        rwa [Nat.cast_sub (by omega : j ≤ D)] at h) he'
  rw [hD]
  exact_mod_cast seventh_size (by omega) (by omega) hh

end Erdos699I3.Label

namespace Erdos699I3

/-- The additional factor of B in the conic gives a seventh-power
bound for the entire prime-power middle group, without a row cutoff. -/
theorem i3_middle_seventh {n j p a B : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ q : ℕ, q.Prime → q ∣ Nat.gcd (n.choose 3) (n.choose j) → q = 2)
    (hb : B = ((n-2)/2).gcd (j-1)) (hp : p.Prime) (ha : B = p^a)
    (he : 2*B*(j*(n-j))=(n-1)*(n-2)) : B^7 < n := by
  have h4 := (i3_constraints hj hjn hg).1
  have hl := (i3_frontier hj hjn hg).2
  have hB : 11 ≤ B := hb ▸ i3_middle_eleven hj hjn hg
  have hm : B ∣ (n-2)/2 := hb ▸ Nat.gcd_dvd_left _ _
  have hM : B ∣ n-2 := hm.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ n-2))
  have hJ : B ∣ j-1 := hb ▸ Nat.gcd_dvd_right _ _
  have ho := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (n-2)/2%2=1)) hm
  have hpB : p ∣ B := by
    rw [ha]
    apply dvd_pow_self
    intro h
    rw [h,pow_zero] at ha
    omega
  have hp2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ hpB)
  have hcase : 5 ≤ p ∨ p=3 ∧ 9 ∣ n-2 := by
    by_cases h : 5 ≤ p
    · exact Or.inl h
    have ht := hp.two_le
    have h3 : p=3 := by
      interval_cases p <;> first | rfl | contradiction
    have ha2 : 2 ≤ a := by
      by_contra! h
      rw [h3] at ha
      interval_cases a <;> norm_num at ha <;> omega
    right
    refine ⟨h3,dvd_trans ?_ hM⟩
    rw [ha,h3]
    exact Nat.pow_dvd_pow 3 ha2
  have hact := prime_dvd_choose_three hp (by decide : 2 ≤ 2) (by omega) (hpB.trans hM) hcase
  have hnd : ¬p ∣ n.choose j := fun h => hp2 (hg p hp (Nat.dvd_gcd hact h))
  have hs := i3_second_middle hj hjn hg hM hJ
  have hn : 2*B+2 < n := by nlinarith only [hs,hB]
  exact Label.seventh_power hp ha (by omega) ho hj hjn hn h4 hl hnd hM hJ he

end Erdos699I3
