module

public import Erdos699.CubicLabelCoverA
public import Erdos699.CubicLabelCoverB
public import Erdos699.CubicLabelCoverC

/-!
# Consequences of the middle factor decomposition

The lower bound uses full periods. The square-row obstruction uses
the supplementary law for two at the complete, possibly composite B.
-/

@[expose] public section
namespace Erdos699I3.Label

theorem large {B G r d k : ℕ} (w : Window B (G^2*r) (G*d) k)
    (e : Extra B (G^2*r) (G*d) k)
    (hg : 0 < G) (hr : 0 < r) (hd : d=1 ∨ d=3) (hb : 2*(G^2*r)<3*B)
    (hm : 8 ∣ r+3*B) (hl : 23 ≤ B) (ho : B%2=1) : 41 ≤ B := by
  by_contra! h
  rcases (show B=23 ∨ B=25 ∨ B=27 ∨ B=29 ∨ B=31 ∨ B=33 ∨ B=35 ∨ B=37 ∨ B=39 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reject_23 w e hg hr hd hb hm
  · exact reject_25 w hg hr hd hb hm
  · exact reject_27 w hg hr hd hb hm
  · exact reject_29 w hg hr hd hb hm
  · exact reject_31 w e hg hr hd hb hm
  · exact reject_33 w hg hr hd hb hm
  · exact reject_35 w hg hr hd hb hm
  · exact reject_37 w hg hr hd hb hm
  · exact reject_39 w hg hr hd hb hm

private theorem square_residue {n B : ℕ} (ho : B%2=1) (hn : n ≡ 2 [MOD B])
    (hs : IsSquare n) : B%8=1 ∨ B%8=7 := by
  by_contra h
  have he : jacobiSym 2 B = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr ho),ZMod.χ₈_nat_eq_if_mod_eight]
    simp [ho,h]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one he
  obtain ⟨x,hx⟩ := hs
  refine ⟨x,?_⟩
  have hcast := (ZMod.natCast_eq_natCast_iff n 2 B).mpr hn
  rw [hx] at hcast
  simpa using hcast.symm

private theorem scale_lower {G r d k B n : ℕ} (hg : 0<G) (hr : 0<r)
    (hd : d=1 ∨ d=3) (hn : n=G*d*2^k) (ho : B%2=1) (hm : 8 ∣ r+3*B)
    (h3 : 3 ∣ (n-1)*(G^2*r)) (hB : n ≡ 2 [MOD B]) (hn0 : 0<n) :
    3 ≤ G^2*r := by
  by_contra! h
  have hg1 : G=1 := by
    have hq := Nat.le_mul_of_pos_right (G^2) hr
    nlinarith only [hg,hq,h]
  subst G
  norm_num at h h3 hn ⊢
  have hr1 : r=1 := by omega
  rw [hr1,mul_one] at h3
  have hd1 : d=1 := by
    rcases hd with hd|hd
    · exact hd
    rw [hd] at hn
    omega
  rw [hd1,one_mul] at hn
  have hs : IsSquare n := by
    rcases Nat.even_or_odd k with ⟨l,hl⟩|⟨l,hl⟩
    · exact ⟨2^l,by rw [hn,hl,pow_add]⟩
    have hh : n ≡ 2 [MOD 3] := by
      rw [hn,hl,pow_succ,pow_mul]
      simpa using (((show 2^2 ≡ 1 [MOD 3] by decide).pow l).mul_right 2)
    unfold Nat.ModEq at hh
    omega
  have := square_residue ho hB hs
  omega

end Erdos699I3.Label

namespace Erdos699I3

theorem i3_middle_forty_one {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    41 ≤ ((n-2)/2).gcd (j-1) := by
  obtain ⟨-,A,r,-,hr,hA,-,he,hb,hm,h3,-⟩ := i3_middle_group hj hjn hg
  obtain ⟨k,d,_,_,hd,hn,-⟩ := i3_hessian_profile hj hjn hg
  have h4 := (i3_constraints hj hjn hg).1
  have ho := Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (n-2)/2%2=1))
    (Nat.gcd_dvd_left _ (j-1)))
  have hl := i3_middle_twenty_three hj hjn hg
  have w := Label.window hj hjn hg hn hA (Nat.gcd_dvd_right _ _) he hb h3
  have e := Label.extra hj hjn hg hn hA (Nat.gcd_dvd_right _ _) he hl
  exact Label.large w e (Nat.gcd_pos_of_pos_left _ (by omega)) hr hd hb hm hl ho

theorem i3_middle_scale {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let M := (n-2)/2
    let B := M.gcd (j-1)
    let G := n.gcd j
    ∃ A r : ℕ, 0 < A ∧ 0 < r ∧ M=A*B ∧
      3*(j*(n-j))=(n-1)*(G^2*r)*A ∧ 3 ≤ G^2*r ∧ 2*(G^2*r)<3*B ∧
      (IsSquare n → (B%8=1 ∨ B%8=7) ∧ (r%8=3 ∨ r%8=5)) := by
  obtain ⟨-,A,r,ha,hr,hA,-,he,hb,hm,h3,-⟩ := i3_middle_group hj hjn hg
  obtain ⟨k,d,_,_,hd,hn,-⟩ := i3_hessian_profile hj hjn hg
  have h4 := (i3_constraints hj hjn hg).1
  have ho := Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (n-2)/2%2=1))
    (Nat.gcd_dvd_left _ (j-1)))
  have hB := (Label.window hj hjn hg hn hA (Nat.gcd_dvd_right _ _) he hb h3).row
  rw [← hn] at hB
  have hlow := Label.scale_lower (Nat.gcd_pos_of_pos_left _ (by omega)) hr hd hn ho hm h3 hB (by omega)
  refine ⟨A,r,ha,hr,hA,he,hlow,hb,?_⟩
  intro hs
  have hh := Label.square_residue ho hB hs
  exact ⟨hh,by omega⟩

end Erdos699I3
