module

public import Erdos699.CubicSharpResidue

/-!
# A quartic remainder in the original column

No cover coordinate appears in the final test. For a bad cubic pair,
9j⁴ modulo 2n is exactly the normalized square root G³D, including G = 1.
-/

@[expose] public section
namespace Erdos699I3

namespace Cover

private theorem square_congr {n j Z : ℕ} (h8 : 8 ∣ n) (hn : 1 ≤ n) (hj : j ≤ n)
    (hz : 3*(j*(n-j)) = (n-1)*Z) :
    Z^2 % 4 = (3*Z) % 4 ∧ 9*j^4 ≡ Z^2 [MOD 2*n] := by
  have he : Z+n*(3*j) = 3*j^2+n*Z := by
    zify [hj,hn] at hz ⊢
    linear_combination hz
  have hm : Z ≡ 3*j^2 [MOD n] := by
    calc
      Z ≡ Z+n*(3*j) [MOD n] := Nat.left_modEq_add_iff.mpr (dvd_mul_right _ _)
      _ = 3*j^2+n*Z := he
      _ ≡ 3*j^2 [MOD n] := (Nat.left_modEq_add_iff.mpr (dvd_mul_right _ _)).symm
  have h4 : Z%4=(3*j^2)%4 := hm.of_dvd (by omega)
  constructor
  · rw [Nat.pow_mod, Nat.mul_mod 3 Z, h4, Nat.mul_mod 3 (j^2), Nat.pow_mod j]
    have := Nat.mod_lt j (by decide : 0 < 4)
    interval_cases j%4 <;> decide
  · obtain ⟨r,hr⟩ : 2 ∣ Z+3*j^2 := by omega
    rw [Nat.modEq_iff_dvd]
    zify at he hr
    push_cast
    refine ⟨((Z:ℤ)-3*j)*r,?_⟩
    linear_combination (Z+3*(j:ℤ)^2)*he + n*((Z:ℤ)-3*j)*hr

private theorem root_eq {n j Z R U : ℕ} (h8 : 8 ∣ n) (hn : 1 ≤ n) (hj : j ≤ n)
    (hz : 3*(j*(n-j)) = (n-1)*Z)
    (ha : U+R=3*Z) (hb : 2*Z^2=2*R+n*U) (hu : 8*R<9*n) :
    (9*j^4) % (2*n) = R := by
  obtain ⟨h4,hm⟩ := square_congr h8 hn hj hz
  obtain ⟨k,hk⟩ := h8
  have hc : 2*Z^2=2*R+8*(k*U) := by rw [hb,hk,mul_assoc]
  obtain ⟨a,ha⟩ : 4 ∣ U := by omega
  have he : Z^2=R+2*n*a := by
    rw [ha] at hb
    linarith only [hb]
  change (9*j^4) % (2*n) = (Z^2) % (2*n) at hm
  rw [hm,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : R<2*n)]

private theorem root_interval {n j Z R U : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hz : 3*(j*(n-j)) = (n-1)*Z)
    (ha : U+R=3*Z) (hb : 2*Z^2=2*R+n*U) :
    R*(n-2) = Z*(3*n-2*Z) ∧ 9*(j*(n-j)) < 2*n*R ∧ n*R < 9*(j*(n-j)) := by
  have hn : 8 ≤ n := by omega
  have hl : 6 ≤ Z := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n-1)
    have hu := Nat.mul_le_mul (show 4 ≤ j by omega) (show n ≤ 2*(n-j) by omega)
    zify [show 1 ≤ n by omega] at hz ⊢
    zify at hu
    linarith only [hu,hz]
  have hu : 4*(n-1)*Z ≤ 3*n^2 := by
    zify [show j ≤ n by omega,show 1 ≤ n by omega] at hz ⊢
    linarith only [hz,sq_nonneg ((n:ℤ)-2*j)]
  have h2 : 2*Z ≤ 3*n := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<n-1)
    zify [show 1 ≤ n by omega] at hu ⊢
    linarith only [hu,mul_nonneg (show 0 ≤ (n:ℤ)-2 by omega) (show 0 ≤ (n:ℤ) by omega)]
  have hr : R*(n-2) = Z*(3*n-2*Z) := by
    zify [h2,show 2 ≤ n by omega] at ha hb ⊢
    linear_combination (n:ℤ)*ha + hb
  refine ⟨hr,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=n-1)
    apply Nat.lt_of_mul_lt_mul_left (a:=n-2)
    rw [show 9*(j*(n-j))=3*((n-1)*Z) by omega]
    zify [show 1 ≤ n by omega,show 2 ≤ n by omega,h2] at hu hr ⊢
    have hh := mul_le_mul_of_nonneg_right hu (show 0 ≤ (Z:ℤ) by omega)
    have hp : 0 < ((n:ℤ)-2)*Z := mul_pos (by omega) (by omega)
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℤ) by omega),
      congrArg (fun z : ℤ => (n-1)*n*z) hr,
      mul_pos hp (show 0 < (2:ℤ)*n-1 by omega)]
  · apply Nat.lt_of_mul_lt_mul_left (a:=n-2)
    rw [show 9*(j*(n-j))=3*((n-1)*Z) by omega]
    zify [show 1 ≤ n by omega,show 2 ≤ n by omega,h2] at hr ⊢
    have hp := mul_pos (show 0 < (n:ℤ) by omega) (show 0 < (Z:ℤ) by omega)
    linarith only [congrArg (fun z : ℤ => n*z) hr,
      mul_le_mul_of_nonneg_left (show (6:ℤ) ≤ Z by omega) hp.le,hp,
      show 0 < (Z:ℤ) by omega]

private theorem root_full {n j Z R G : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : G ∣ j) (hgZ : G^2 ∣ Z) (hg2 : 2 ≤ G)
    (hz : 3*(j*(n-j)) = (n-1)*Z) (hu : 8*R < 9*n)
    (hb : ∃ a : ℕ, 2*Z^2=2*R+n*(G^2*a)) :
    (18*j^4) % (n*G^2) = 2*R := by
  obtain ⟨a,ha⟩ := hb
  obtain ⟨w,hw⟩ : G^2 ∣ Z + 3*j^2 :=
    dvd_add hgZ ((pow_dvd_pow_of_dvd hg 2).mul_left _)
  have hm : 18*j^4 ≡ 2*Z^2 [MOD n*G^2] := by
    rw [Nat.modEq_iff_dvd]
    zify [show 1 ≤ n by omega,show j ≤ n by omega] at hz hw
    push_cast
    refine ⟨2*((Z:ℤ)-3*j)*w,?_⟩
    linear_combination 2*(Z+3*(j:ℤ)^2)*hz+2*n*((Z:ℤ)-3*j)*hw
  have hl : 2*R < n*G^2 := by
    linarith only [hu,Nat.mul_le_mul_left n (Nat.pow_le_pow_left hg2 2),
      show 0 < n by omega]
  change (18*j^4) % (n*G^2) = (2*Z^2) % (n*G^2) at hm
  rw [hm,ha,← mul_assoc n (G^2),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]

end Cover

/-- The necessary conditions here use only the two input integers.
The statement includes G = 1 as well as nontrivial common divisors. -/
theorem i3_fourth_remainder {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let R := (9*j^4) % (2*n)
    let G := n.gcd j
    8*R < 9*n ∧ 9*(j*(n-j)) < 2*n*R ∧ n*R < 9*(j*(n-j)) ∧ G^3 ∣ R ∧
      (2 ≤ G → (18*j^4) % (n*G^2) = 2*R) ∧
      (n-1)^2*R*(n-2)+18*(j*(n-j))^2 = 9*n*(n-1)*(j*(n-j)) := by
  dsimp only
  obtain ⟨H,X,C,t,D,a,hrow,hz,s⟩ := i3_sharp_residue hj hjn hg
  let G := n.gcd j
  let Z := G^2*X
  let R := G^3*D
  let U := G^2*a
  have h8 : 8 ∣ n := (pow_dvd_pow 2 (by decide : 3 ≤ 40)).trans (i3_large_row hj hjn hg).1
  have ha : U + R = 3*Z := by
    unfold U R Z G
    linear_combination (n.gcd j)^2*s.linear
  have hb : 2*Z^2 = 2*R + n*U := by
    unfold U R Z G
    linear_combination 2*(n.gcd j)^3*s.quotient.symm - (n.gcd j)^2*a*hrow
  have hu : 8*R < 9*n := by
    unfold R G
    linarith only [hrow,Nat.mul_lt_mul_of_pos_left s.upper s.gpos]
  have hr := Cover.root_eq h8 (by omega) (by omega) hz ha hb hu
  obtain ⟨-,hl,hh⟩ := Cover.root_interval hj hjn hz ha hb
  rw [hr]
  refine ⟨hu,hl,hh,⟨D,rfl⟩,?_,?_⟩
  · exact fun hg2 => Cover.root_full hj hjn (Nat.gcd_dvd_right _ _) (dvd_mul_right _ _)
      hg2 hz hu ⟨a,hb⟩
  · change 3*(j*(n-j))=(n-1)*Z at hz
    zify [show 2 ≤ n by omega, show 1 ≤ n by omega] at hz ha hb ⊢
    linear_combination ((n:ℤ)-1)^2*(n*ha+hb) +
      (6*(j*(↑(n-j):ℤ))+2*((n:ℤ)-1)*Z-3*n*((n:ℤ)-1))*hz

end Erdos699I3
