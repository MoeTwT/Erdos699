module

public import Erdos699.CubicStrongBound
public import Erdos699.CubicFrontier

/-!
# The size and residue of the middle group

The complete middle group B is gcd((n-2)/2,j-1). With A B = (n-2)/2,
the reduced coordinate X is A r, where r + 3 B vanishes modulo 8.
The constraints are simultaneous, and apply to arbitrary rows.
-/
@[expose] public section
namespace Erdos699I3
namespace Label

private theorem middle_split {n j c M B A : ℕ} (hn : n = j+c) (hj : 3 < j)
    (hc : j < c) (hm : 2*M=n-2) (hb : B = M.gcd (j-1)) (hab : M=A*B)
    (h2 : (n-1)*(n-2) ∣ j*(j-1)*(j-2)) : A ∣ j*c := by
  have hM' : M ∣ n-2 := ⟨2,by omega⟩
  have hmul : M ∣ j * (j - 1) * (j - 2) := (hM'.mul_left _).trans h2
  have haj : M ∣ j * c * (j - 1) := by
    apply (Nat.dvd_add_left hmul).mp
    rw [mul_right_comm j c, ← mul_add, show c + (j - 2) = n - 2 by omega]
    exact hM'.mul_left _
  have hp : 0 < B := hb ▸ Nat.gcd_pos_of_pos_left _ (by omega : 0 < M)
  have hh := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr haj
  rw [← hb] at hh
  have ha : A ∣ M.gcd (j*c) := by
    apply Nat.dvd_of_mul_dvd_mul_right hp
    exact hab ▸ hh
  exact ha.trans (Nat.gcd_dvd_right _ _)

private theorem midpoint {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    4*(j*(n-j)) < (n-1)*(n-2) := by
  have hb := i3_center hj hjn hg
  have hl := (i3_frontier hj hjn hg).2
  have hd : 3*n < (n-2*j)^2 := by
    by_contra! h
    have hs := Nat.pow_le_pow_left h 3
    have hn := Nat.mul_le_mul_right (n^3) (Nat.pow_le_pow_left (show 260 ≤ n by omega) 2)
    nlinarith only [hs,hb,hn,Nat.zero_le (n^3)]
  zify [hjn,show 1 ≤ n by omega,show 2 ≤ n by omega,show j ≤ n by omega] at hd ⊢
  linarith only [hd]

private theorem X_mod {G N X C q : ℕ} (d : Cover.Data G N X C q)
    (h8 : 8 ∣ N) (ho : Odd X) : X%8=3 := by
  obtain ⟨a,ha⟩ := h8
  obtain ⟨y,hy⟩ := d.half (D := 4*a) (by omega)
  rw [show C*(4*a)^2 = 16*(C*a^2) by ring] at hy
  have h3 : X^3%8 = X%8 := by
    rw [pow_succ,Nat.mul_mod,Cover.odd_square ho,one_mul,Nat.mod_mod]
  have hyo := Nat.odd_iff.mpr (show y^2%2 = 1 by have := Nat.odd_iff.mp ho; omega)
  have := Cover.odd_square ((Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp hyo)
  omega

private theorem not_five {n G N a : ℕ} (hn : n = G*N) (hs : N ∣ 3*2^a)
    (hG : G=1 ∨ G=2) (h3 : 3 ∣ n-1) (h5 : 5 ∣ (n-2)/2) (h4 : 4 ∣ n)
    (hpos : 3 < n) : False := by
  have hN : ¬ 3 ∣ N := fun hd => by have : 3 ∣ n := hn ▸ dvd_mul_of_dvd_right hd _; omega
  have h2 := (Nat.prime_three.coprime_iff_not_dvd.mpr hN).symm.dvd_of_dvd_mul_left hs
  have hd : n ∣ 2^(a+1) := by
    rw [hn,pow_succ,mul_comm (2^a) 2]
    exact Nat.mul_dvd_mul (by rcases hG with rfl|rfl <;> decide) h2
  obtain ⟨k,-,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have he : Even k := by
    rcases Nat.even_or_odd k with h|⟨l,hl⟩
    · exact h
    have hm : n ≡ 2 [MOD 3] := by
      rw [hk,hl,pow_succ,pow_mul]
      simpa using (((show 2^2 ≡ 1 [MOD 3] by decide).pow l).mul_right 2)
    unfold Nat.ModEq at hm
    omega
  obtain ⟨l,hl⟩ := he
  have hm : n%5 = ((2^l)%5)^2%5 := by rw [hk,hl,pow_add,sq,Nat.mul_mod]
  have hb := Nat.mod_lt (2^l) (by decide : 0 < 5)
  interval_cases 2^l%5 <;> norm_num at hm <;> omega

private theorem minimum {n G N B r a : ℕ}
    (hn : n = G*N) (hs : N ∣ 3*2^a) (h4 : 4 ∣ n) (hpos : 3 < n)
    (ho : Odd B) (hb : B ∣ (n-2)/2)
    (hp : 0 < G) (hr : 0 < r) (hbound : 2*(G^2*r) < 3*B)
    (hmod : 8 ∣ r+3*B) (h3 : 3 ∣ (n-1)*(G^2*r)) :
    7 ≤ B ∧ (B=7 → r=3 ∧ G=1) := by
  have hodd := Nat.odd_iff.mp ho
  have hr' := Nat.le_mul_of_pos_left r (pow_pos hp 2)
  constructor
  · by_contra! h
    have hB : B=5 := by
      rcases (show B=1 ∨ B=3 ∨ B=5 by omega) with h1|h3|h5 <;> omega
    have hr1 : r=1 := by omega
    rw [hB] at hb
    rw [hr1,mul_one] at h3 hbound
    have hG : G=1 ∨ G=2 := by
      by_contra! hh
      have := Nat.pow_le_pow_left (show 3 ≤ G by omega) 2
      omega
    have hn3 : 3 ∣ n-1 := by
      rcases Nat.prime_three.dvd_mul.mp h3 with h|h
      · exact h
      have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    exact not_five hn hs hG hn3 hb h4 hpos
  · intro h
    have hr3 : r=3 := by omega
    rw [hr3] at hbound
    refine ⟨hr3,?_⟩
    by_contra! hh
    have := Nat.pow_le_pow_left (show 2 ≤ G by omega) 2
    omega

end Label

theorem i3_middle_group {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let M := (n-2)/2
    let B := M.gcd (j-1)
    let G := n.gcd j
    7 ≤ B ∧ ∃ A r : ℕ, 0 < A ∧ 0 < r ∧ M = A*B ∧ A ∣ j*(n-j) ∧
      3*(j*(n-j)) = (n-1)*(G^2*r)*A ∧ 2*(G^2*r) < 3*B ∧ 8 ∣ r+3*B ∧
      3 ∣ (n-1)*(G^2*r) ∧ (B=7 → r=3 ∧ G=1) := by
  obtain ⟨G,N,J,K,X,C,q,hgcd,hn,hcol,hN,hjk,hs,-,ho,hX,-,-,d⟩ :=
    i3_cover_coordinates hj hjn hg
  obtain ⟨h4,hlt,-,h2⟩ := i3_constraints hj hjn hg
  obtain ⟨hv,hl⟩ := i3_frontier hj hjn hg
  have hp := d.gpos
  have hcp := d.cpos
  have hL : 12 < N := by
    by_contra! h
    have hn' := d.size
    have h1 : G ≤ G^3 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
    have ht := Nat.le_mul_of_pos_left (G^3) hcp
    have := Nat.mul_le_mul (show G ≤ 48 by omega) h
    omega
  have hx8 := Label.X_mod d (Cover.eight hs hL) ho
  let M := (n-2)/2
  let B := M.gcd (j-1)
  have hm : 2*M=n-2 := by unfold M; omega
  have hm8 : M%8=7 := by omega
  have hb : B ∣ M := Nat.gcd_dvd_left _ _
  have hbo := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : M%2=1)) hb
  have hbp : 0 < B := Nat.gcd_pos_of_pos_left _ (by omega : 0 < M)
  obtain ⟨A,hA⟩ := hb
  rw [mul_comm] at hA
  have hap := Nat.pos_of_mul_pos_right (show 0 < A*B by omega)
  have had := Label.middle_split (n := n) (j := j) (c := n-j) (by omega) hj
    (by omega) hm (show B=M.gcd (j-1) by rfl) hA h2
  have hK : n-j=G*K := by rw [hn,hcol,hN,mul_add]; omega
  have he : 3*(j*(n-j))=(n-1)*G^2*X := by
    rw [hK,hcol]
    linear_combination G^2*hX
  have ham : A ∣ M := ⟨B,hA⟩
  have ha2 : A ∣ n-2 := ham.trans ⟨2,by omega⟩
  have han : A.Coprime (n-1) := by
    apply Nat.Coprime.of_dvd_left ha2
    rw [show n-1=n-2+1 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hag : A.Coprime G := by
    apply Nat.Coprime.of_dvd_right (show G ∣ n from ⟨_,hn⟩)
    rw [show n=2*M+2 by omega]
    rw [show 2*M+2=2+(2*B)*A by rw [hA]; ring]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_two_right.mpr
        (Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : M%2=1)) ham))
  obtain ⟨r,hr⟩ := (han.mul_right (hag.pow_right 2)).dvd_of_dvd_mul_left
    (show A ∣ (n-1)*G^2*X by rw [← he]; exact had.mul_left 3)
  have hrp : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ d.xpos : 0 < A*r)
  have he' : 3*(j*(n-j))=(n-1)*(G^2*r)*A := by rw [he,hr]; ring
  have hb' : 2*(G^2*r)<3*B := by
    have hd := Label.midpoint hj hjn hg
    apply Nat.lt_of_mul_lt_mul_left (a := 2*(n-1)*A)
    rw [show n-2=2*(A*B) by omega] at hd
    nlinarith only [hd,he']
  have h3 : 3 ∣ (n-1)*(G^2*r) := by
    obtain ⟨v,hv⟩ := had
    exact ⟨v,by apply Nat.eq_of_mul_eq_mul_right hap; rw [← he',hv]; ring⟩
  have hmod : 8 ∣ r+3*B := by
    have hBX : B*X=M*r := by rw [hA,hr]; ring
    have h1 : B*X ≡ B*3 [MOD 8] := (show X ≡ 3 [MOD 8] from hx8).mul_left B
    have h2 : M*r ≡ 7*r [MOD 8] := (show M ≡ 7 [MOD 8] from hm8).mul_right r
    rw [hBX,mul_comm B] at h1
    unfold Nat.ModEq at h1 h2
    omega
  obtain ⟨h7,h7'⟩ := Label.minimum hn hs h4 (by omega) hbo (show B ∣ M from Nat.gcd_dvd_left _ _) hp hrp hb' hmod h3
  rw [← hgcd]
  exact ⟨h7,A,r,hap,hrp,hA,had,he',hb',hmod,h3,h7'⟩

end Erdos699I3
