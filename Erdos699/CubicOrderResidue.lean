module

public import Erdos699.CubicOrderBoundary
import all Erdos699.CubicOrderBoundary

/-!
# Residues of the product in the column-order bound

Write G=2^t v with v odd, K=mG²r and W=m²G 2^(3t)w.
The reduction modulo eight retains v. At three the corrected product is
controlled by the middle coordinate A K and by the original divisibility
of the falling cubic, including the factor of three.
-/

@[expose] public section
namespace Erdos699I3
namespace Order

variable {n j G A B K V W t v L r w m : ℕ}

private theorem Data.productEight (x : Data n j G A B K V)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    {J : ℕ} (hJ : j=G*J) (ho : Odd J)
    (hG : G=2^t*v) (hv : Odd v)
    (hL : A*B+1=G*(2^t)^3*L) (h8 : 8 ∣ L)
    (hW : B^2*W=A*K^2+(A*B+1)*(9*B-3*K))
    (hm : Odd m) (hk : K=m*G^2*r) (hw : W=m^2*(G*(2^t)^3)*w) (hr : Odd r) :
    r*w ≡ 3*m*v [MOD 8] := by
  have hg := x.gpos
  have h0 : B^2*m^2*w=A*m^2*v^3*r^2+L*(9*B-3*K) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < G*(2^t)^3 by positivity)
    rw [hw,hL] at hW
    rw [hk,hG] at hW ⊢
    linarith only [hW]
  have hb : B^2 ≡ 1 [MOD 8] := Cover.odd_square x.odd
  have hm2 : m^2 ≡ 1 [MOD 8] := Cover.odd_square hm
  have hv3 : v^3 ≡ v [MOD 8] := by
    have h : v^2 ≡ 1 [MOD 8] := Cover.odd_square hv
    simpa [pow_succ] using h.mul_right v
  have hr2 : r^2 ≡ 1 [MOD 8] := Cover.odd_square hr
  have hW8 : w ≡ A*v [MOD 8] := by
    have hl : L ≡ 0 [MOD 8] := Nat.modEq_zero_iff_dvd.mpr h8
    have h1 := ((hb.mul hm2).mul_right w).symm
    have h2 := (((hm2.mul_left A).mul hv3).mul hr2).add (hl.mul_right (9*B-3*K))
    rw [h0] at h1
    simpa using h1.trans h2
  let N := 2*((2^t)^3*L)
  have hn : n = G*N := by rw [x.row,hL]; unfold N; ring
  have hN : 8 ∣ N := (h8.mul_left _).mul_left _
  have hnn : 8 ∣ n := hn ▸ hN.mul_left _
  have hle : J ≤ N :=
    Nat.le_of_mul_le_mul_left (show G*J ≤ G*N by rw [← hJ,← hn]; omega) hg
  have hc : n-j=G*(N-J) := by rw [hn,hJ,Nat.mul_sub]
  have he : 3*(J*(N-J))=(n-1)*(A*m*r) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    have he := x.unshift hj hjn
    rw [hk,hc,hJ] at he
    linarith only [he]
  have hn8 : n-1 ≡ 7 [MOD 8] := by unfold Nat.ModEq; omega
  have hc8 : N-J ≡ 7*J [MOD 8] := by unfold Nat.ModEq; omega
  have hj2 : J^2 ≡ 1 [MOD 8] := Cover.odd_square ho
  have hA : A*m*r ≡ 3 [MOD 8] := by
    have h1 := (hn8.mul_right (A*m*r)).symm
    rw [← he] at h1
    have h2 := h1.trans ((hc8.mul_left J).mul_left 3)
    rw [show 3*(J*(7*J))=7*3*J^2 by ring] at h2
    have h3 := h2.trans (hj2.mul_left (7*3))
    rw [mul_one] at h3
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 8 7=1) h3
  calc
    r*w ≡ r*(A*v) [MOD 8] := hW8.mul_left _
    _ = A*r*v := by ring
    _ ≡ m^2*(A*r*v) [MOD 8] := by simpa using (hm2.mul_right (A*r*v)).symm
    _ = A*m*r*m*v := by ring
    _ ≡ 3*m*v [MOD 8] := (hA.mul_right m).mul_right v

private theorem product_identity {k u W' h : ℕ}
    (he : W'+(h*B-k)*u=h^2*A) (hle : k ≤ h*B)
    (ha : u*B^2+h=A*k) :
    (A*B)^2*(k*W')+h*(A*B)*(A*k)^2+h*(A*k)^2 =
      h^2*(A*B)^2*(A*k)+h^2*(A*B)*(A*k)+(A*k)^3 := by
  have ht : W'+h*B*u=h^2*A+k*u := by
    rw [← he,add_assoc,← add_mul,Nat.sub_add_cancel hle]
  linear_combination A^2*B^2*k*ht + A^2*k^2*ha - h*A^2*B*k*ha

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem nine_table : ∀ M P F : Fin 9,
    M.val%3=1 → (2*M.val+1)*P.val%9=3 →
    (M.val^2*F.val+3*M.val*P.val^2+3*P.val^2)%9=P.val^3%9 →
    ((2*M.val+2)%9=4 ∧ F.val=4) ∨ ((2*M.val+2)%9=7 ∧ F.val=5) := by decide +kernel

private theorem first_nine {M P F : ℕ} (hm : M%3=1)
    (hp : (2*M+1)*P%9=3)
    (hi : M^2*F+3*M*P^2+3*P^2=3^2*M^2*P+3^2*M*P+P^3) :
    ((2*M+2)%9=4 ∧ F%9=4) ∨ ((2*M+2)%9=7 ∧ F%9=5) := by
  have hx : M ≡ M%9 [MOD 9] := (Nat.mod_mod _ _).symm
  have hy : P ≡ P%9 [MOD 9] := (Nat.mod_mod _ _).symm
  have hz : F ≡ F%9 [MOD 9] := (Nat.mod_mod _ _).symm
  have h1 := ((hx.mul_left 2).add_right 1).mul hy
  have h2 := (((hx.pow 2).mul hz).add
    ((hx.mul_left 3).mul (hy.pow 2))).add ((hy.pow 2).mul_left 3)
  rw [hi] at h2
  have h3 := hy.pow 3
  unfold Nat.ModEq at h1 h2 h3
  have h4 := ((show M ≡ M%9 [MOD 9] from hx).mul_left 2).add_right 2
  unfold Nat.ModEq at h4
  rw [h4]
  apply nine_table ⟨M%9,by omega⟩ ⟨P%9,by omega⟩ ⟨F%9,by omega⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; rw [show 3^2*M^2*P+3^2*M*P+P^3=9*(M^2*P+M*P)+P^3 by ring] at h2
    omega

private theorem Data.firstResidue (x : Data n j G A B K V)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hfall : (n-1)*(n-2) ∣ j*(j-1)*(j-2))
    (hn : 3 ∣ n-1) (he : W+(3*B-K)*V=9*A) :
    27 ∣ K*W ∨ (n%9=4 ∧ K*W%9=4) ∨ (n%9=7 ∧ K*W%9=5) := by
  have hrow := x.row
  have hA : ¬3 ∣ A := by
    intro h; have := h.mul_right B; omega
  have hB : ¬3 ∣ B := by
    intro h; have := h.mul_left A; omega
  have hp := x.product
  by_cases hk : 3 ∣ K
  · have hV : 3 ∣ V := by
      have := hk.mul_left A
      exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hB).pow_right 2).dvd_of_dvd_mul_right
        (by omega)
    have h9 : 9 ∣ (3*B-K)*V := Nat.mul_dvd_mul (by omega : 3 ∣ 3*B-K) hV
    exact .inl (Nat.mul_dvd_mul hk (show 9 ∣ W by omega))
  have hu := x.unshift hj hjn
  have hd : n-1 ∣ j*(j-1)*(j-2) := (dvd_mul_right _ _).trans hfall
  have h3 : 3 ∣ j-2 := by
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hA).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr hk)
    apply hc.dvd_of_dvd_mul_left
    obtain ⟨q,hq⟩ := hd
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < n-1 by omega)
    have hi : (n-1)*(A*K*(j-2))+(n-1)*3*q=(n-1)*3*(j*(j-2)) := by
      zify [show 1 ≤ j by omega,show 2 ≤ j by omega,show 1 ≤ n by omega,
        show j ≤ n by omega] at hu hq ⊢
      linear_combination -(j-2)*hu - 3*hq
    exact (Nat.dvd_add_left (dvd_mul_right _ q)).mp (hi ▸ dvd_mul_right _ _)
  have hj3 : j ≡ 2 [MOD 3] := by unfold Nat.ModEq; omega
  have hc3 : n-j ≡ 2 [MOD 3] := by unfold Nat.ModEq; omega
  have h9 : 3*(j*(n-j)) ≡ 3*(2*2) [MOD 9] := (hj3.mul hc3).mul_left' 3
  rw [hu,show n-1=2*(A*B)+1 by omega] at h9
  have hi := product_identity (h:=3) he (by have := x.small; omega) hp
  have hz := first_nine (by omega : A*B%3=1) (P:=A*K) h9 hi
  rw [show 2*(A*B)+2=n by omega] at hz
  exact Or.inr hz

private theorem Data.lostResidue (x : Data n j G A B K V)
    (hj : 3 < j) (hjn : 2*j ≤ n) (hn : 3 ∣ n) (hj3 : ¬3 ∣ j)
    (he : W+(3*B-K)*V=9*A)
    {k W' : ℕ} (hk : K=3*k) (hw : W=9*W') :
    k*W' ≡ 1 [MOD 9] := by
  obtain ⟨u,hu⟩ := (x.three (by omega)).2
  have hrow := x.row
  have ha : ¬3 ∣ A := by intro h; have := h.mul_right B; omega
  have hb : ¬3 ∣ B := by intro h; have := h.mul_left A; omega
  have h1 : 3 ∣ (j-1)*(n-j-1) := by
    rcases (show 3 ∣ j-1 ∨ 3 ∣ n-j-1 by omega) with h|h
    · exact h.mul_right _
    · exact h.mul_left _
  have h2 : (j-1)*(n-j-1)=(n-1)*(u*B^2) := by
    have := x.shifted
    rw [hu] at this
    linarith only [this]
  have hd : 3 ∣ u := by
    rw [h2] at h1
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hb).pow_right 2).dvd_of_dvd_mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ n-1)).dvd_of_dvd_mul_left h1)
  have hP : A*k=u*B^2+1 := by
    have := x.product
    rw [hu,hk] at this
    linarith only [this]
  have hkb : 3 ∣ k+B := by
    apply (Nat.prime_three.coprime_iff_not_dvd.mpr ha).dvd_of_dvd_mul_left
    rw [mul_add,hP]
    have := hd.mul_right (B^2)
    omega
  have hW : W'+(B-k)*u=A := by
    rw [hk,hw,hu,← Nat.mul_sub] at he
    linarith only [he]
  have hle : k ≤ B := by have := x.small; omega
  have hi : k*W'+3*u*k*B=1+u*(k+B)^2 := by
    zify [hle] at hW hP ⊢
    linear_combination k*hW+hP
  have h9 : 9 ∣ 3*u*k*B := ((Nat.mul_dvd_mul (dvd_refl 3) hd).mul_right k).mul_right B
  have h9' : 9 ∣ u*(k+B)^2 := (pow_dvd_pow_of_dvd hkb 2).mul_left u
  unfold Nat.ModEq
  omega

private theorem Data.allPowers (x : Data n j G A B K V)
    (hG : G=2^t*v)
    (hrow : ∃ a d : ℕ, (d=1 ∨ d=3) ∧ n=G*d*2^a ∧ 36 ≤ a) :
    ∃ L : ℕ, A*B+1=G*(2^t)^3*L ∧ 8 ∣ L ∧
      ∃ a d : ℕ, (d=1 ∨ d=3) ∧ L=d*2^a := by
  by_cases ht : 16 ≤ 2^t
  · obtain ⟨L,hL,h8,_,hd⟩ := x.half_power hG ht
    exact ⟨L,hL,h8,hd⟩
  have hlt : t < 4 := by
    by_contra! h
    exact ht (Nat.pow_le_pow_right (by decide : 0<2) h)
  obtain ⟨a,d,hd,hn,ha⟩ := hrow
  let b := a-(3*t+1)
  have hb : 3 ≤ b := by unfold b; omega
  refine ⟨d*2^b,?_,(pow_dvd_pow 2 hb).mul_left d,b,d,hd,rfl⟩
  have he : a=t*3+b+1 := by unfold b; omega
  rw [he,pow_succ,pow_add,pow_mul] at hn
  linarith only [hn,x.row]

private theorem Data.noSecondUnit (x : Data n j G A B K V)
    (hG : G=2^t*v) (hv : Odd v)
    (hL : A*B+1=G*(2^t)^3*L)
    (hd : ∃ a d : ℕ, (d=1 ∨ d=3) ∧ L=d*2^a)
    (he : W+(3*B-K)*V=9*A)
    (hW : B^2*W=A*K^2+(A*B+1)*(9*B-3*K))
    (hk : K=3*G^2) (hw : W=9*(G*(2^t)^3)) : False := by
  have hg := x.gpos
  have ht : 0 < G*(2^t)^3 := by positivity
  have hp := x.bmin
  have hB : B < L := by
    apply Nat.lt_of_mul_lt_mul_left (a:=G*(2^t)^3)
    rw [← hL]
    linarith only [Nat.mul_le_mul_right B (show 9*(G*(2^t)^3) ≤ 9*A by omega)]
  have hvg : v ≤ G := hG ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have hvg2 : v ≤ G^2 := by nlinarith
  have hb : 2*G^2 < B := by have := x.small; omega
  have hz : B^3+v^3+L*(G^2*B)=L*(G^4+B^2) := by
    have h1 : B^2*W+(A*B+1)*(3*K)=A*K^2+(A*B+1)*(9*B) := by
      rw [hW,add_assoc,← mul_add,Nat.sub_add_cancel (by omega : 3*K ≤ 9*B)]
    have h2 : B^3*W+K^2+(G*(2^t)^3*L)*(3*K*B)=(G*(2^t)^3*L)*(K^2+9*B^2) := by
      rw [← hL]
      linear_combination B*h1
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*(G*(2^t)^3) by positivity)
    rw [hw,hk,hG] at h2
    rw [hG]
    linarith only [h2]
  have hdv : L ∣ B^3+v^3 :=
    (Nat.dvd_add_left (dvd_mul_right _ (G^2*B))).mp (hz ▸ dvd_mul_right _ _)
  have hl := cube_sum x.odd hv hd hdv
  have hl' : L=B+v := by
    obtain ⟨a,ha⟩ := hl
    have : a<2 := Nat.lt_of_mul_lt_mul_left (show L*a<L*2 by omega)
    have : a=1 := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
    rwa [this,mul_one,eq_comm] at ha
  have hv' : G^2=v := by
    rw [hl'] at hz
    have heq : G^2*B+v^2=G^4+v*B := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < B+v by omega)
      linarith only [hz]
    by_contra h
    have hs := Nat.mul_lt_mul_of_pos_right (show G^2+v<B by omega) (show 0<G^2-v by omega)
    zify [hvg2] at hs heq
    linarith only [hs,heq]
  have hg1 : G=1 := by nlinarith
  have hv1 : v=1 := by omega
  have ht1 : 2^t=1 := by rw [hv1,mul_one] at hG; omega
  rw [hg1,ht1,hl',hv1] at hL
  have ha : A=1 := Nat.eq_of_mul_eq_mul_right (show 0 < B by omega)
    (show A*B=1*B by norm_num at hL ⊢; omega)
  have hpv := Nat.mul_pos x.vpos (pow_pos (show 0 < B by omega) 2)
  have hx := x.product
  rw [ha,hk,hg1] at hx
  omega

private theorem cubeResidue {a : ℕ} (ha : ¬3 ∣ a) : a^3%9=1 ∨ a^3%9=8 := by
  have h : a^3 ≡ (a%9)^3 [MOD 9] := (show a ≡ a%9 [MOD 9] from (Nat.mod_mod _ _).symm).pow 3
  unfold Nat.ModEq at h
  rw [h]
  have := Nat.mod_lt a (by decide : 0<9)
  generalize he : a%9=b at *
  interval_cases b <;> first | decide | omega

private theorem sixthTwo (t : ℕ) : (2^t)^6 ≡ 1 [MOD 9] := by
  rw [← pow_mul,mul_comm,pow_mul]
  simpa using (show 2^6 ≡ 1 [MOD 9] by decide).pow t

private theorem scaledProduct {k W' : ℕ} (hG : G=2^t*v)
    (hk : k=G^2*r) (hw : W'=G*(2^t)^3*w) :
    k*W' ≡ v^3*(r*w) [MOD 9] := by
  rw [hk,hw,hG,show (2^t*v)^2*r*(2^t*v*(2^t)^3*w)=(2^t)^6*(v^3*(r*w)) by ring]
  simpa using (sixthTwo t).mul_right (v^3*(r*w))

private theorem Data.firstScaled (x : Data n j G A B K V)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hfall : (n-1)*(n-2) ∣ j*(j-1)*(j-2))
    (hn : 3 ∣ n-1) (he : W+(3*B-K)*V=9*A)
    (hG : G=2^t*v) (hk : K=G^2*r) (hw : W=G*(2^t)^3*w) :
    27 ∣ r*w ∨ (n%9=4 ∧ v^3*(r*w)%9=4) ∨ (n%9=7 ∧ v^3*(r*w)%9=5) := by
  have hres := scaledProduct hG hk hw
  unfold Nat.ModEq at hres
  rcases x.firstResidue hj hjn hfall hn he with h|h
  · left
    have hgn : G ∣ n := by
      obtain ⟨a,d,_,hd⟩ := x.reduced
      rw [x.row,hd]
      exact ((dvd_mul_right _ _).mul_right _).mul_left _
    have hG3 : ¬3 ∣ G := by intro h; have := h.trans hgn; omega
    have hc : Nat.Coprime 3 (G*2^t) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hG3).mul_right
        ((show Nat.Coprime 3 2 by decide).pow_right _)
    apply ((hc.pow_left 3).pow_right 3).dvd_of_dvd_mul_left
    rw [show (G*2^t)^3*(r*w)=K*W by rw [hk,hw]; ring]
    exact h
  · omega

private theorem firstMin {R : ℕ} (hv : Odd v) (hnv : ¬3 ∣ v) (hp : 0 < R)
    (h8 : R ≡ 3*1*v [MOD 8])
    (h9 : 27 ∣ R ∨ (n%9=4 ∧ v^3*R%9=4) ∨ (n%9=7 ∧ v^3*R%9=5)) :
    5 ≤ R ∧ (v%8=1 → 27 ≤ R) ∧ (v%8=3 → 41 ≤ R) ∧
    (v%8=5 → 23 ≤ R) ∧ ((n+3*v)%9≠1 → 13 ≤ R) ∧ (9 ∣ n-1 → 27 ≤ R) := by
  have h1 := Nat.odd_iff.mp hv
  unfold Nat.ModEq at h8
  have hs : (v%3=1 ∧ v^3%9=1) ∨ (v%3=2 ∧ v^3%9=8) := by
    have h : v^3 ≡ (v%9)^3 [MOD 9] := (show v ≡ v%9 [MOD 9] from (Nat.mod_mod _ _).symm).pow 3
    unfold Nat.ModEq at h
    have := Nat.mod_lt v (by decide : 0<9)
    generalize he : v%9=b at *
    interval_cases b <;> norm_num at h <;> omega
  rw [Nat.mul_mod (v^3) R] at h9
  rcases hs with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] at h9 <;> omega

private theorem secondMin {R : ℕ} (hv : Odd v) (hmin : 3 ≤ R)
    (h8 : R ≡ 3*3*v [MOD 8]) (h9 : v^3*R ≡ 1 [MOD 9]) :
    17 ≤ R ∧ (v=1 → 73 ≤ R) := by
  have hv3 : ¬3 ∣ v := by
    intro h
    have := (h.trans (dvd_pow_self _ (by decide : 3 ≠ 0))).mul_right R
    exact Nat.prime_three.not_dvd_one ((h9.dvd_iff (by decide : 3 ∣ 9)).mp this)
  have ho := Nat.odd_iff.mp hv
  unfold Nat.ModEq at h8 h9
  constructor
  · rw [Nat.mul_mod] at h9
    rcases cubeResidue hv3 with h|h <;> rw [h] at h9 <;> omega
  · rintro rfl
    norm_num at h9
    omega

end Order

/-- The exact residual product, now including small powers of two in the
column. Its residue mod 8 remembers the odd part of the gcd. Its residue
mod 9 also records the row in the denominator-three case. -/
theorem i3_column_residue {n j t v : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hG : n.gcd j=2^t*v) (hv : Odd v) :
    let G := n.gcd j
    let B := ((n-2)/2).gcd (j-1)
    ∃ m R : ℕ,
      (∃ A K V W, Order.Data n j G A B K V ∧ W+(3*B-K)*V=9*A ∧
        K*W=m^3*(G*2^t)^3*R) ∧
      3 ≤ R ∧ R ≡ 3*m*v [MOD 8] ∧ 16*m^3*(G*2^t)^3*R < 81*n ∧
      (3 ∣ n-1 → m=1 ∧ (27 ∣ R ∨ (n%9=4 ∧ v^3*R%9=4) ∨ (n%9=7 ∧ v^3*R%9=5))) ∧
      (¬3 ∣ n-1 → m=3 ∧ (3 ∣ n → ¬3 ∣ j → v^3*R ≡ 1 [MOD 9])) := by
  obtain ⟨A,K,V,x⟩ := Order.of_bad hj hjn hg
  obtain ⟨f⟩ := Form.exists_model hj hjn hg
  let G := n.gcd j
  have hJ : j=G*f.J := f.col.trans (by rw [f.gcd])
  obtain ⟨a,d,_,_,hd,hn,ha,_⟩ := i3_hessian_profile hj hjn hg
  obtain ⟨L,hL,h8,hd'⟩ := x.allPowers hG ⟨a,d,hd,hn,ha⟩
  obtain ⟨W,hp,he,hW,hb⟩ := x.auxiliary
  obtain ⟨hdiv,h9⟩ := x.scale_dvd hG hL he hW
  by_cases h3 : 3 ∣ n-1
  · obtain ⟨r,hr⟩ := x.lower
    obtain ⟨w,hw⟩ := hdiv
    have hro := x.oddR hj hjn hJ f.odd hr
    have hm := x.productEight hj hjn hJ f.odd hG hv hL h8 hW
      (by decide : Odd 1) (by simpa using hr : K=1*G^2*r)
      (by simpa using hw : W=1^2*(G*(2^t)^3)*w) hro
    have hres := x.firstScaled hj hjn (i3_constraints hj hjn hg).2.2.2 h3 he hG hr hw
    have hnv : ¬3 ∣ v := by
      intro h
      have := (((h.mul_left (2^t)).mul_right d).mul_right (2^a))
      rw [hG] at hn
      omega
    have hpos : 0 < r*w := Nat.mul_pos (Nat.pos_of_mul_pos_left
      (show 0 < G^2*r by rw [← hr]; exact x.kpos)) (Nat.pos_of_mul_pos_left
      (show 0 < G*(2^t)^3*w by rw [← hw]; exact hp))
    have hmin := (Order.firstMin hv hnv hpos hm hres).1
    refine ⟨1,r*w,⟨A,K,V,W,x,he,?_⟩,by omega,hm,?_,fun _ => ⟨rfl,hres⟩,by omega⟩
    · rw [hr,hw]; ring
    · rw [hr,hw] at hb; linarith only [hb]
  obtain ⟨r,hr⟩ := (x.three h3).1
  obtain ⟨w,hw⟩ := h9 h3
  have hr' : K=G^2*(3*r) := by rw [hr]; ring
  have hro := (Nat.odd_mul.mp (x.oddR hj hjn hJ f.odd hr')).2
  have hm := x.productEight hj hjn hJ f.odd hG hv hL h8 hW
    (by decide : Odd 3) hr hw hro
  have hmin : 3 ≤ r*w := by
    by_contra! h
    have h1 : r*w=1 := by
      have := Nat.odd_iff.mp hv
      unfold Nat.ModEq at hm
      omega
    have h2 : r=1 ∧ w=1 := ⟨Nat.eq_one_of_dvd_one ⟨w,h1.symm⟩,
      Nat.eq_one_of_dvd_one ⟨r,by rw [mul_comm,h1]⟩⟩
    rw [h2.1,mul_one] at hr
    rw [h2.2,mul_one] at hw
    exact x.noSecondUnit hG hv hL hd' he hW hr hw
  refine ⟨3,r*w,⟨A,K,V,W,x,he,?_⟩,hmin,hm,?_,by omega,fun _ => ⟨rfl,?_⟩⟩
  · rw [hr,hw]; ring
  · rw [hr,hw] at hb; linarith only [hb]
  intro hn3 hj3
  have hres := x.lostResidue hj hjn hn3 hj3 he
    (show K=3*(G^2*r) by rw [hr]; ring)
    (show W=9*(G*(2^t)^3*w) by rw [hw]; ring)
  exact (Order.scaledProduct hG (rfl : G^2*r=G^2*r)
    (rfl : G*(2^t)^3*w=G*(2^t)^3*w)).symm.trans hres

/-- Bounds resolved by the odd part of the gcd, including the two cases
where one power of three was lost in the original reduction. -/
theorem i3_column_residue_bounds {n j t v : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hG : n.gcd j=2^t*v) (hv : Odd v) :
    let P := (n.gcd j*2^t)^3
    (3 ∣ n-1 →
      ((v%8=1 ∨ 9 ∣ n-1) → 16*P < 3*n) ∧
      (v%8=3 → 656*P < 81*n) ∧
      (v%8=5 → 368*P < 81*n) ∧
      ((n+3*v)%9≠1 → 208*P < 81*n)) ∧
    (¬3 ∣ n-1 →
      (v%8=1 → 48*P < n) ∧
      (v%8=5 → 80*P < 3*n) ∧
      (v%8=7 → 112*P < 3*n)) ∧
    (3 ∣ n → ¬3 ∣ j → 272*P < 3*n ∧ (v=1 → 1168*P < 3*n)) := by
  obtain ⟨m,R,_,hmin,h8,hb,hfirst,hsecond⟩ := i3_column_residue hj hjn hg hG hv
  let P := (n.gcd j*2^t)^3
  change 16*m^3*P*R < 81*n at hb
  have ha (q : ℕ) (hq : q ≤ R) : 16*m^3*P*q < 81*n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hq) hb
  dsimp [P] at ha
  refine ⟨?_,?_,?_⟩
  · intro hn
    obtain ⟨rfl,h9⟩ := hfirst hn
    have hnv : ¬3 ∣ v := by
      intro h
      have := (show 3 ∣ n.gcd j by rw [hG]; exact h.mul_left _).trans (Nat.gcd_dvd_left _ _)
      omega
    obtain ⟨_,h1,h3,h5,h13,h27⟩ := Order.firstMin hv hnv (by omega) h8 h9
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have hq : 27 ≤ R := h.elim h1 h27
      linarith only [ha 27 hq]
    · linarith only [ha 41 (h3 h)]
    · linarith only [ha 23 (h5 h)]
    · linarith only [ha 13 (h13 h)]
  · intro hn
    obtain ⟨rfl,_⟩ := hsecond hn
    unfold Nat.ModEq at h8
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · linarith only [ha 9 (by omega)]
    · linarith only [ha 5 (by omega)]
    · linarith only [ha 7 (by omega)]
  · intro hn hj3
    obtain ⟨rfl,h9⟩ := hsecond (by omega)
    obtain ⟨h17,h73⟩ := Order.secondMin hv hmin h8 (h9 hn hj3)
    exact ⟨by linarith only [ha 17 h17],fun h => by linarith only [ha 73 (h73 h)]⟩

/-- Two uniform improvements valid for every power of two dividing the
column and every odd divisor of the row, with neither assumed maximal. -/
theorem i3_column_three_bounds {n j t : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (ht : 2^t ∣ j) :
    let G := n.gcd j
    (9 ∣ n-1 → 16*(G*2^t)^3 < 3*n ∧
      ∀ u : ℕ, u ∣ n → Odd u → 16*(2^t)^6*u^3 < 3*n) ∧
    (3 ∣ n → ¬3 ∣ j → 272*(G*2^t)^3 < 3*n ∧
      ∀ u : ℕ, u ∣ n → Odd u → 272*(2^t)^6*u^3 < 81*n) := by
  obtain ⟨f⟩ := Form.exists_model hj hjn hg
  let G := n.gcd j
  have hp : 0 < G := Nat.gcd_pos_of_pos_left _ (by omega)
  have hJ : j=G*f.J := f.col.trans (by rw [f.gcd])
  have hT : 2^t ∣ G := ((Nat.coprime_two_left.mpr f.odd).pow_left t).dvd_of_dvd_mul_right
    (hJ ▸ ht)
  obtain ⟨s,v,hv,hG⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have hts : 2^t ≤ 2^s := Nat.le_of_dvd (by positivity)
    (((Nat.coprime_two_left.mpr hv).pow_left t).dvd_of_dvd_mul_right (hG ▸ hT))
  have hle := Nat.pow_le_pow_left (Nat.mul_le_mul_left G hts) 3
  obtain ⟨h1,_,h3⟩ := i3_column_residue_bounds hj hjn hg hG hv
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  constructor
  · intro hn
    have h := (h1 (by omega)).1 (.inr hn)
    have hx : 16*(G*2^t)^3 < 3*n := by linarith only [h,hle]
    refine ⟨hx,?_⟩
    intro u hu ho
    have hco := (Nat.coprime_two_left.mpr ho).pow_left t
    have hd : u ∣ G := (Cover.odd_divisor_split (by omega) hu ho h0).resolve_right (by omega)
    have hl : 2^t*u ≤ G := Nat.le_of_dvd hp (hco.mul_dvd_of_dvd_of_dvd hT hd)
    linarith only [hx,Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^t) hl) 3]
  · intro hn hj3
    have h := (h3 hn hj3).1
    have hx : 272*(G*2^t)^3 < 3*n := by linarith only [h,hle]
    refine ⟨hx,?_⟩
    intro u hu ho
    have hco := (Nat.coprime_two_left.mpr ho).pow_left t
    have hd : u ∣ 3*G := by
      rcases Cover.odd_divisor_split (by omega) hu ho h0 with h'|⟨h',_⟩
      · exact h'.mul_left _
      exact h'
    have hl : 2^t*u ≤ 3*G := Nat.le_of_dvd (by positivity)
      (hco.mul_dvd_of_dvd_of_dvd (hT.mul_left 3) hd)
    linarith only [hx,Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^t) hl) 3]

end Erdos699I3
