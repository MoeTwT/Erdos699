module

public import Erdos699.CubicOrder

/-!
# The first two possible odd products at the dyadic threshold

After removing the gcd and powers of two in the column-order estimate,
the residual factors r and w are positive and odd. A sum of cubes excludes
r w = 1 simultaneously for all odd parts of the row. Reduction modulo three
also excludes r w = 3 in the two cases in which the factor 3 is lost.
-/

@[expose] public section
namespace Erdos699I3
namespace Order

private theorem cube_sum {B v L : ℕ} (ho : Odd B) (hv : Odd v)
    (hL : ∃ a d : ℕ, (d=1 ∨ d=3) ∧ L=d*2^a) (hd : L ∣ B^3+v^3) :
    L ∣ B+v := by
  let C := B^2+v^2-B*v
  have hc : C+B*v=B^2+v^2 :=
    Nat.sub_add_cancel (by nlinarith only [sq_nonneg ((B:ℤ)-v),Nat.zero_le (B*v)])
  have hodd : Odd C := by
    have := Nat.odd_iff.mp (ho.mul hv)
    have := Nat.odd_iff.mp (ho.pow (n:=2))
    have := Nat.odd_iff.mp (hv.pow (n:=2))
    exact Nat.odd_iff.mpr (by omega)
  have hfact : (B+v)*C=B^3+v^3 := by linear_combination (B+v)*hc
  obtain ⟨a,d,h,hL'⟩ := hL
  have h2 : 2^a ∣ B+v := by
    apply ((Nat.coprime_two_left.mpr hodd).pow_left a).dvd_of_dvd_mul_right
    rw [hfact]
    exact (show 2^a ∣ L by rw [hL']; exact dvd_mul_left _ _).trans hd
  rw [hL']
  rcases h with rfl|rfl
  · simpa using h2
  have h3 : 3 ∣ B^3+v^3 := (show 3 ∣ L by rw [hL']; exact dvd_mul_right _ _).trans hd
  have hu : 3 ∣ (B+v)^3 := by
    rw [show (B+v)^3=(B^3+v^3)+3*(B*v*(B+v)) by ring]
    exact dvd_add h3 (dvd_mul_right _ _)
  exact ((show Nat.Coprime 3 2 by decide).pow_right a).mul_dvd_of_dvd_of_dvd
    (Nat.prime_three.dvd_of_dvd_pow hu) h2

private theorem no_unit_product {G v B L h : ℕ} (ho : Odd B) (hv : Odd v)
    (hG : 8 ∣ G) (h8 : 8 ∣ L) (hsmall : v < L) (hb : B < h^2*L)
    (hL : ∃ a d : ℕ, (d=1 ∨ d=3) ∧ L=d*2^a)
    (hh : h=1 ∨ (h=3 ∧ ¬3 ∣ G))
    (he : B^3+v^3+L*(h*G^2*B)=L*(G^4+h^2*B^2)) : False := by
  have hsum : L ∣ B^3+v^3 :=
    (Nat.dvd_add_left (dvd_mul_right _ (h*G^2*B))).mp (by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := cube_sum ho hv hL hsum
  have hk' : k ≤ h^2 := by
    have ht : L*k<L*(h^2+1) := by rw [← hk,mul_add,mul_one,mul_comm L]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left ht)
  let C := B^2+v^2-B*v
  have hc : C+B*v=B^2+v^2 :=
    Nat.sub_add_cancel (by nlinarith only [sq_nonneg ((B:ℤ)-v),Nat.zero_le (B*v)])
  have hfact : (B+v)*C=B^3+v^3 := by linear_combination (B+v)*hc
  have hx : k*C+h*G^2*B=G^4+h^2*B^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<L by omega)
    rw [mul_add,← mul_assoc,← hk,hfact,he]
  have hsum8 : 8 ∣ B^2+B*v := by
    rw [sq,← mul_add,hk]
    exact (h8.mul_right _).mul_left _
  have hC : C%8=3 := by
    have := Cover.odd_square ho
    have := Cover.odd_square hv
    omega
  have hk8 : k*3%8=1 := by
    have hC' : C ≡ 3 [MOD 8] := hC
    have hkC := hC'.mul_left k
    have hb' : B^2 ≡ 1 [MOD 8] := Cover.odd_square ho
    have hh' : h^2 ≡ 1 [MOD 8] := by rcases hh with rfl|⟨rfl,-⟩ <;> decide
    have hq := hh'.mul hb'
    have h1 : 8 ∣ h*G^2*B := ((h8of hG 2).mul_left h).mul_right B
    have h2 : 8 ∣ G^4 := h8of hG 4
    unfold Nat.ModEq at hkC hq
    omega
  rcases hh with rfl|⟨rfl,hn⟩
  · norm_num at hk'
    omega
  norm_num at hk'
  have hk3 : k=3 := by omega
  rw [hk3] at hx
  have hp : 3 ∣ G^4 := by
    apply (Nat.dvd_add_left (show 3 ∣ 3^2*B^2 by exact (by decide : 3 ∣ 3^2).mul_right _)).mp
    rw [← hx]
    exact dvd_add (dvd_mul_right _ _) ((dvd_mul_right _ _).mul_right _)
  exact hn (Nat.prime_three.dvd_of_dvd_pow hp)
where
  h8of {G : ℕ} (h : 8 ∣ G) (a : ℕ) (ha : a ≠ 0 := by decide) : 8 ∣ G^a :=
    h.trans (dvd_pow_self _ ha)

variable {n j G A B K V W t v L r w : ℕ}

private theorem Data.unshift (x : Data n j G A B K V) (hj : 3 < j) (hjn : 2*j ≤ n) :
    3*(j*(n-j))=(n-1)*(A*K) := by
  have h : (j-1)*(n-j-1)+(n-1)=j*(n-j) := by
    zify [show 1 ≤ j by omega,show 1 ≤ n by omega,show j ≤ n by omega,show 1 ≤ n-j by omega]
    ring
  rw [← h,mul_add,x.shifted,← x.product,mul_add (n-1),mul_comm 3 (n-1)]

private theorem Data.oddR (x : Data n j G A B K V) (hj : 3 < j) (hjn : 2*j ≤ n)
    {J R : ℕ} (hJ : j=G*J) (ho : Odd J) (he : K=G^2*R) : Odd R := by
  obtain ⟨a,d,_,hrow⟩ := x.reduced
  have hg := x.gpos
  have hn : n = G*(2*d*2^a) := by rw [x.row,hrow]; ring
  have hle : J ≤ 2*d*2^a := Nat.le_of_mul_le_mul_left
    (show G*J ≤ G*(2*d*2^a) by rw [← hJ,← hn]; omega) hg
  let J' := 2*d*2^a-J
  have hj' : n-j=G*J' := by rw [hn,hJ,← Nat.mul_sub]
  have ho' : Odd J' := by
    have := Nat.odd_iff.mp ho
    unfold J'
    rw [show 2*d*2^a=2*(d*2^a) by ring] at hle ⊢
    exact Nat.odd_iff.mpr (by omega)
  have he' : 3*(J*J')=(n-1)*A*R := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    have hu := x.unshift hj hjn
    rw [he,hj',hJ] at hu
    linarith only [hu]
  exact Odd.of_dvd_nat ((by decide : Odd 3).mul (ho.mul ho'))
    (he' ▸ dvd_mul_left R ((n-1)*A))

private theorem Data.half_power (x : Data n j G A B K V)
    (hG : G=2^t*v) (ht : 16 ≤ 2^t) :
    ∃ L : ℕ, A*B+1=G*(2^t)^3*L ∧ 8 ∣ L ∧ v<L ∧
      ∃ a d : ℕ, (d=1 ∨ d=3) ∧ L=d*2^a := by
  have hp := x.gpos
  have hv : 0 < v := Nat.pos_of_mul_pos_left (show 0 < 2^t*v by omega)
  have h16 : 16*v ≤ G := hG ▸ Nat.mul_le_mul_right _ ht
  have hB : 108+9*v < B := by
    nlinarith only [Nat.pow_le_pow_left h16 2,Nat.le_of_dvd x.kpos x.lower,
      x.small,hv,Nat.mul_le_mul_left v hv]
  obtain ⟨a,d,hd,he⟩ := x.reduced
  have hb := (x.column (show 2^t ∣ G from ⟨v,hG⟩)).1
  rw [x.row] at hb
  have hs : (2^t)^3*B < 9*(d*2^a) := by
    rw [he] at hb
    apply Nat.lt_of_mul_lt_mul_left (a:=G)
    linarith only [hb]
  have ha : t*3+3 ≤ a := by
    by_contra! h
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ t*3+2 by omega)
    rw [pow_add,pow_mul] at hu
    have hx := Nat.mul_le_mul_left ((2^t)^3) hB.le
    rcases hd with rfl|rfl <;> linarith only [hu,hs,hx,show 0 ≤ (2^t)^3*v by omega,show 0 ≤ (2^t)^3 by omega]
  let L := d*2^(a-t*3)
  have hhl : A*B+1=G*(2^t)^3*L := by
    unfold L
    rw [he,← pow_mul,show G*2^(t*3)*(d*2^(a-t*3))=G*d*(2^(t*3)*2^(a-t*3)) by ring,
      ← pow_add,Nat.add_sub_of_le (by omega)]
  refine ⟨L,hhl,(pow_dvd_pow 2 (by omega : 3 ≤ a-t*3)).mul_left d,?_,a-t*3,d,hd,rfl⟩
  rw [hhl] at hb
  have hu : B<9*L := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2*G*(2^t)^3)
    linarith only [hb]
  omega

private theorem Data.scale_dvd (x : Data n j G A B K V) (hG : G=2^t*v)
    (hL : A*B+1=G*(2^t)^3*L) (he : W+(3*B-K)*V=9*A)
    (hW : B^2*W=A*K^2+(A*B+1)*(9*B-3*K)) :
    G*(2^t)^3 ∣ W ∧ (¬3 ∣ n-1 → 9*(G*(2^t)^3) ∣ W) := by
  have ht : 2^t ∣ G := ⟨v,hG⟩
  have hf : G*(2^t)^3 ∣ (G^2)^2 := by
    rw [show (G^2)^2=G*G^3 by ring]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd ht 3)
  have hc := x.coprime.mul_left ((x.coprime.of_dvd_left ht).pow_left 3)
  have hd : G*(2^t)^3 ∣ W := by
    apply (hc.pow_right 2).dvd_of_dvd_mul_left
    rw [hW,hL]
    exact dvd_add ((hf.trans (pow_dvd_pow_of_dvd x.lower 2)).mul_left _)
      ((dvd_mul_right _ _).mul_right _)
  refine ⟨hd,?_⟩
  intro h
  obtain ⟨hk,hv⟩ := x.three h
  have h3 := (dvd_mul_right 3 _).trans hk
  by_cases hb : 3 ∣ B
  · have h9 : 9 ∣ (3*B-K)*V := Nat.mul_dvd_mul (by omega : 3 ∣ 3*B-K) hv
    exact ((hc.symm.of_dvd_left hb).pow_left 2).mul_dvd_of_dvd_of_dvd (by omega) hd
  have h9 : Nat.Coprime 9 B := (Nat.prime_three.coprime_iff_not_dvd.mpr hb).pow_left 2
  apply ((h9.mul_left hc).pow_right 2).dvd_of_dvd_mul_left
  rw [hW,hL]
  apply dvd_add
  · have hs := pow_dvd_pow_of_dvd hk 2
    rw [mul_pow] at hs
    exact ((Nat.mul_dvd_mul_left (3^2) hf).trans hs).mul_left _
  rw [mul_comm 9]
  exact Nat.mul_dvd_mul (dvd_mul_right _ _) (by omega : 9 ∣ 9*B-3*K)

private theorem Data.scaled (x : Data n j G A B K V)
    (hG : G=2^t*v) (ht : 16 ≤ 2^t) (hv : Odd v)
    (hL : A*B+1=G*(2^t)^3*L) (h8 : 8 ∣ L) (hl : v<L)
    (hd : ∃ a d : ℕ, (d=1 ∨ d=3) ∧ L=d*2^a)
    (hp : 0 < W) (he : W+(3*B-K)*V=9*A)
    (hW : B^2*W=A*K^2+(A*B+1)*(9*B-3*K)) (hbound : 16*K*W < 81*n)
    {m h : ℕ} (hc : (m=1 ∧ h=3 ∧ ¬3 ∣ G) ∨ (m=3 ∧ h=1))
    (hk : K=m*G^2*r) (hw : W=m^2*(G*(2^t)^3)*w) (hr : Odd r) :
    16*m^3*(G*2^t)^3*(r*w)<81*n ∧ 3 ≤ r*w ∧ Odd (r*w) := by
  have hm : 0 < m := by omega
  have hg := x.gpos
  have h8g : 8 ∣ G := by
    have ht3 : 3 ≤ t := by
      by_contra! h
      have hu := Nat.pow_le_pow_right (by decide : 0<2) (show t ≤ 2 by omega)
      omega
    rw [hG]
    exact (pow_dvd_pow 2 ht3).mul_right _
  have hw0 : 0<w := Nat.pos_of_mul_pos_left (show 0 < m^2*(G*(2^t)^3)*w by omega)
  have hB : B < h^2*L := by
    have hle : W ≤ 9*A := by omega
    have hu : W*B < 9*(G*(2^t)^3*L) := by
      rw [← hL]
      linarith only [Nat.mul_le_mul_right B hle]
    have hw' := Nat.mul_le_mul_right B
      (Nat.le_mul_of_pos_right (m^2*(G*(2^t)^3)) hw0)
    rw [← hw] at hw'
    apply Nat.lt_of_mul_lt_mul_left (a:=m^2*(G*(2^t)^3))
    rcases hc with ⟨rfl,rfl,-⟩|⟨rfl,rfl⟩ <;> linarith only [hw',hu]
  have hb := x.small
  have hW' : B^2*W+(A*B+1)*(3*K)=A*K^2+(A*B+1)*(9*B) := by
    rw [hW,add_assoc,← mul_add,Nat.sub_add_cancel (by omega : 3*K ≤ 9*B)]
  have hz : B^3*W+K^2+(G*(2^t)^3*L)*(3*K*B)=(G*(2^t)^3*L)*(K^2+9*B^2) := by
    rw [← hL]
    linear_combination B*hW'
  have heq : w*B^3+v^3*r^2+L*(h*G^2*r*B)=L*((G^2*r)^2+h^2*B^2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m^2*(G*(2^t)^3) by positivity)
    rw [hw,hk,hG] at hz
    rw [hG]
    rcases hc with ⟨rfl,rfl,-⟩|⟨rfl,rfl⟩ <;> linarith only [hz]
  have hwo : Odd w := by
    have h2 : 2 ∣ L := by omega
    have h1 := h2.mul_right (h*G^2*r*B)
    have h2' := h2.mul_right ((G^2*r)^2+h^2*B^2)
    have h3 := Nat.odd_iff.mp ((hv.pow (n:=3)).mul (hr.pow (n:=2)))
    exact Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : w*B^3%2=1)) (dvd_mul_right _ _)
  have ho := hr.mul hwo
  refine ⟨?_,?_,ho⟩
  · rw [hk,hw] at hbound
    linarith only [hbound]
  by_contra! h
  have h1 : r*w=1 := by have := Nat.odd_iff.mp ho; omega
  have hwr : w ≤ 1 := h1 ▸ Nat.le_mul_of_pos_left w (by have := Nat.odd_iff.mp hr; omega : 0 < r)
  have h1w : w=1 := by omega
  subst w
  rw [mul_one] at h1
  subst r
  simp only [mul_one,one_mul,one_pow,← pow_mul] at heq
  exact no_unit_product x.odd hv h8g h8 hl hB hd (by omega) heq

private theorem Data.first_three (x : Data n j G A B K V) (hG : G=2^t*v)
    (hn : 3 ∣ n-1) (he : W+(3*B-K)*V=9*A)
    (hk : K=G^2*r) (hw : W=G*(2^t)^3*w) : r*w≠3 := by
  intro h
  have hrow := x.row
  have hP := x.product
  have hco : ¬3 ∣ A*B := by omega
  have hA : ¬3 ∣ A := fun d => hco (d.mul_right _)
  have hB : ¬3 ∣ B := fun d => hco (d.mul_left _)
  have hg : ¬3 ∣ G := by
    intro hg
    obtain ⟨a,d,_,hh⟩ := x.reduced
    have := (hg.mul_right d).mul_right (2^a)
    omega
  have hT : ¬3 ∣ 2^t := fun d => hg (hG ▸ d.mul_right v)
  have hK : 3 ∣ K := by
    rcases Nat.prime_three.dvd_mul.mp (show 3 ∣ r*w by omega) with hr|hw'
    · rw [hk]; exact hr.mul_left _
    have hW : 3 ∣ W := hw ▸ hw'.mul_left _
    have hx : 3 ∣ (3*B-K)*V := by omega
    rcases Nat.prime_three.dvd_mul.mp hx with h'|h'
    · have := x.small; omega
    have := h'.mul_right (B^2)
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr hA).dvd_of_dvd_mul_left (by omega)
  have hV : 3 ∣ V := by
    have := hK.mul_left A
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hB).pow_right 2).dvd_of_dvd_mul_right (by omega)
  have h9 : 9 ∣ (3*B-K)*V := Nat.mul_dvd_mul (by omega : 3 ∣ 3*B-K) hV
  have hW : 9 ∣ W := by omega
  have hc : Nat.Coprime 9 (G*(2^t)^3) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hg).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hT).pow_right 3)).pow_left 2
  have hw9 := hc.dvd_of_dvd_mul_left (hw ▸ hW)
  have := hw9.mul_left r
  omega

private theorem Data.lost_three (x : Data n j G A B K V) (hj : 3 < j) (hjn : 2*j ≤ n)
    (hn : 3 ∣ n) (hj3 : ¬3 ∣ j) (he : W+(3*B-K)*V=9*A)
    (hk : K=3*G^2*r) (hw : W=9*(G*(2^t)^3)*w) : r*w≠3 := by
  intro h
  have hrow := x.row
  have hco : ¬3 ∣ A*B := by omega
  have hA : ¬3 ∣ A := fun d => hco (d.mul_right _)
  have hB : ¬3 ∣ B := fun d => hco (d.mul_left _)
  rcases Nat.prime_three.dvd_mul.mp (show 3 ∣ r*w by omega) with hr|hw'
  · have hK : 9 ∣ K := by rw [hk,mul_right_comm]; exact (Nat.mul_dvd_mul
      (dvd_refl 3) hr).mul_right _
    have he' := x.unshift hj hjn
    have hd := (hK.mul_left A).mul_left (n-1)
    have h3 : 3 ∣ j*(n-j) := by omega
    rcases Nat.prime_three.dvd_mul.mp h3 with h3|h3 <;> omega
  have h27 : 27 ∣ W := by
    rw [hw,mul_right_comm]
    exact (Nat.mul_dvd_mul (dvd_refl 9) hw').mul_right _
  have h1 : 3 ∣ (j-1)*(n-j-1) := by
    rcases (show 3 ∣ j-1 ∨ 3 ∣ n-j-1 by omega) with hh|hh
    · exact hh.mul_right _
    · exact hh.mul_left _
  have h9 : 9 ∣ (n-1)*(V*B^2) := by rw [← x.shifted]; exact Nat.mul_dvd_mul (dvd_refl 3) h1
  have hv : 9 ∣ V := by
    apply ((Nat.prime_three.coprime_iff_not_dvd.mpr hB).pow_right 2 |>.pow_left 2).dvd_of_dvd_mul_right
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ n-1)).pow_left 2).dvd_of_dvd_mul_left h9
  have hK := (show 3 ∣ K by rw [hk]; exact (dvd_mul_right _ _).mul_right _)
  have hh : 27 ∣ (3*B-K)*V := Nat.mul_dvd_mul (by omega : 3 ∣ 3*B-K) hv
  omega


private theorem Data.large_order (x : Data n j G A B K V)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    {J : ℕ} (hJ : j=G*J) (ho : Odd J)
    (hG : G=2^t*v) (ht : 16 ≤ 2^t) (hv : Odd v) :
    80*(G*2^t)^3 < 81*n ∧ (¬3 ∣ n-1 → 16*(G*2^t)^3 < n) ∧
      (3 ∣ n → ¬3 ∣ j → 80*(G*2^t)^3 < 3*n) := by
  obtain ⟨L,hL,h8,hl,hd⟩ := x.half_power hG ht
  obtain ⟨W,hp,he,hW,hb⟩ := x.auxiliary
  obtain ⟨hdiv,h9⟩ := x.scale_dvd hG hL he hW
  by_cases h3 : 3 ∣ n-1
  · obtain ⟨r,hr⟩ := x.lower
    obtain ⟨w,hw⟩ := hdiv
    have hng : ¬3 ∣ G := by
      intro h
      have := (h.mul_right ((2^t)^3)).mul_right L
      have := x.row
      omega
    have hro := x.oddR hj hjn hJ ho hr
    obtain ⟨hx,hmin,hodd⟩ := x.scaled hG ht hv hL h8 hl hd hp he hW hb
      (Or.inl ⟨rfl,rfl,hng⟩ : (1=1 ∧ 3=3 ∧ ¬3 ∣ G) ∨ ((1:ℕ)=3 ∧ (3:ℕ)=1))
      (by simpa using hr : K=1*G^2*r) (by simpa using hw : W=1^2*(G*(2^t)^3)*w) hro
    have hne := x.first_three hG h3 he hr hw
    have hm : 5 ≤ r*w := by have := Nat.odd_iff.mp hodd; omega
    refine ⟨?_,by omega,by omega⟩
    linarith only [hx,Nat.mul_le_mul_left ((G*2^t)^3) hm]
  obtain ⟨r,hr⟩ := (x.three h3).1
  obtain ⟨w,hw⟩ := h9 h3
  have hr' : K=G^2*(3*r) := by rw [hr]; ring
  have hro := (Nat.odd_mul.mp (x.oddR hj hjn hJ ho hr')).2
  obtain ⟨hx,hmin,hodd⟩ := x.scaled hG ht hv hL h8 hl hd hp he hW hb
    (m:=3) (h:=1) (.inr ⟨rfl,rfl⟩) hr hw hro
  have hbase : 16*(G*2^t)^3 < n := by
    linarith only [hx,Nat.mul_le_mul_left ((G*2^t)^3) hmin]
  refine ⟨by omega,fun _ => hbase,?_⟩
  intro hn hj3
  have hne := x.lost_three hj hjn hn hj3 he hr hw
  have hm : 5 ≤ r*w := by have := Nat.odd_iff.mp hodd; omega
  linarith only [hx,Nat.mul_le_mul_left ((G*2^t)^3) hm]

private theorem small_order {T : ℕ} (ht : T < 16) (hn : 10^20 < n)
    (hg : 1232*G^4 < 27*n) : 80*(G*T)^3 < 3*n := by
  by_cases h : 4096 ≤ G
  · have hl : T^3 ≤ G := (Nat.pow_le_pow_left ht.le 3).trans h
    linarith only [hg,Nat.mul_le_mul_left (G^3) hl,Nat.zero_le (G^4)]
  have hu := Nat.pow_le_pow_left (Nat.mul_le_mul (by omega : G ≤ 4096) ht.le) 3
  omega

end Order

/-- The first potential odd product is impossible in every case. Where
a factor of three is lost, the next odd product is impossible as well. -/
theorem i3_column_boundary {n j t : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (ht : 2^t ∣ j) :
    let G := n.gcd j
    80*(G*2^t)^3 < 81*n ∧ (¬3 ∣ n-1 → 16*(G*2^t)^3 < n) ∧
      (3 ∣ n → ¬3 ∣ j → 80*(G*2^t)^3 < 3*n) ∧
      ∀ u : ℕ, u ∣ n → Odd u → 80*(2^t)^6*u^3 < 81*n ∧
        (¬3 ∣ n-1 → (¬3 ∣ n ∨ 3 ∣ j) → 16*(2^t)^6*u^3 < n) := by
  obtain ⟨A,K,V,x⟩ := Order.of_bad hj hjn hg
  obtain ⟨m⟩ := Form.exists_model hj hjn hg
  let G := n.gcd j
  have hJ : j=G*m.J := m.col.trans (by rw [m.gcd])
  have hT : 2^t ∣ G := ((Nat.coprime_two_left.mpr m.odd).pow_left t).dvd_of_dvd_mul_right
    (hJ ▸ ht)
  obtain ⟨s,v,hv,hG⟩ := Nat.exists_eq_two_pow_mul_odd x.gpos.ne'
  have hts : 2^t ≤ 2^s := Nat.le_of_dvd (by positivity)
    (((Nat.coprime_two_left.mpr hv).pow_left t).dvd_of_dvd_mul_right (hG ▸ hT))
  have hbase : 80*(G*2^s)^3 < 81*n ∧ (¬3 ∣ n-1 → 16*(G*2^s)^3 < n) ∧
      (3 ∣ n → ¬3 ∣ j → 80*(G*2^s)^3 < 3*n) := by
    by_cases hs : 16 ≤ 2^s
    · exact x.large_order hj hjn hJ m.odd hG hs hv
    have := Order.small_order (lt_of_not_ge hs) (i3_frontier hj hjn hg).2
      (i3_twist_bounds hj hjn hg).1
    unfold G
    omega
  have ht' := Nat.pow_le_pow_left (Nat.mul_le_mul_left G hts) 3
  have hb : 80*(G*2^t)^3 < 81*n := by omega
  have hb3 : ¬3 ∣ n-1 → 16*(G*2^t)^3 < n := by omega
  have he : 3 ∣ n → ¬3 ∣ j → 80*(G*2^t)^3 < 3*n := by omega
  refine ⟨hb,hb3,he,?_⟩
  intro u hu ho
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have hco := (Nat.coprime_two_left.mpr ho).pow_left t
  rcases Cover.odd_divisor_split (by omega) hu ho h0 with hd|⟨hd,hn3,hj3⟩
  · have hl : 2^t*u ≤ G := Nat.le_of_dvd x.gpos (hco.mul_dvd_of_dvd_of_dvd hT hd)
    have hn := Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^t) hl) 3
    exact ⟨by linarith only [hb,hn],fun h _ => by linarith only [hb3 h,hn]⟩
  have hl : 2^t*u ≤ 3*G := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 3) x.gpos)
    (hco.mul_dvd_of_dvd_of_dvd (hT.mul_left 3) hd)
  have hn := Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^t) hl) 3
  exact ⟨by linarith only [he hn3 hj3,hn],fun _ h => by omega⟩

end Erdos699I3
