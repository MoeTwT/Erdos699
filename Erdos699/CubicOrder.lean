module

public import Erdos699.CubicLabelLarge

/-!
# Bounds for both dyadic orders on a cubic row

The starting point is the positive polynomial in T-Julsgaard/Erdos699,
research/cubic-quotients.md, (19)–(22). We work directly with the middle
group. Writing K=G²r, A B+1=n/2 and A K=3+V B², the auxiliary integer W
satisfies W+(3B-K)V=9A and B²W=A K²+(n/2)(9B-3K). Retaining the negative
term improves the unshifted constant. All bounds are uniform in the row.
-/

@[expose] public section
namespace Erdos699I3
namespace Order

/-- Data from the three residue groups, including the shifted quotient. -/
structure Data (n j G A B K V : ℕ) : Prop where
  gpos : 0 < G
  apos : 0 < A
  bmin : 41 ≤ B
  kpos : 0 < K
  vpos : 0 < V
  odd : Odd B
  even : 4 ∣ n
  row : n = 2*(A*B+1)
  reduced : ∃ a d : ℕ, (d = 1 ∨ d = 3) ∧ A*B+1 = G*d*2^a
  lower : G^2 ∣ K
  small : 2*K < 3*B
  product : V*B^2+3 = A*K
  shifted : 3*((j-1)*(n-j-1))=(n-1)*(V*B^2)
  three : ¬3 ∣ n-1 → 3*G^2 ∣ K ∧ 3 ∣ V

private theorem quotients {n j G A B K : ℕ}
    (hj : 3 < j) (hjn : 2*j ≤ n) (hn : n = 2*(A*B+1))
    (hb : B ∣ j-1) (hg : G = n.gcd j)
    (hk : G^2 ∣ K) (h3 : 3 ∣ (n-1)*K)
    (he : 3*(j*(n-j))=(n-1)*K*A) :
    ∃ V : ℕ, 0 < V ∧ V*B^2+3 = A*K ∧
      3*((j-1)*(n-j-1))=(n-1)*(V*B^2) ∧
      (¬3 ∣ n-1 → 3*G^2 ∣ K ∧ 3 ∣ V) := by
  have hb2 : B ∣ n-2 := by
    refine ⟨2*A,?_⟩
    rw [hn,show 2*(A*B+1)=2*A*B+2 by ring,Nat.add_sub_cancel]
    ring
  have hbc : B ∣ n-j-1 := by
    rw [show n-j-1=n-2-(j-1) by omega]
    exact Nat.dvd_sub hb2 hb
  obtain ⟨w,hw⟩ := (show B^2 ∣ (j-1)*(n-j-1) by rw [sq]; exact Nat.mul_dvd_mul hb hbc)
  have hid : 3*((j-1)*(n-j-1))+(n-1)*3=(n-1)*(A*K) := by
    zify [show 1 ≤ j by omega,show j ≤ n by omega,show 1 ≤ n-j by omega,
      show 1 ≤ n by omega] at he ⊢
    linarith only [he]
  have hco : B.Coprime (n-1) := by
    apply Nat.Coprime.of_dvd_left hb2
    rw [show n-1=n-2+1 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hd : n-1 ∣ 3*w := by
    apply (hco.symm.pow_right 2).dvd_of_dvd_mul_left
    rw [mul_left_comm,← hw]
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp (hid ▸ dvd_mul_right _ _)
  obtain ⟨V,hV⟩ := hd
  have hs : 3*((j-1)*(n-j-1))=(n-1)*(V*B^2) := by
    rw [hw, mul_left_comm, hV]; ring
  have hp : 0 < V := by
    have hu := Nat.mul_pos (by omega : 0 < j-1) (by omega : 0 < n-j-1)
    by_contra! hh
    rw [show V=0 by omega] at hs
    simp at hs
    omega
  refine ⟨V,hp,?_,hs,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < n-1 by omega)
    rw [mul_add,← hs,hid]
  intro h
  refine ⟨?_,(Nat.prime_three.coprime_iff_not_dvd.mpr h).dvd_of_dvd_mul_left
    (show 3 ∣ (n-1)*V by rw [← hV]; exact dvd_mul_right _ _)⟩
  by_cases hG : 3 ∣ G
  · have hgn : G ∣ n := hg ▸ Nat.gcd_dvd_left n j
    have hn3 := hG.trans hgn
    have ha : ¬ 3 ∣ A := by
      intro hh
      have := hh.mul_right B
      omega
    have hgj : G ∣ j := hg ▸ Nat.gcd_dvd_right n j
    have hgc : G ∣ n-j := Nat.dvd_sub hgn hgj
    have hd' : 3*G^2 ∣ 3*(j*(n-j)) := by
      rw [sq]
      exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul hgj hgc)
    obtain ⟨r,hr⟩ := hk
    have hd'' : 3 ∣ (n-1)*A*r := by
      have hp : 0 < G := hg ▸ Nat.gcd_pos_of_pos_left _ (by omega)
      apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hp 2)
      rw [show G^2*((n-1)*A*r)=3*(j*(n-j)) by rw [he,hr]; ring,mul_comm (G^2) 3]
      exact hd'
    have hr3 := ((Nat.prime_three.coprime_iff_not_dvd.mpr h).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr ha)).dvd_of_dvd_mul_left hd''
    rw [hr,mul_comm 3]
    exact Nat.mul_dvd_mul_left _ hr3
  exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hG).pow_right 2).mul_dvd_of_dvd_of_dvd
    ((Nat.prime_three.coprime_iff_not_dvd.mpr h).dvd_of_dvd_mul_left h3) hk

theorem of_bad {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ A K V : ℕ, Data n j (n.gcd j) A (((n-2)/2).gcd (j-1)) K V := by
  let B := ((n-2)/2).gcd (j-1)
  let G := n.gcd j
  obtain ⟨-,A,r,ha,hr,hA,-,he,hb,-,h3,-⟩ := i3_middle_group hj hjn hg
  obtain ⟨a,d,_,_,hd,hn,hl,-⟩ := i3_hessian_profile hj hjn hg
  have h4 := (i3_constraints hj hjn hg).1
  have ho : Odd B := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (n-2)/2%2=1))
    (Nat.gcd_dvd_left _ _)
  have hlow : 41 ≤ B := i3_middle_forty_one hj hjn hg
  have hrow : n = 2*(A*B+1) := by change (n-2)/2=A*B at hA; omega
  have hp : 0 < G := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨V,hpV,hv,hs,ht⟩ := quotients hj hjn hrow (Nat.gcd_dvd_right _ _)
    (show G=n.gcd j from rfl) (dvd_mul_right (G^2) r) h3 he
  refine ⟨A,G^2*r,V,hp,ha,hlow,by positivity,hpV,ho,h4,hrow,
    ⟨a-1,d,hd,?_⟩,dvd_mul_right _ _,hb,hv,hs,ht⟩
  rw [show a=a-1+1 by omega,pow_succ,← mul_assoc] at hn
  unfold G at *
  omega

variable {n j G A B K V : ℕ}

theorem Data.auxiliary (x : Data n j G A B K V) :
    ∃ W : ℕ, 0<W ∧ W+(3*B-K)*V=9*A ∧
      B^2*W=A*K^2+(A*B+1)*(9*B-3*K) ∧ 16*K*W < 81*n := by
  have hb := x.small
  have hp := x.bmin
  have h := x.product
  have he : B^2*(9*A) = B^2*((3*B-K)*V) + (A*K^2+(A*B+1)*(9*B-3*K)) := by
    zify [show K ≤ 3*B by omega,show 3*K ≤ 9*B by omega] at h ⊢
    linear_combination (K-3*(B:ℤ))*h
  have hpos := Nat.mul_pos x.apos (pow_pos x.kpos 2)
  have hw : (3*B-K)*V < 9*A := Nat.lt_of_mul_lt_mul_left (a := B^2) (by omega)
  let W := 9*A - (3*B-K)*V
  have hw' : W+(3*B-K)*V=9*A := Nat.sub_add_cancel hw.le
  have hW : B^2*W=A*K^2+(A*B+1)*(9*B-3*K) := by
    rw [← hw',mul_add] at he
    omega
  refine ⟨W,by unfold W; omega,hw',hW,?_⟩
  rw [x.row]
  apply Nat.lt_of_mul_lt_mul_left (a := B^3)
  zify [show 3*K ≤ 9*B by omega] at hb hW ⊢
  have hq : 0 < 4*(K:ℤ)^2-6*B*K+27*(B:ℤ)^2 := by
    nlinarith only [sq_nonneg (4*(K:ℤ)-3*B),show 0 < (B:ℤ)^2 by positivity]
  have hd := mul_pos (sub_pos.mpr hb) hq
  have hd' := mul_pos (show 0 < (A:ℤ)*B+1 by positivity) hd
  nlinarith only [hd',congrArg (fun t : ℤ => 16*B*K*t) hW,
    show (0:ℤ) ≤ (K:ℤ)^3 by positivity]

theorem Data.coprime (x : Data n j G A B K V) : G.Coprime B := by
  obtain ⟨a,d,-,he⟩ := x.reduced
  have hd : G ∣ A*B+1 := by rw [he]; exact (dvd_mul_right _ _).mul_right _
  apply Nat.Coprime.of_dvd_left hd
  exact Nat.Coprime.of_dvd_right (dvd_mul_left B A) (Nat.coprime_self_add_left.mpr
    (Nat.coprime_one_left _))

private theorem Data.control (x : Data n j G A B K V) :
    4*V*B^2 < 3*n ∧ 18*G < 4*B^2 := by
  have hk := x.small
  have hp := x.bmin
  have hg := x.gpos
  have hl := Nat.le_of_dvd x.kpos x.lower
  constructor
  · rw [x.row]
    linarith only [x.product,Nat.mul_lt_mul_of_pos_left hk x.apos]
  · nlinarith only [hk,hl,hp,hg,Nat.mul_le_mul_left B hp]

private theorem aux_dvd {G K A B W a d t : ℕ} (hK : G^2 ∣ K)
    (hc : G.Coprime B) (hT : 2^t ∣ G)
    (hh : A*B+1 = G*d*2^a)
    (hW : B^2*W=A*K^2+(A*B+1)*(9*B-3*K))
    (h : t*3 ≤ a) :
    G*(2^t)^3 ∣ W ∧ (3*G^2 ∣ K → 3 ∣ B ∨ 9*(G*(2^t)^3) ∣ W) := by
  have hfour : G*(2^t)^3 ∣ (G^2)^2 := by
    rw [show (G^2)^2=G*G^3 by ring]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hT 3)
  have hhalf : G*(2^t)^3 ∣ A*B+1 := by
    rw [hh,← pow_mul,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ h) _)
  have hco := (hc.mul_left ((hc.of_dvd_left hT).pow_left 3)).pow_right 2
  constructor
  · apply hco.dvd_of_dvd_mul_left
    rw [hW]
    exact dvd_add ((hfour.trans (pow_dvd_pow_of_dvd hK 2)).mul_left _) (hhalf.mul_right _)
  intro h3
  by_cases hB : 3 ∣ B
  · exact .inl hB
  right
  have h9 : Nat.Coprime 9 (B^2) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hB).pow_left 2).pow_right 2
  apply (h9.mul_left hco).dvd_of_dvd_mul_left
  rw [hW]
  apply dvd_add
  · have hs := pow_dvd_pow_of_dvd h3 2
    rw [mul_pow] at hs
    exact ((Nat.mul_dvd_mul_left (3^2) hfour).trans hs).mul_left _
  have hh3 := (dvd_mul_right 3 (G^2)).trans h3
  rw [mul_comm 9]
  exact Nat.mul_dvd_mul hhalf (by omega : 9 ∣ 9*B-3*K)

/-- The unshifted order, retaining the complete gcd and the middle group. -/
theorem Data.column (x : Data n j G A B K V) {t : ℕ} (hT : 2^t ∣ G) :
    2*G*(2^t)^3*B < 9*n ∧ 16*(G*2^t)^3 < 81*n ∧
    (¬3 ∣ n-1 → 2*G*(2^t)^3*B < n ∧ 16*(G*2^t)^3 < 3*n) := by
  obtain ⟨W,hw,he,hW,hbound⟩ := x.auxiliary
  obtain ⟨a,d,hd,hhalf⟩ := x.reduced
  have hc := x.coprime
  have hpos := x.gpos
  have hmin := x.bmin
  have hT' : G*(2^t)^3 ∣ (G^2)^2 := by
    rw [show (G^2)^2=G*G^3 by ring]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hT 3)
  have ha : t*3 ≤ a := by
    by_contra! h
    have hd1 : G*2^a ∣ A*B+1 := by
      rw [hhalf,mul_right_comm]
      exact dvd_mul_right _ _
    have hd2 : G*2^a ∣ K^2 := by
      apply Dvd.dvd.trans _ (hT'.trans (pow_dvd_pow_of_dvd x.lower 2))
      rw [← pow_mul]
      exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ h.le)
    have hco : (G*2^a).Coprime (B^2) := by
      have hco' := (hc.mul_left ((hc.of_dvd_left hT).pow_left 3)).pow_right 2
      rw [← pow_mul] at hco'
      exact Nat.Coprime.of_dvd_left (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ h.le)) hco'
    have hh : G*2^a ∣ W := by
      apply hco.dvd_of_dvd_mul_left
      rw [hW]
      exact dvd_add (hd2.mul_left _) (hd1.mul_right _)
    have hle := Nat.le_of_dvd hw hh
    have hl := Nat.mul_le_mul_left A hmin
    rcases hd with rfl|rfl <;> linarith only [show W ≤ 9*A by omega,hle,hl,hhalf,x.apos]
  obtain ⟨hdiv,hdiv3⟩ := aux_dvd x.lower hc hT hhalf hW ha
  have hl := Nat.le_of_dvd hw hdiv
  have hn : 2*W*B < 9*n := by
    rw [x.row]
    linarith only [Nat.mul_le_mul_right B (show W ≤ 9*A by omega)]
  refine ⟨by linarith only [hn,Nat.mul_le_mul_right B hl],?_,?_⟩
  · linarith only [hbound,Nat.mul_le_mul (Nat.le_of_dvd x.kpos x.lower) hl]
  intro h3
  obtain ⟨hk3,hv3⟩ := x.three h3
  have hstrong : 9*(G*(2^t)^3) ∣ W := by
    rcases hdiv3 hk3 with h|h
    · have hu : 9 ∣ W := by
        have hk := (dvd_mul_right 3 _).trans hk3
        have hu : 9 ∣ (3*B-K)*V :=
          Nat.mul_dvd_mul (by omega : 3 ∣ 3*B-K) hv3
        omega
      have hcop : Nat.Coprime 9 (G*(2^t)^3) :=
        ((hc.mul_left ((hc.of_dvd_left hT).pow_left 3)).symm.of_dvd_left h).pow_left 2
      exact hcop.mul_dvd_of_dvd_of_dvd hu hdiv
    exact h
  have hu := Nat.le_of_dvd hw hstrong
  constructor
  · linarith only [hn,Nat.mul_le_mul_right B hu]
  · linarith only [hbound,Nat.mul_le_mul (Nat.le_of_dvd x.kpos hk3) hu]

/-- The shifted order, measured on (j−1)(n−j−1), including both columns. -/
theorem Data.shift (x : Data n j G A B K V) {s : ℕ}
    (hS : 2^s ∣ (j-1)*(n-j-1)) :
    2^s ∣ K+3*B ∧ 2*2^s < 9*B ∧ 16*(2^s)^3 < 243*n ∧
    (¬3 ∣ n-1 → 2*2^s < 3*B ∧ 16*(2^s)^3 < 9*n) := by
  have h4 := x.even
  have hodd : Odd (n-1) := Nat.odd_iff.mpr (by have := x.row; omega)
  have hd : 2^s ∣ V := by
    apply ((Nat.coprime_two_left.mpr x.odd).pow_right 2 |>.pow_left s).dvd_of_dvd_mul_right
    apply ((Nat.coprime_two_left.mpr hodd).pow_left s).dvd_of_dvd_mul_left
    rw [← x.shifted]
    exact hS.mul_left _
  obtain ⟨a,d,hda,he⟩ := x.reduced
  obtain ⟨hv,hg⟩ := x.control
  have hh : V < 2^a := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*B^2)
    rw [x.row,he] at hv
    have hl := Nat.mul_lt_mul_of_pos_right hg (by positivity : 0 < 2^a)
    rcases hda with rfl|rfl <;> linarith only [hv,hl,show 0 ≤ G*2^a by omega]
  have hsa : s ≤ a := le_of_not_gt fun h =>
    (lt_of_le_of_lt (Nat.le_of_dvd x.vpos hd) hh).not_ge (Nat.pow_le_pow_right (by decide) h.le)
  have hhalf : 2^s ∣ A*B+1 := by
    rw [he]
    exact (Nat.pow_dvd_pow _ hsa).mul_left _
  have hk : 2^s ∣ K+3*B := by
    apply (Nat.dvd_add_left (hd.mul_right (B^3))).mp
    rw [show K+3*B+V*B^3=(A*B+1)*K by linear_combination B*x.product]
    exact hhalf.mul_right _
  have hsmall := x.small
  have hp : 0 < K+3*B := by have := x.kpos; omega
  have hlt : 2*2^s < 9*B := by have := Nat.le_of_dvd hp hk; omega
  have hle := Nat.le_of_dvd x.vpos hd
  have hpow := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  refine ⟨hk,hlt,?_,?_⟩
  · linarith only [hv,Nat.mul_le_mul hle hpow.le]
  intro h3
  obtain ⟨hk3,hv3⟩ := x.three h3
  have hK := (dvd_mul_right 3 _).trans hk3
  have hco : Nat.Coprime 3 (2^s) := (show Nat.Coprime 3 2 by decide).pow_right _
  have hle' := Nat.le_of_dvd hp (hco.mul_dvd_of_dvd_of_dvd (by omega) hk)
  have hle'' := Nat.le_of_dvd x.vpos (hco.mul_dvd_of_dvd_of_dvd hv3 hd)
  have hlt' : 2*2^s < 3*B := by omega
  refine ⟨hlt',?_⟩
  have hpow' := Nat.pow_lt_pow_left hlt' (by decide : 2 ≠ 0)
  linarith only [hv,Nat.mul_le_mul hle'' hpow'.le]

end Order

/-- Every power of two in the column obeys a sixth-power bound. The odd
factor u can be any odd divisor of n, including its complete odd part. -/
theorem i3_column_order {n j t : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (ht : 2^t ∣ j) :
    let G := n.gcd j
    let B := ((n-2)/2).gcd (j-1)
    2*G*(2^t)^3*B < 9*n ∧ 16*(G*2^t)^3 < 81*n ∧
      (¬3 ∣ n-1 → 2*G*(2^t)^3*B < n ∧ 16*(G*2^t)^3 < 3*n) ∧
      ∀ u : ℕ, u ∣ n → Odd u → 16*(2^t)^6*u^3 < 81*n ∧
        (¬3 ∣ n-1 → (¬3 ∣ n ∨ 3 ∣ j) → 16*(2^t)^6*u^3 < 3*n) := by
  obtain ⟨A,K,V,x⟩ := Order.of_bad hj hjn hg
  obtain ⟨m⟩ := Form.exists_model hj hjn hg
  have hT : 2^t ∣ n.gcd j := by
    rw [← m.gcd]
    apply ((Nat.coprime_two_left.mpr m.odd).pow_left t).dvd_of_dvd_mul_right
    rwa [← m.col]
  obtain ⟨hb,hc,h3⟩ := x.column hT
  refine ⟨hb,hc,h3,?_⟩
  intro u hu ho
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have hco := (Nat.coprime_two_left.mpr ho).pow_left t
  rcases Cover.odd_divisor_split (by omega) hu ho h0 with hd|⟨hd,hn3,hj3⟩
  · have hl := Nat.le_of_dvd x.gpos (hco.mul_dvd_of_dvd_of_dvd hT hd)
    have hn := Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^t) hl) 3
    exact ⟨by linarith only [hc,hn],fun h _ => by linarith only [(h3 h).2,hn]⟩
  have hl := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 3) x.gpos)
    (hco.mul_dvd_of_dvd_of_dvd (hT.mul_left 3) hd)
  have hn := Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^t) hl) 3
  have hs := (h3 (by omega)).2
  exact ⟨by linarith only [hs,hn],fun _ h => by omega⟩

/-- Dyadic order of the shifted product, with the complete middle group. -/
theorem i3_shift_order {n j s : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hs : 2^s ∣ (j-1)*(n-j-1)) :
    let B := ((n-2)/2).gcd (j-1)
    2*2^s < 9*B ∧ 16*(2^s)^3 < 243*n ∧
      (¬3 ∣ n-1 → 2*2^s < 3*B ∧ 16*(2^s)^3 < 9*n) := by
  obtain ⟨A,K,V,x⟩ := Order.of_bad hj hjn hg
  exact (x.shift hs).2

end Erdos699I3
