module

public import Erdos699.CubicOddSharp
public import Erdos699.CubicThreeQ

/-!
# An integral Weierstrass model attached to a cubic counterexample

This file constructs a curve and bounds the invariants in the kernel.
The conductor argument and the Cremona data check are external to Lean.
-/

@[expose] public section
namespace Erdos699I3
namespace CubicEC

private theorem solve {m x : ℤ} (h : IsCoprime x m) (y : ℤ) :
    ∃ s : ℤ, m ∣ s*x-y := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨a*y,-b*y,by linear_combination y * he⟩

private theorem lift {m x y s : ℤ} (h : IsCoprime x m) (hd : m ∣ x^3-y^2)
    (hs : m ∣ s*x-y) : m ∣ s^2-x ∧ m ∣ s^3-3*x*s+2*y := by
  have ha : m ∣ s^2-x := by
    apply (h.symm.pow_right (n := 2)).dvd_of_dvd_mul_left
    rw [show x^2*(s^2-x) = (s*x-y)*(s*x+y) - (x^3-y^2) by ring]
    exact dvd_sub (hs.mul_right _) hd
  exact ⟨ha, by
    rw [show s^3-3*x*s+2*y = s*(s^2-x)-2*(s*x-y) by ring]
    exact dvd_sub (ha.mul_left _) (hs.mul_left _)⟩

private theorem congruences {x y : ℤ} (ho : Odd x) (hd : 1728 ∣ x^3-y^2)
    (h3 : 3 ∣ x → 27 ∣ y) :
    ∃ s : ℤ, 48 ∣ s^2-x ∧ 1728 ∣ s^3-3*x*s+2*y := by
  have hc2 : IsCoprime x (2 : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact Nat.coprime_two_right.mpr ho.natAbs
  have hc : IsCoprime x (64 : ℤ) := hc2.pow_right (n := 6)
  by_cases hx : (3 : ℤ) ∣ x
  · have hc' : IsCoprime (27*x) (64 : ℤ) :=
      (show IsCoprime (27 : ℤ) 64 from ⟨19,-8,by decide⟩).mul_left hc
    obtain ⟨s,hs⟩ := solve hc' y
    obtain ⟨ha,hb⟩ := lift (s := 27*s) hc (dvd_trans (by decide : (64 : ℤ) ∣ 1728) hd)
      (by convert hs using 2; ring)
    have hq := h3 hx
    refine ⟨27*s, ?_, ?_⟩
    · rw [show (27*s)^2 = 729*s^2 by ring] at ha ⊢
      omega
    · rw [show (27*s)^3 = 19683*s^3 by ring,show 3*x*(27*s) = 81*(x*s) by ring] at hb ⊢
      omega
  have hc3 : IsCoprime x (3 : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Nat.coprime_comm]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => hx (Int.natAbs_dvd_natAbs.mp h))
  have h : IsCoprime x (1728 : ℤ) := hc.mul_right (hc3.pow_right (n := 3))
  obtain ⟨s,hs⟩ := solve h y
  obtain ⟨ha,hb⟩ := lift h hd hs
  exact ⟨s, dvd_trans (by decide : (48 : ℤ) ∣ 1728) ha,hb⟩

private theorem modelAux {x y s : ℤ}
    (h1 : 4 ∣ s-1) (h2 : 48 ∣ s^2-x) (h3 : 1728 ∣ s^3-3*x*s+2*y) :
    ∃ E : WeierstrassCurve ℤ, E.c₄ = x ∧ E.c₆ = -y := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  obtain ⟨c,hc⟩ := h3
  have hs : (1 : ℤ)^2 + 4*a = s := by omega
  refine ⟨⟨1,a,0,b,c⟩,?_,?_⟩
  · simp only [WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄,hs]
    linarith only [hb]
  · simp only [WeierstrassCurve.c₆,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,hs]
    linarith only [hc,congrArg (fun t => s*t) hb]

/-- A pair of integral invariants, up to sign on the second coordinate.
No minimal model or local reduction theorem is used. -/
theorem model {x y : ℤ} (ho : Odd x) (hd : 1728 ∣ x^3-y^2)
    (h3 : 3 ∣ x → 27 ∣ y) :
    ∃ E : WeierstrassCurve ℤ, E.c₄ = x ∧ E.c₆^2 = y^2 := by
  obtain ⟨s,ha,hb⟩ := congruences ho hd h3
  have hs : ¬2 ∣ s := by
    intro h
    have h2 : (2 : ℤ) ∣ s^2 := dvd_pow h (by decide)
    have := Int.odd_iff.mp ho
    omega
  rcases (show (4 : ℤ) ∣ s-1 ∨ (4 : ℤ) ∣ -s-1 by omega) with h|h
  · obtain ⟨E,he,hf⟩ := modelAux h ha hb
    exact ⟨E,he,by rw [hf,neg_sq]⟩
  · have h2 : (48 : ℤ) ∣ (-s)^2-x := by rwa [neg_sq]
    have h3' : (1728 : ℤ) ∣ (-s)^3-3*x*(-s)+2*(-y) := by
      rw [show (-s)^3-3*x*(-s)+2*(-y) = -(s^3-3*x*s+2*y) by ring]
      exact dvd_neg.mpr hb
    obtain ⟨E,he,hf⟩ := modelAux h h2 h3'
    exact ⟨E,he,by rw [hf,neg_neg]⟩

variable {n j G N J K X C q : ℕ}

private theorem large {n G N X C q : ℕ} (d : Cover.Data G N X C q)
    (hn : n = G*N) (hl : 10^15 < n) : 3*2^35 < N ∧ 2^22 < X := by
  have hp := d.cpos
  have hN : 3*2^35 < N := by
    have hg : G^3 < 4*N := (Nat.le_mul_of_pos_left _ hp).trans_lt d.size
    have hh : n^3 < 4*N^4 := by
      rw [hn,mul_pow]
      nlinarith only [Nat.mul_lt_mul_of_pos_right hg (pow_pos d.npos 3)]
    by_contra! h
    have := Nat.pow_le_pow_left h 4
    have := Nat.pow_le_pow_left hl.le 3
    omega
  refine ⟨hN,?_⟩
  by_contra! h
  have := Nat.pow_le_pow_left h 3
  have := Nat.pow_le_pow_left hN.le 2
  have := Nat.le_mul_of_pos_left (N^2) hp
  have := d.eqn
  omega

private theorem unit_col {n j G N : ℕ} (hn : n = G*N) (hg : G = n.gcd j)
    (hpos : 0 < n) (h0 : cpart n ∣ j) (h3 : 3 ∣ N) : ¬3 ∣ j := by
  have hp : 0 < G := Nat.pos_of_mul_pos_right (hn ▸ hpos)
  obtain ⟨b,u,ho,hu⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have huv : 3*u ∣ n := by
    rw [hn,hu,mul_comm 3,mul_comm (2^b)]
    exact Nat.mul_dvd_mul (dvd_mul_right _ _) h3
  have hodd : Odd (3*u) := (by decide : Odd (3:ℕ)).mul ho
  rcases Cover.odd_divisor_split hpos huv hodd h0 with h|⟨_,_,h⟩
  · rw [← hg,hu,mul_comm 3,mul_comm (2^b)] at h
    have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hp)
    have h3' := Nat.dvd_of_mul_dvd_mul_left hu0 h
    exact False.elim ((by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow h3'))
  exact h

structure Profile (n G a H e x y : ℕ) : Prop where
  row : n = H * 2^a
  first : G ∣ H
  last : H ∣ 3*G
  power : 36 ≤ a
  pos : 0 < e
  size : 16*e*H^4 < 27*n
  evenFactor : Odd H → 8 ∣ e
  odd : Odd x
  three : 3 ∣ x → 27 ∣ y
  nonzero : 0 < y
  close : 2^19*y^2 < x^3
  eqn : 4*x^3 = 27*e*(2^a)^2 + 4*y^2

private theorem normalize (d : Cover.Data G N X C q) (hn : n = G*N)
    (hg : G = n.gcd j) (hj : j = G*J) (hN : N = J+K)
    (hs : N ∣ 3*2^n.factorization 2) (he : 2 ∣ N) (ho : Odd X)
    (hX : 3*(J*K) = (n-1)*X) (hu : G^2*X < n)
    (hsz : 16*C*G^4 < 27*n) (hl : 10^15 < n) (h0 : cpart n ∣ j) (hq : 3 ∣ q) :
    ∃ a H e x y : ℕ, Profile n G a H e x y := by
  obtain ⟨hNbig,hXbig⟩ := large d hn hl
  have hp := d.gpos
  have hsmall : X < N := by
    apply Nat.lt_of_mul_lt_mul_left (a := G)
    have h1 : G ≤ G^2 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 2)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right X h1) (hu.trans_eq hn)
  have heq := d.eqn
  have hq2 : 2 ∣ q := by
    have hh : 2 ∣ C*N^2 := (dvd_pow he (by decide : 2 ≠ 0)).mul_left _
    exact Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ q^2 by omega)
  obtain ⟨t,ht⟩ : 6 ∣ q := by omega
  have htp : 0 < t := by have := d.qpos; omega
  have hnear : 2^19*27*t^2 < X^3 := by
    have ht' : 2*t < X := by have := d.error; have := Nat.le_mul_of_pos_right q hp; omega
    have h1 := Nat.pow_le_pow_left ht'.le 2
    have h2 := Nat.mul_lt_mul_of_pos_right hXbig (pow_pos d.xpos 2)
    nlinarith only [h1,h2,Nat.zero_le (t^2)]
  have h8 : Odd G → 8 ∣ C := by
    intro hG
    have hmod := d.mod_eight (Cover.eight hs (by omega)) ho
    have hsq := Cover.odd_square hG
    omega
  by_cases h3 : 3 ∣ N
  · have h3' : 3 ∣ n := hn ▸ h3.mul_left _
    have hj3 := unit_col hn hg (by omega) h0 h3
    obtain ⟨⟨e,hce⟩,⟨x,hx⟩,-,-⟩ := d.large_factor hs (by omega) ho hsmall
      hn hj hN hX h3' hj3
    obtain ⟨T,hT⟩ := h3
    have hTd : T ∣ 2^n.factorization 2 := Nat.dvd_of_mul_dvd_mul_left
      (by decide : 0 < 3) (hT ▸ hs)
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hTd
    rw [ha] at hT
    have hxp : ¬3 ∣ x := by
      have hleft : J*K = (n-1)*x := by rw [hx] at hX; nlinarith only [hX]
      have huj : ¬3 ∣ J := fun h => hj3 (hj ▸ h.mul_left _)
      intro hx3
      have hJK : 3 ∣ J*K := by rw [hleft]; exact hx3.mul_left _
      have hk := (Nat.prime_three.dvd_mul.mp hJK).resolve_left huj
      omega
    refine ⟨a,3*G,e,x,t,?_,dvd_mul_left _ _,dvd_refl _,?_,?_,?_,?_,?_,?_,htp,?_,?_⟩
    · rw [hn,hT]; ring
    · apply Nat.succ_le_of_lt
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    · have := d.cpos; omega
    · rw [hce] at hsz
      nlinarith only [hsz]
    · intro h
      have hG := Nat.odd_iff.mpr (show G%2=1 by have := Nat.odd_iff.mp h; omega)
      have := h8 hG
      omega
    · have := Nat.odd_iff.mp ho
      exact Nat.odd_iff.mpr (by omega)
    · intro h; contradiction
    · rw [hx] at hnear
      nlinarith only [hnear]
    · rw [hx,hce,hT,ht] at heq
      nlinarith only [heq]
  have hNd := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left hs
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hNd
  refine ⟨a,G,C,3*X,27*t,?_,dvd_refl _,dvd_mul_left _ _,?_,d.cpos,hsz,h8,
    (by decide : Odd (3:ℕ)).mul ho,fun _ => dvd_mul_right _ _,by positivity,?_,?_⟩
  · rwa [← ha]
  · apply Nat.succ_le_of_lt
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  · nlinarith only [hnear]
  · rw [ht,ha] at heq
    nlinarith only [heq]


/-- A bound for the product of arbitrary odd factors of the row
and the discriminant. -/
theorem Profile.odds {a H e x y : ℕ} (h : Profile n G a H e x y)
    (u v : ℕ) (hu : u ∣ n) (huo : Odd u) (hv : v ∣ e) (hvo : Odd v) :
    128*v*u^4 < 27*n := by
  have hud : u ∣ H := ((Nat.coprime_two_right.mpr huo).pow_right a).dvd_of_dvd_mul_right
    (h.row ▸ hu)
  have hH : 0 < H := by
    by_contra! hh
    have := h.row
    have hs := h.size
    rw [show H = 0 by omega, zero_mul] at this
    omega
  rcases Nat.even_or_odd H with h2|h2
  · have hdu := (Nat.coprime_two_left.mpr huo).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp h2) hud
    have hb := Nat.mul_le_mul (Nat.le_of_dvd h.pos hv)
      (Nat.pow_le_pow_left (Nat.le_of_dvd hH hdu) 4)
    nlinarith only [hb,h.size,Nat.zero_le (v*u^4)]
  · have hdv := ((Nat.coprime_two_left.mpr hvo).pow_left 3).mul_dvd_of_dvd_of_dvd
      (h.evenFactor h2) hv
    have hb := Nat.mul_le_mul (Nat.le_of_dvd h.pos hdv)
      (Nat.pow_le_pow_left (Nat.le_of_dvd hH hud) 4)
    nlinarith only [hb,h.size]

theorem Profile.curve {a H e x y : ℕ} (h : Profile n G a H e x y) :
    ∃ E : WeierstrassCurve ℤ, E.c₄ = x ∧ E.c₆^2 = (y : ℤ)^2 ∧
      E.Δ = (e : ℤ)*2^(2*a-8) := by
  have h36 := h.power
  have he : (x : ℤ)^3 - (y : ℤ)^2 = 1728 * ((e : ℤ)*2^(2*a-8)) := by
    have ha : (2 : ℤ)^(2*a) = 256*2^(2*a-8) := by
      rw [show (2 : ℤ)^(2*a) = 2^(8+(2*a-8)) by rw [show 8+(2*a-8)=2*a by omega],
        pow_add]
      norm_num
    have h0 := h.eqn
    zify at h0
    rw [← pow_mul,mul_comm a 2,ha] at h0
    linarith only [h0]
  have ht : (3 : ℤ) ∣ x → (27 : ℤ) ∣ y := by exact_mod_cast h.three
  obtain ⟨E,hx,hy⟩ := model (y := y) (by exact_mod_cast h.odd : Odd (x : ℤ)) ⟨_,he⟩ ht
  have hc := E.c_relation
  rw [hx,hy,he] at hc
  exact ⟨E,hx,hy,by omega⟩

end CubicEC

/-- The auxiliary curve has multiplicative reduction at 2 by the standard
criterion on integral Weierstrass models. We prove the integral invariants
used in that criterion, without importing any conductor calculation. -/
theorem i3_integral_curve {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (a H e : ℕ) (E : WeierstrassCurve ℤ),
      n = H*2^a ∧ n.gcd j ∣ H ∧ H ∣ 3*n.gcd j ∧ 36 ≤ a ∧
      0 < e ∧ 16*e*H^4 < 27*n ∧ Odd E.c₄ ∧
      0 < 2^19*E.c₆^2 ∧ 2^19*E.c₆^2 < E.c₄^3 ∧ E.Δ = (e : ℤ)*2^(2*a-8) ∧
      ∀ u v : ℕ, u ∣ n → Odd u → v ∣ e → Odd v → 128*v*u^4 < 27*n := by
  obtain ⟨G,N,J,K,X,C,q,hG,hn,hcol,hN,hjk,hs,he,ho,hX,hu,hq,d⟩ :=
    i3_cover_coordinates hj hjn hg
  have hq3 := Cover.three_dvd_q hj hjn hg hn hcol hN hjk hX hq
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have hsz := Cover.sharp d (i3_constraints hj hjn hg).1 hn (by omega) hN hX
  obtain ⟨a,H,e,x,y,h⟩ := CubicEC.normalize d hn hG hcol hN hs he ho hX hu hsz
    (i3_large_row hj hjn hg).2 h0 hq3
  obtain ⟨E,hx,hy,hD⟩ := h.curve
  rw [← hG]
  refine ⟨a,H,e,E,h.row,h.first,h.last,h.power,h.pos,h.size,?_,?_,?_,hD,h.odds⟩
  · rw [hx]; exact_mod_cast h.odd
  · rw [hy]; have := h.nonzero; positivity
  · rw [hx,hy]; exact_mod_cast h.close

end Erdos699I3
