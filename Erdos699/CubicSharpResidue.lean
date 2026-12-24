module

public import Erdos699.CubicSquarePair
public import Erdos699.CubicCenter

/-!
# Exact remainders and a convergent on the cubic cover

Write G = gcd(n,j), n = 2GH. The second square root D determines
a positive integer a by a + GD = 3X. In fact GX² = aH + D, and the
separation from the middle of the row gives the strict bound 4DG² < 9H.
Thus all multiples of X² with multiplier b ≤ 4G²/9 have prescribed
residue intervals modulo H. For G ≥ 5, the quotient a/G is a convergent
of X²/H, with its reduced denominator determined by G and X.
-/

@[expose] public section
namespace Erdos699I3
namespace Cover

variable {G H X C t D a : ℕ}

/-- The square pair and the exact quotient and remainder identities
attached to the same cubic coordinates. -/
structure SharpResidue (G H X C t D a : ℕ) : Prop where
  gpos : 0 < G
  hpos : 0 < H
  xpos : 0 < X
  cpos : 0 < C
  tpos : 0 < t
  dlarge : 3*t < D
  apos : 0 < a
  oddX : Odd X
  cube : X^3 = C*H^2 + 3*t^2
  square : D^2 = C*X + 9*t^2
  cross : X*D = 3*t^2*G + C*H
  lower : X^2 < D*H
  linear : a + G*D = 3*X
  quotient : D + H*a = G*X^2
  norm : a^2 + 3*C = C*G^2*X
  product : a*X + C = C*G*H
  upper : 4*D*G^2 < 9*H

private theorem numerator (hX : 0 < X) (hC : 0 < C)
    (hn : 1 < G*H) (he : X^3 = C*H^2 + 3*t^2)
    (hx : X*D = 3*t^2*G + C*H)
    (hm : 3*t^2*G^2 + 2*C*H*G = C + 3*X^2) :
    ∃ a : ℕ, 0 < a ∧ a + G*D = 3*X ∧ D + H*a = G*X^2 ∧
      a^2 + 3*C = C*G^2*X ∧ a*X + C = C*G*H := by
  have hp : G*D < 3*X := by
    apply Nat.lt_of_mul_lt_mul_left (a := X)
    linarith only [hm, congrArg (fun z : ℕ => G*z) hx, Nat.mul_lt_mul_of_pos_left hn hC]
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hp.le
  have hl : a + G*D = 3*X := by omega
  have hprod : a*X + C = C*G*H := by
    linear_combination X*hl - G*hx - hm
  have hq : D + H*a = G*X^2 := by
    apply Nat.eq_of_mul_eq_mul_left hX
    linear_combination hx + H*hprod - G*he
  refine ⟨a, by omega, hl, hq, ?_, hprod⟩
  apply Nat.eq_of_mul_eq_mul_left hX
  linear_combination a*hprod - C*hl + C*G*hq

private theorem gap_fourth {n z : ℕ} (hn : 10^15 < n) (hz : n^5 < 2500*z^6) :
    16*n^3 < z^4 := by
  by_contra! h
  have h1 := Nat.pow_lt_pow_left hz (by decide : 2 ≠ 0)
  have h2 := Nat.pow_le_pow_left h 3
  have hp : 0 < n := by omega
  linarith only [h1,h2,Nat.mul_lt_mul_of_pos_right hn (pow_pos hp 9), pow_pos hp 9]

private theorem gap_scaled {n j Z : ℕ} (hn : 10^15 < n) (hj : 2*j ≤ n)
    (hz : n^5 < 2500*(n-2*j)^6) (hc : 3*(j*(n-j)) = (n-1)*Z) :
    18*(n : ℤ) < (3*(n : ℤ)-4*Z)^2 := by
  have hh := gap_fourth hn hz
  zify [hj,show j ≤ n by omega,show 1 ≤ n by omega] at hh hc
  have he : (3*(n : ℤ)-4*Z)*(n-1)+3*n = 3*((n : ℤ)-2*j)^2 := by
    linear_combination 4*hc
  by_contra! h
  have hs := mul_le_mul_of_nonneg_right h (sq_nonneg ((n : ℤ)-1))
  have hp : 0 < (n : ℤ) := by omega
  have hu := sq_nonneg ((3*(n : ℤ)-4*Z)*(n-1)-3*n)
  have hw := congrArg (fun z : ℤ => z^2) he
  linarith only [hh,hs,hu,hw,pow_pos hp 3,
    mul_nonneg hp.le (show 0 ≤ (n : ℤ)-1 by omega)]

private theorem upper_bound {n j : ℕ} (hn : 10^15 < n) (hj : 2*j ≤ n)
    (hz : n^5 < 2500*(n-2*j)^6) (hc : 3*(j*(n-j)) = (n-1)*(G^2*X))
    (hr : n = G*(2*H)) (hl : a + G*D = 3*X) (hq : D + H*a = G*X^2) :
    4*D*G^2 < 9*H := by
  have ht := gap_scaled hn hj hz hc
  have hp : 0 < G := Nat.pos_of_mul_pos_right (by omega : 0 < G*(2*H))
  zify at hr hl hq hp ⊢
  push_cast at ht
  have he : (3*(n : ℤ)-4*G^2*X)^2 + 8*D*G^3*(n-2) = 9*n^2 := by
    rw [hr]
    linear_combination 16*G^3*H*hl - 16*G^3*hq
  have hh : 8*(D : ℤ)*G^3 < 9*n := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (n : ℤ)-2 by omega)
    linarith only [ht, he]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hh,hr]

/-- From G = 2 onward the two auxiliary integers are the actual
remainder and quotient in ordinary Euclidean division. -/
theorem SharpResidue.euclidean (s : SharpResidue G H X C t D a) (hg : 2 ≤ G) :
    (G*X^2) % H = D ∧ (G*X^2) / H = a := by
  have hD : D < H := by
    linarith only [s.upper, Nat.mul_le_mul_left D (Nat.pow_le_pow_left hg 2),
      show 0 ≤ D by omega]
  rw [← s.quotient, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hD,
    Nat.add_mul_div_left _ _ s.hpos, Nat.div_eq_of_lt hD, zero_add]
  exact ⟨rfl,rfl⟩

/-- All multiples in the whole indicated range occupy prescribed intervals.
The right side uses only the original coordinates and the one small residue D. -/
theorem SharpResidue.multiples (s : SharpResidue G H X C t D a)
    {b : ℕ} (hb : 9*b ≤ 4*G^2) :
    G*((b*X^2) % H) = H*((3*b*X) % G) + b*D ∧ b*D < H := by
  have hD : b*D < H := by linarith only [s.upper, Nat.mul_le_mul_left D hb]
  have hm : (3*b*X) % G = (b*a) % G := by
    rw [show 3*b*X = b*a + G*(b*D) by linear_combination b*s.linear.symm,
      Nat.add_mul_mod_self_left]
  have hs : H*((b*a) % G) + b*D < G*H := by
    have h := Nat.mod_lt (b*a) s.gpos
    linarith only [hD,Nat.mul_le_mul_left H (show (b*a) % G + 1 ≤ G by omega)]
  have he : G*(b*X^2) = H*((b*a) % G) + b*D + (G*H)*(b*a/G) := by
    linear_combination b*s.quotient.symm + H*(Nat.mod_add_div (b*a) G).symm
  rw [hm, ← Nat.mul_mod_mul_left, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  exact ⟨rfl,hD⟩

/-- An interval exclusion with no auxiliary root or quotient in its statement. -/
theorem SharpResidue.small_iff (s : SharpResidue G H X C t D a)
    {b : ℕ} (hb : 9*b ≤ 4*G^2) :
    G*((b*X^2) % H) < H ↔ G ∣ 3*b*X := by
  obtain ⟨he,hs⟩ := s.multiples hb
  rw [he]
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    by_contra! hn
    have hh := Nat.mul_le_mul_left H (show 1 ≤ (3*b*X) % G by omega)
    omega
  · intro hd
    rwa [Nat.mod_eq_zero_of_dvd hd, mul_zero, zero_add]

/-- The unreduced fraction's denominator loss is exactly gcd(G,3X). -/
theorem SharpResidue.den (s : SharpResidue G H X C t D a) :
    ((a : ℚ)/G).den = G / G.gcd (3*X) := by
  have hq : (a : ℚ)/G = mkRat a G := by rw [Rat.mkRat_eq_div, Int.cast_natCast]
  rw [hq, Rat.den_mkRat, ite_eq_right s.gpos.ne', Int.natAbs_natCast, ← s.linear,
    Nat.gcd_add_mul_left_right]

/-- One-sided error bound, with no loss from removing common factors with H. -/
theorem SharpResidue.approx (s : SharpResidue G H X C t D a) :
    0 < (X : ℝ)^2/H - ((a : ℚ)/G : ℚ) ∧
      (X : ℝ)^2/H - ((a : ℚ)/G : ℚ) < 9/(4*(G : ℝ)^3) := by
  have hg : 0 < (G : ℝ) := by exact_mod_cast s.gpos
  have hh : 0 < (H : ℝ) := by exact_mod_cast s.hpos
  have hd : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by have := s.dlarge; omega)
  have he : (X : ℝ)^2/H - ((a : ℚ)/G : ℚ) = D/(H*(G : ℝ)) := by
    push_cast
    field_simp
    have hq : (D : ℝ) + H*a = G*(X : ℝ)^2 := by exact_mod_cast s.quotient
    linarith only [hq]
  rw [he]
  refine ⟨by positivity, ?_⟩
  field_simp
  have hu : 4*(D : ℝ)*G^2 < 9*H := by exact_mod_cast s.upper
  linarith only [hu]

/-- Legendre's criterion applies from G = 5, even before reducing a/G. -/
theorem SharpResidue.convergent (s : SharpResidue G H X C t D a) (hg : 5 ≤ G) :
    ∃ k : ℕ, (a : ℚ)/G = ((X : ℝ)^2/H).convergent k := by
  apply Real.exists_rat_eq_convergent
  rw [abs_of_pos s.approx.1]
  apply s.approx.2.trans_le
  have hq : (((a : ℚ)/G).den : ℝ) ≤ G := by
    exact_mod_cast (show ((a : ℚ)/G).den ≤ G by rw [s.den]; exact Nat.div_le_self _ _)
  have hd : 0 < (((a : ℚ)/G).den : ℝ) := by exact_mod_cast ((a : ℚ)/G).pos
  have hg' : (5 : ℝ) ≤ G := by exact_mod_cast hg
  have hp : (0 : ℝ) < G := by linarith only [hg']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ hd.le hq 2,
    mul_le_mul_of_nonneg_right hg' (sq_nonneg (G : ℝ)),sq_nonneg (G : ℝ)]

end Cover

/-- An actual failed column yields the original row and column identities,
the two squares, and the exact short remainder simultaneously. -/
theorem i3_sharp_residue {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ H X C t D a : ℕ, n = n.gcd j*(2*H) ∧
      3*(j*(n-j)) = (n-1)*((n.gcd j)^2*X) ∧
      Cover.SharpResidue (n.gcd j) H X C t D a := by
  obtain ⟨G,N,J,K,X,C,q,hG,hn,hj',hN,-,-,hne,ho,hx,-,-,d⟩ :=
    i3_cover_coordinates hj hjn hg
  obtain ⟨H,t,D,hH,ht,hgt,he,hs,hD,-,hl⟩ := d.square_pair hne (by omega)
  have hrow : n = G*(2*H) := hn.trans (by rw [hH])
  have hcol : n-j = G*K := by
    rw [hN,mul_add] at hn
    omega
  have hc : 3*(j*(n-j)) = (n-1)*(G^2*X) := by
    rw [hcol,hj']
    linear_combination G^2*hx
  have hm : 3*t^2*G^2 + 2*C*H*G = C + 3*X^2 := by
    have hm := d.mono
    rw [ht,hH] at hm
    linarith only [hm]
  have hh : 1 < G*H := by linarith only [hrow,hj,hjn]
  obtain ⟨a,ha,haD,hq,hco,hp⟩ := Cover.numerator d.xpos d.cpos hh he hD hm
  have hu := Cover.upper_bound (i3_large_row hj hjn hg).2 hjn (i3_center hj hjn hg)
    hc hrow haD hq
  rw [← hG]
  exact ⟨H,X,C,t,D,a,hrow,hc,d.gpos,by have := d.npos; omega,d.xpos,d.cpos,
    by have := d.qpos; omega,hgt,ha,ho,he,hs,hD,hl,haD,hq,hco,hp,hu⟩

end Erdos699I3
