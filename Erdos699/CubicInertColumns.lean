module

public import Erdos699.CubicHessianOnePrime
public import Erdos699.CubicHessianSplit

/-!
# Prime support and the two adjacent rows in a discriminant square class

Given e = E z², an inert prime for −3E cannot divide the row or X.
The same holds for primes occurring just once in E. At all these primes
the column product has exactly the valuation of n−1. The part of n−2
supported there divides both shifted columns.
-/

@[expose] public section
namespace Erdos699I3.Hessian

/-- No squarefreeness assumption on E is needed at the inert primes. -/
def RestrictedSupport (E v : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ v → 3 < p ∧ (Inert p E ∨ (p ∣ E ∧ ¬ p^2 ∣ E))

/-- These gcds account for full prime powers, including those of mixed support. -/
structure ColumnPattern (n j X v : ℕ) : Prop where
  coprime : v.Coprime (n*X)
  adjacent : v.gcd (j*(n-j)) = v.gcd (n-1)
  shifted : v.gcd (n-2) ∣ (j-1).gcd (n-j-1)

/-- Both discriminant equations in ordinary natural numbers. -/
structure ColumnData (n j G a d e X : ℕ) : Prop where
  col : 3 < j
  half : 2*j ≤ n
  val : d=1 ∨ d=3
  row : n=G*d*2^a
  epos : 0 < e
  left : 3*j*(n-j)=(n-1)*G^2*X
  right : 4*G^2*X^3=d^4*e*(n-2)^2+12*X^2
  triple : n-2 ∣ j*(j-1)*(j-2)

namespace ColumnData
variable {n j G a d e X E z v p : ℕ}

private theorem xpos (h : ColumnData n j G a d e X) : 0 < X :=
  Nat.pos_of_mul_pos_left (show 0 < (n-1)*G^2*X by
    rw [← h.left]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by have := h.col; omega))
      (by have := h.col; have := h.half; omega))

/-- Reduce 2X : d²z(n−2) before reading the quadratic obstruction. -/
theorem reduced (h : ColumnData n j G a d e X) (he : e=E*z^2) :
    ∃ r s : ℕ, r.Coprime s ∧ r^2 ∣ E ∧ r^2*(G^2*X)=3*r^2+E*s^2 ∧
      2*X*s=r*(d^2*z*(n-2)) := by
  let V := d^2*z*(n-2)
  obtain ⟨r,s,hco,hr,hs⟩ := Nat.exists_coprime (2*X) V
  have hg := Nat.gcd_pos_of_pos_left V (show 0 < 2*X by have := h.xpos; omega)
  have h0 : (2*X)^2*(G^2*X)=3*(2*X)^2+E*V^2 := by
    have hh := h.right
    rw [he] at hh
    unfold V
    linear_combination hh
  have hn : r^2*(G^2*X)=3*r^2+E*s^2 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hg 2)
    conv at h0 => lhs; arg 1; rw [hr]
    conv at h0 => rhs; lhs; rhs; rw [hr]
    conv at h0 => rhs; rhs; rhs; rw [hs]
    linear_combination h0
  have hd : r^2 ∣ E*s^2 := by
    rw [← Nat.dvd_add_right (dvd_mul_left (r^2) 3),← hn]
    exact dvd_mul_right _ _
  refine ⟨r,s,hco,(hco.pow 2 2).dvd_of_dvd_mul_right hd,hn,?_⟩
  change 2*X*s=r*V
  calc
    _ = r*((2*X).gcd V)*s := congrArg (· * s) hr
    _ = r*(s*((2*X).gcd V)) := by ring
    _ = _ := congrArg (r * ·) hs.symm

/-- A squarefree representative gives an integral, unscaled norm. -/
theorem norm (h : ColumnData n j G a d e X) (he : e=E*z^2) (hs : Squarefree E) :
    ∃ y : ℕ, G^2*X=3+E*y^2 ∧ 2*X*y=d^2*z*(n-2) := by
  obtain ⟨r,y,-,hd,hn,hv⟩ := h.reduced he
  have hr : r=1 := Nat.isUnit_iff.mp (hs r (by rwa [← sq]))
  exact ⟨y,by simpa [hr] using hn,by simpa [hr] using hv⟩

/-- An excluded prime cannot occur in either factor of the norm. -/
theorem exclude (h : ColumnData n j G a d e X) (he : e=E*z^2) (hp : p.Prime)
    (hl : 3 < p) (hi : Inert p E ∨ (p ∣ E ∧ ¬ p^2 ∣ E)) : ¬ p ∣ G*X := by
  obtain ⟨r,s,hco,hd,hn,-⟩ := h.reduced he
  have h3 : ¬ p ∣ 3 := fun hd => (Nat.not_le.mpr hl) (Nat.le_of_dvd (by decide) hd)
  intro hx
  have hp0 : p ∣ 3*r^2+E*s^2 := by
    rw [← hn,sq G,mul_assoc G G X]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hx _) _
  have hr (hs : p ∣ E*s^2) : p ∣ r :=
    hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ((Nat.dvd_add_left hs).mp hp0)).resolve_left h3)
  rcases hi with hi|⟨hE,hnp⟩
  · have hs : p ∣ s := by
      have hi' : (p:ℤ) ∣ (3*(r:ℤ))^2+3*E*(s:ℤ)^2 := by
        rw [show (3*(r:ℤ))^2+3*E*(s:ℤ)^2=3*(3*(r:ℤ)^2+E*(s:ℤ)^2) by ring]
        exact dvd_mul_of_dvd_right (by exact_mod_cast hp0) _
      exact_mod_cast hi _ _ hi'
    have hp1 := Nat.dvd_gcd (hr (dvd_mul_of_dvd_right (dvd_pow hs (by decide : 2 ≠ 0)) _)) hs
    rw [hco.gcd_eq_one] at hp1
    exact hp.not_dvd_one hp1
  · exact hnp ((pow_dvd_pow_of_dvd (hr (dvd_mul_of_dvd_left hE _)) 2).trans hd)

private theorem shifted_of_coprime (h : ColumnData n j G a d e X)
    (hco : v.Coprime (j*(n-j))) (hv : v ∣ n-2) : v ∣ (j-1).gcd (n-j-1) := by
  obtain ⟨hj,hc⟩ := Nat.coprime_mul_iff_right.mp hco
  have hsub := h.col
  have hhalf := h.half
  have h2 : v.Coprime (j-2) := by
    apply Nat.coprime_of_dvd
    intro p hp hpv hpd
    have hpc : p ∣ n-j := by
      rw [show n-j=(n-2)-(j-2) by omega]
      exact Nat.dvd_sub (hpv.trans hv) hpd
    exact hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpv) hpc
  have hl := hj.dvd_of_dvd_mul_left (h2.dvd_of_dvd_mul_right (hv.trans h.triple))
  exact Nat.dvd_gcd hl (by rw [show n-j-1=n-2-(j-1) by omega]; exact Nat.dvd_sub hv hl)

theorem pattern (h : ColumnData n j G a d e X) (he : e=E*z^2)
    (hv : RestrictedSupport E v) : ColumnPattern n j X v := by
  have hco : v.Coprime (G*X) := Nat.coprime_of_dvd fun p hp hpv =>
    h.exclude he hp (hv p hp hpv).1 (hv p hp hpv).2
  obtain ⟨hg,hx⟩ := Nat.coprime_mul_iff_right.mp hco
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 3) : v.Coprime k := by
    apply Nat.coprime_of_dvd
    intro p hp hpv hd
    have := (hv p hp hpv).1
    have := Nat.le_of_dvd hk hd
    omega
  have hd := h.val
  have hn : v.Coprime n := by
    rw [h.row]
    exact (hg.mul_right (hsmall d (by omega) (by omega))).mul_right
      ((hsmall 2 (by decide) (by decide)).pow_right a)
  have hadj : v.gcd (j*(n-j))=v.gcd (n-1) := by
    rw [← (hsmall 3 (by decide) (by decide)).symm.gcd_mul_left_cancel_right,
      ← mul_assoc,h.left,hx.symm.gcd_mul_right_cancel_right,
      (hg.pow_right 2).symm.gcd_mul_right_cancel_right]
  refine ⟨hn.mul_right hx,hadj,h.shifted_of_coprime ?_ (Nat.gcd_dvd_right _ _)⟩
  apply Nat.coprime_of_dvd
  intro p hp hpv hpj
  have hpv' := hpv.trans (Nat.gcd_dvd_left _ _)
  have hpn := Nat.dvd_gcd hpv' hpj
  rw [hadj] at hpn
  have hone := Nat.dvd_sub (hpn.trans (Nat.gcd_dvd_right _ _)) (hpv.trans (Nat.gcd_dvd_right _ _))
  rw [show n-1-(n-2)=1 by have := h.col; have := h.half; omega] at hone
  exact hp.not_dvd_one hone

/-- The squarefree factor also controls the size of the part of n−2
carried by restricted primes. -/
theorem shifted_bound (h : ColumnData n j G a d e X) (he : e=E*z^2)
    (hs : Squarefree E) (hv : RestrictedSupport E v) :
    4*E*(v.gcd (n-2))^2 < 3*n := by
  obtain ⟨y,hy,hy'⟩ := h.norm he hs
  have hj := h.col
  have hjn := h.half
  have hd := h.val
  have hpos : 0 < d^2*z*(n-2) := by
    have hh : 0 < E*z^2 := he ▸ h.epos
    have hz : 0 < z := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hh)
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) hz) (by omega)
  have hyp : 0 < y := Nat.pos_of_mul_pos_left (show 0 < 2*X*y by rwa [hy'])
  have hco : v.Coprime 2 := by
    apply Nat.coprime_of_dvd
    intro p hp hpv hp2
    have := (hv p hp hpv).1
    have := Nat.le_of_dvd (by decide : 0 < 2) hp2
    omega
  have hX := (Nat.coprime_mul_iff_right.mp (h.pattern he hv).coprime).2
  have hb : v.gcd (n-2) ∣ y := by
    apply ((hco.mul_right hX).of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left
    rw [hy']
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (4*E) (Nat.pow_le_pow_left (Nat.le_of_dvd hyp hb) 2))
  have hl := h.left
  rw [mul_assoc (n-1),hy] at hl
  apply Nat.lt_of_mul_lt_mul_right (a := n-1)
  zify [show 1 ≤ n by omega,show j ≤ n by omega] at hl ⊢
  linarith only [hl,sq_nonneg ((n:ℤ)-2*j),show (2:ℤ) ≤ n by omega]

/-- In the square class the exceptional primes two and three
also have bounded valuations in the norm. -/
theorem square_small (h : ColumnData n j G a d e X) (he : e=z^2) :
    ¬ 8 ∣ G^2*X ∧ ¬ 9 ∣ G^2*X ∧ ¬ 4 ∣ G ∧ ¬ 3 ∣ G ∧ ¬ 9 ∣ n := by
  obtain ⟨y,hy,-⟩ := h.norm (E:=1) (z:=z) (by simpa using he) squarefree_one
  rw [one_mul] at hy
  have hn8 : ¬ 8 ∣ G^2*X := by
    rw [hy,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
    have := Nat.mod_lt y (by decide : 0 < 8)
    interval_cases y%8 <;> decide
  have hn9 : ¬ 9 ∣ G^2*X := by
    rw [hy,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
    have := Nat.mod_lt y (by decide : 0 < 9)
    interval_cases y%9 <;> decide
  have h4 : ¬ 4 ∣ G := fun hd =>
    hn8 (dvd_mul_of_dvd_left ((show 8 ∣ 4^2 by decide).trans (pow_dvd_pow_of_dvd hd 2)) _)
  have h3 : ¬ 3 ∣ G := fun hd => hn9 (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _)
  refine ⟨hn8,hn9,h4,h3,?_⟩
  rw [h.row]
  intro hn
  have h9 : 9 ∣ G*d := ((show Nat.Coprime 9 2 by decide).pow_right a).dvd_of_dvd_mul_right hn
  rcases h.val with rfl|rfl
  · rw [mul_one] at h9
    omega
  · exact h3 (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 3) h9)

/-- Every large prime dividing nX is one modulo three in this class. -/
theorem square_split (h : ColumnData n j G a d e X) (he : e=z^2)
    (hp : p.Prime) (hl : 3 < p) (hpn : p ∣ n*X) : p%3=1 := by
  by_contra hne
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have hi : Inert p 1 := by
    simpa using Inert.square (r:=1) hp hl (by omega) hp.not_dvd_one
  have hv : RestrictedSupport 1 p := by
    intro q hq hqp
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]
    exact ⟨hl,Or.inl hi⟩
  have hc := h.pattern (E:=1) (z:=z) (by simpa using he) hv
  exact hp.coprime_iff_not_dvd.mp hc.coprime hpn

/-- This gives the gcd and size conditions simultaneously for an arbitrary
product of powers of primes greater than three and two modulo three. -/
theorem square_columns (h : ColumnData n j G a d e X) (he : e=z^2)
    (hv : ∀ p : ℕ, p.Prime → p ∣ v → 3 < p ∧ p%3=2) :
    ColumnPattern n j X v ∧ 4*(v.gcd (n-2))^2 < 3*n := by
  have hx : RestrictedSupport 1 v := by
    intro p hp hpv
    obtain ⟨hl,hp3⟩ := hv p hp hpv
    exact ⟨hl,Or.inl (by simpa using Inert.square (r:=1) hp hl hp3 hp.not_dvd_one)⟩
  have he' : e=1*z^2 := by simpa using he
  exact ⟨h.pattern he' hx,by simpa using h.shifted_bound he' squarefree_one hx⟩

end ColumnData
end Erdos699I3.Hessian

namespace Erdos699I3

/-- An original failed column gives one set of coordinates to which all the
local theorems above apply. There is no bound on the row or on the primes. -/
theorem i3_inert_columns {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ a d e X : ℕ, Hessian.ColumnData n j (n.gcd j) a d e X ∧ 36 ≤ a ∧ 229 ≤ e ∧
      (∀ z : ℕ, e=z^2 → ¬ 4 ∣ j ∧ ¬ 9 ∣ n ∧
        ∀ p : ℕ, p.Prime → 3 < p → p ∣ n*X → p%3=1) := by
  obtain ⟨a,d,e,X,hd,hn,ha,he,hl,hr,-⟩ := i3_hessian_one_prime hj hjn hg
  obtain ⟨hn4,-,-,ht⟩ := i3_constraints hj hjn hg
  have h : Hessian.ColumnData n j (n.gcd j) a d e X :=
    ⟨hj,hjn,hd,hn,by omega,hl,hr,(dvd_mul_left _ _).trans ht⟩
  refine ⟨a,d,e,X,h,ha,he,?_⟩
  intro z hz
  obtain ⟨-,-,h4,-,h9⟩ := h.square_small hz
  exact ⟨fun h4j => h4 (Nat.dvd_gcd hn4 h4j),h9,fun _ hp hl hd => h.square_split hz hp hl hd⟩

end Erdos699I3
