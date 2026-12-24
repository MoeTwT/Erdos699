module

public import Erdos699.CubicInertColumns
public import Erdos699.CubicHessianSupport
public import Erdos699.CubicHessianMinimum
public import Erdos699.CubicHessianSquare
public import Erdos699.CubicMiddleGroup
import all Erdos699.CubicHessian

/-!
# The minimal square discriminant controls the middle quotient

For M = (n−2)/2 = AB with B = gcd(M,j−1), write X = A r.
For any e = D z² with D a discriminant modulo four, a minimal
multiplier m obtained by descent divides both z and 3r. If D = 1,
this yields explicit lower bounds on the quotient r.
-/

@[expose] public section
namespace Erdos699I3.Hessian

private theorem as_minimal {m : ℕ} (hm : Core.Minimal 1 m) : Minimal m := by
  obtain ⟨f,hf,hd⟩ := hm.root
  refine ⟨hm.pos,⟨f,hf,by simpa using hd⟩,?_⟩
  rintro t ht ⟨g,hg,hgd⟩
  exact hm.least t ht ⟨g,hg,by simpa using hgd⟩

private theorem small_three {m : ℕ} (hm : Core.Minimal 1 m) (h3 : 3 ∣ m) :
    63 ≤ m := by
  have h9 := hm.three_square h3 (by decide)
  have h := (as_minimal hm).representation.1
  have ho := Nat.odd_iff.mp hm.odd
  by_contra! hlt
  have he : m=45 := by omega
  have := (as_minimal hm).prime_class (by decide : Nat.Prime 5) (by omega)
  omega

/-- The 3-part of the multiplier may cost one extra factor 3.
All other primes occur in r itself. -/
private theorem minimal_dvd {D m r : ℕ} (hm : Core.Minimal D m)
    (hr : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ r) : m ∣ 3*r := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  rcases Nat.eq_zero_or_pos k with hk|hk
  · simp [hk]
  have hp' := hr p hp ((dvd_pow_self p hk.ne').trans hd)
  rcases hm.power hp hd with h|⟨rfl,h⟩
  · rw [show k=1 by omega,pow_one]
    exact dvd_mul_of_dvd_right hp' _
  exact (pow_dvd_pow 3 h).trans (Nat.mul_dvd_mul (dvd_refl _) hp')

/-- An explicit divisor of the residual quotient and its size. -/
structure MiddleRoot (d r z m : ℕ) : Prop where
  divides : m ∣ z
  quotient : m ∣ 3*r
  size : 31 ≤ m
  repr : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ m=u^2+27*v^2
  bound : 21 ≤ r
  unit : ¬ 3 ∣ r → m ∣ r ∧ 31 ≤ r
  third : d=3 → 3*m ∣ r ∧ 93 ≤ r

namespace ColumnData

variable {n j G a d e X A B r z m : ℕ}

private theorem three_A (h : ColumnData n j G a d e X) (hn9 : ¬ 9 ∣ G^2*X)
    (hAB : n-2=2*(A*B)) (hc : A ∣ j*(n-j)) : ¬ 3 ∣ A := by
  intro h3
  have hn : 3 ∣ n-2 := by rw [hAB]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3 _) _
  have h9 : 9 ∣ (n-1)*(G^2*X) := by
    rw [← mul_assoc,← h.left,mul_assoc]
    exact Nat.mul_dvd_mul (dvd_refl 3) (h3.trans hc)
  have hco : Nat.Coprime 9 (n-1) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬ 3 ∣ n-1 by have := h.col; have := h.half; omega)).pow_left 2
  exact hn9 (hco.dvd_of_dvd_mul_left h9)

/-- The original norm after cancellation of the full factor A². -/
theorem residual_norm (h : ColumnData n j G a d e X) (hA : 0 < A)
    (hAB : n-2=2*(A*B)) (hx : X=A*r) :
    r^2*(G^2*X)=3*r^2+d^4*e*B^2 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*A^2 by positivity)
  have hh := h.right
  rw [hAB,hx] at hh
  rw [hx]
  linear_combination hh

private theorem residual_primes {D : ℕ} (h : ColumnData n j G a d e X) (he : e=D*z^2)
    (hA : 0 < A) (hr : 0 < r) (hAB : n-2=2*(A*B)) (hc : A ∣ j*(n-j)) (hx : X=A*r)
    (hm : m ∣ z) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ 3*X) :
    ∀ p : ℕ, p.Prime → p ∣ m → p ∣ r := by
  have heq := h.residual_norm hA hAB hx
  have hle : 3 ≤ G^2*X := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 2)
    rw [heq,mul_comm (r^2) 3]
    exact Nat.le_add_right _ _
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hle
  have hprod : r^2*y=d^4*e*B^2 := by
    rw [hy] at heq
    linear_combination heq
  intro p hp hpm
  by_contra hpr
  have hpy : p^2 ∣ y := by
    apply ((hp.coprime_iff_not_dvd.mpr hpr).pow 2 2).dvd_of_dvd_mul_left
    rw [hprod,he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hpm.trans hm) 2) _) _) _
  have hp3 : p=3 := by
    apply (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    rcases hp.dvd_mul.mp (hs p hp hpm) with h|hX
    · exact h
    apply (Nat.dvd_add_left ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hpy)).mp
    rw [← hy]
    exact dvd_mul_of_dvd_right hX _
  subst p
  have hn9 : ¬ 9 ∣ G^2*X := by norm_num at hpy; omega
  have hg : ¬ 3 ∣ G := fun hd =>
    hn9 (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _)
  have hdiv : 3 ∣ G^2*X := by norm_num at hpy; omega
  have hX := (Nat.prime_three.dvd_mul.mp hdiv).resolve_left
    (fun hG => hg (Nat.prime_three.dvd_of_dvd_pow hG))
  rw [hx] at hX
  exact h.three_A hn9 hAB hc ((Nat.prime_three.dvd_mul.mp hX).resolve_right hpr)

/-- No squarefree hypothesis is needed. The multiplier may be chosen
with all its primes dividing r and its full value dividing 3r. -/
theorem middle_core {D : ℕ} (h : ColumnData n j G a d e X) (he : e=D*z^2)
    (h4 : D%4=0 ∨ D%4=1)
    (hA : 0 < A) (hr : 0 < r) (hAB : n-2=2*(A*B)) (hc : A ∣ j*(n-j)) (hx : X=A*r)
    (f : Binary) (hf : f.Valid) (hd : f.disc=e) (hZ : (d:ℤ)^2*f.C=3*X) :
    ∃ m : ℕ, m ∣ z ∧ Core.Minimal D m ∧ m ∣ 3*r ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ∣ r) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → (p:ℤ) ∣ f.C) := by
  have hep := h.epos
  rw [he] at hep
  have hD := Nat.pos_of_mul_pos_right hep
  have hz : 0 < z := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hep)
  have hd' : f.disc=(D:ℤ)*(z:ℤ)^2 := by rw [hd,he]; push_cast; rfl
  obtain ⟨m,hm,hmin,hs⟩ := f.supported_core hf hz hD h4 hd'
  have hs' (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p ∣ 3*X := by
    have ht : (p:ℤ) ∣ 3*X := by rw [← hZ]; exact dvd_mul_of_dvd_right (hs p hp hpm) _
    exact_mod_cast ht
  have hres := h.residual_primes he hA hr hAB hc hx hm hs'
  exact ⟨m,hm,hmin,minimal_dvd hmin hres,hres,hs⟩

/-- Transport the minimal discriminant to the actual shifted quotient,
retaining the prime support of the original Hessian coefficient. -/
theorem middle_root (h : ColumnData n j G a d e X) (he : e=z^2)
    (hA : 0 < A) (hr : 0 < r) (hAB : n-2=2*(A*B)) (hc : A ∣ j*(n-j)) (hx : X=A*r)
    (f : Binary) (hf : f.Valid) (hd : f.disc=e) (hZ : (d:ℤ)^2*f.C=3*X) :
    ∃ m : ℕ, MiddleRoot d r z m := by
  obtain ⟨m,hm,hmin,hq,hres,hs⟩ := h.middle_core (D:=1) (z:=z) (by simpa using he)
    (by decide) hA hr hAB hc hx f hf hd hZ
  obtain ⟨hl,hu⟩ := (as_minimal hmin).representation
  have hunit (h3 : ¬ 3 ∣ m) : m ∣ r ∧ 31 ≤ r := by
    have hmr := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left hq
    exact ⟨hmr,hl.trans (Nat.le_of_dvd hr hmr)⟩
  refine ⟨m,hm,hq,hl,hu,?_,fun hn => hunit (fun h3 => hn (hres 3 Nat.prime_three h3)),?_⟩
  · by_cases h3 : 3 ∣ m
    · have := small_three hmin h3
      have := Nat.le_of_dvd (show 0 < 3*r by omega) hq
      omega
    exact le_trans (by decide : 21 ≤ 31) (hunit h3).2
  · intro hd3
    have h3 : ¬ 3 ∣ m := by
      intro h3
      obtain ⟨t,ht⟩ := hs 3 Nat.prime_three h3
      rw [hd3,ht] at hZ
      norm_num at hZ
      have h9 : 9 ∣ X := by omega
      exact (h.square_small he).2.1 (dvd_mul_of_dvd_right h9 _)
    have hx3 : 3 ∣ X := by rw [hd3] at hZ; norm_num at hZ; omega
    rw [hx] at hx3
    have hr3 := (Nat.prime_three.dvd_mul.mp hx3).resolve_left (h.three_A (h.square_small he).2.1 hAB hc)
    have hdiv := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).mul_dvd_of_dvd_of_dvd
      hr3 (hunit h3).1
    exact ⟨hdiv,by have := Nat.le_of_dvd hr hdiv; omega⟩

/-- The full factor of three is carried by r when the row has
one more factor of three than the gcd. -/
theorem third_core (h : ColumnData n j G a d e X) (hd : d=3) (hj3 : ¬ 3 ∣ j)
    (hAB : n-2=2*(A*B)) (hx : X=A*r) (f : Binary) (hZ : (d:ℤ)^2*f.C=3*X)
    (hm : m ∣ 3*r) (hs : ∀ p : ℕ, p.Prime → p ∣ m → (p:ℤ) ∣ f.C) :
    3*m ∣ r := by
  have hj := h.col
  have hjn := h.half
  have hn : 3 ∣ n := by rw [h.row,hd]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h9 : ¬ 9 ∣ G^2*X := by
    intro h9
    have ht : 9 ∣ 3*(j*(n-j)) := by
      rw [← mul_assoc,h.left,mul_assoc]
      exact dvd_mul_of_dvd_right h9 _
    have hc : 3 ∣ n-j := (Nat.prime_three.dvd_mul.mp
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) ht)).resolve_left hj3
    omega
  rw [hd] at hZ
  norm_num at hZ
  have h3 : ¬ 3 ∣ m := by
    intro h3
    obtain ⟨t,ht⟩ := hs 3 Nat.prime_three h3
    have h9x : 9 ∣ X := by omega
    exact h9 (dvd_mul_of_dvd_right h9x _)
  have hA : ¬ 3 ∣ A := by
    intro hA
    have : 3 ∣ n-2 := by rw [hAB]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hA _) _
    omega
  have hX : 3 ∣ X := by omega
  rw [hx] at hX
  have hco := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  exact hco.mul_dvd_of_dvd_of_dvd ((Nat.prime_three.dvd_mul.mp hX).resolve_left hA)
    (hco.symm.dvd_of_dvd_mul_left hm)

end ColumnData
end Erdos699I3.Hessian

namespace Erdos699I3

/-- The same A, B, r and discriminant are determined by the original row.
The lower bounds on r hold uniformly for every square discriminant. -/
theorem i3_square_middle {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let B := ((n-2)/2).gcd (j-1)
    ∃ a d e X A r : ℕ, Hessian.ColumnData n j (n.gcd j) a d e X ∧
      n-2=2*(A*B) ∧ X=A*r ∧ 2*((n.gcd j)^2*r) < 3*B ∧
      (∀ D z : ℕ, e=D*z^2 → (D%4=0 ∨ D%4=1) →
        ∃ m : ℕ, m ∣ z ∧ Hessian.Core.Minimal D m ∧ m ∣ 3*r ∧ (d=3 → 3*m ∣ r) ∧
          ∀ p : ℕ, p.Prime → p ∣ m → p ∣ r) ∧
      (∀ z : ℕ, e=z^2 → ∃ m : ℕ, Hessian.MiddleRoot d r z m) := by
  obtain ⟨w,C,-,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,-,hl,-,hz⟩ :=
    Hessian.associate_with_C w hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf,dvd_neg]
    exact pow_dvd_pow 2 (show 3 ≤ a by omega)
  have hn' : (n:ℤ)=(w.G:ℤ)*w.N := by exact_mod_cast w.row
  have hj' : (j:ℤ)=(w.G:ℤ)*w.J := by exact_mod_cast w.col
  have hl' : 3*j*(n-j)=(n-1)*w.G^2*w.X := by
    zify [show j ≤ n by omega,show 1 ≤ n by omega]
    rw [hn',hj']
    linear_combination (w.G:ℤ)^2*w.left
  have hr' : 4*w.G^2*w.X^3=d^4*e*(n-2)^2+12*w.X^2 := by
    rw [he]
    have hh := D.eqn
    have hm := D.mono
    zify [show 2 ≤ n by omega] at hh hm ⊢
    rw [hn']
    linear_combination (w.G:ℤ)^2*hh+hm
  obtain ⟨h4,-,-,ht⟩ := i3_constraints hj hjn hg
  have h : Hessian.ColumnData n j w.G a d e w.X :=
    ⟨hj,hjn,hd,w.row.trans (by rw [hN,mul_assoc]),by omega,hl',hr',(dvd_mul_left _ _).trans ht⟩
  let B := ((n-2)/2).gcd (j-1)
  obtain ⟨-,A,r,hA,hr,hAB,hac,heq,hb,-⟩ := i3_middle_group hj hjn hg
  change (n-2)/2=A*B at hAB
  have hAB' : n-2=2*(A*B) := by omega
  rw [← w.gcd] at heq hb ⊢
  have hx : w.X=A*r := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (show 0 < n-1 by omega) (pow_pos D.gpos 2))
    linear_combination heq - hl'
  refine ⟨a,d,e,w.X,A,r,h,hAB',hx,hb,?_,?_⟩
  · intro E z hez hE
    obtain ⟨m,hm,hmin,hmr,hres,hs⟩ :=
      h.middle_core hez hE hA hr hAB' hac hx f ⟨ho,h8,hc⟩ hnd hz
    refine ⟨m,hm,hmin,hmr,?_,hres⟩
    intro hd3
    have h0 : cpart n ∣ j := by
      simpa using cpart_dvd_prod (k:=0) (by norm_num) (by omega) (show j ≤ n by omega) hg
    have hj3 := Hessian.unit_col w.row w.gcd (by omega) h0
      (show 3 ∣ w.N by rw [hN,hd3]; exact dvd_mul_right _ _)
    exact h.third_core hd3 hj3 hAB' hx f hz hmr hs
  intro z hez
  exact h.middle_root hez hA hr hAB' hac hx f ⟨ho,h8,hc⟩ hnd hz

end Erdos699I3
