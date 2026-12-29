module

public import Erdos699.Eight025SmallCubic
public import Erdos699.Eight025CubicRoots
import Mathlib.Tactic.Ring

/-!
# Uniqueness for the nine prescribed points

When the coefficient of Y³ vanishes, three roots on a row kill the entire
row. Removing the two row factors leaves an affine form. Its values at
the three remaining, noncollinear points determine it everywhere.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025.SmallPoly

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {P : SmallPoly} {t u v w e f g : ℕ} {A B : Tri}

private theorem quadratic (p q r a b c Y : ℤ) :
    (a-b)*(a-c)*(b-c) * (p*Y^2+q*Y+r) =
      (b-c)*(Y-b)*(Y-c)*(p*a^2+q*a+r) -
      (a-c)*(Y-a)*(Y-c)*(p*b^2+q*b+r) +
      (a-b)*(Y-a)*(Y-b)*(p*c^2+q*c+r) := by ring

private theorem row_zero (ha : A.good t)
    (ht : ∀ i ∈ ({A.a,A.b,A.c} : Finset ℕ), P.val t i = 0)
    (hk : P.k = 0) (Y : ℤ) : P.val t Y = 0 := by
  have h₁ := ht A.a (by simp)
  have h₂ := ht A.b (by simp)
  have h₃ := ht A.c (by simp)
  have h : ((A.a:ℤ)-A.b)*(A.a-A.c)*(A.b-A.c) * P.val t Y =
      ((A.b:ℤ)-A.c)*(Y-A.b)*(Y-A.c)*P.val t A.a -
      ((A.a:ℤ)-A.c)*(Y-A.a)*(Y-A.c)*P.val t A.b +
      ((A.a:ℤ)-A.b)*(Y-A.a)*(Y-A.b)*P.val t A.c := by
    simp only [val,hk,zero_mul,zero_add]
    exact quadratic _ _ _ _ _ _ _
  rw [h₁,h₂,h₃,mul_zero,mul_zero,mul_zero,sub_zero,add_zero] at h
  unfold Tri.good at ha
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero
    (by omega : (A.a:ℤ)-A.b ≠ 0) (by omega : (A.a:ℤ)-A.c ≠ 0))
    (by omega : (A.b:ℤ)-A.c ≠ 0))

private def affine (P : SmallPoly) (t u X Y : ℤ) : ℤ :=
  P.r*Y + P.v*(X+t+u) + P.w

private theorem factor_rows (htu : (u:ℤ)-t ≠ 0)
    (ht : ∀ Y : ℤ, P.val t Y = 0) (hu : ∀ Y : ℤ, P.val u Y = 0)
    (X Y : ℤ) : P.val X Y = D t u X * P.affine t u X Y := by
  apply mul_left_cancel₀ htu
  have h : ((u:ℤ)-t)*P.val X Y - (((u:ℤ)-X)*P.val t Y + (X-t)*P.val u Y) =
      ((u:ℤ)-t)*(D t u X * P.affine t u X Y) := by
    unfold val D affine
    ring
  rw [ht,hu,mul_zero,mul_zero,add_zero,sub_zero] at h
  exact h

/-- An integral cubic through all nine prescribed points with zero Y³
coefficient vanishes identically. -/
theorem zero_of_nine (ho : ordering t u v w) (ha : A.good t) (hb : B.good u)
    (hef : e < f) (ht : ∀ i ∈ ({A.a,A.b,A.c} : Finset ℕ), P.val t i = 0)
    (hu : ∀ i ∈ ({B.a,B.b,B.c} : Finset ℕ), P.val u i = 0)
    (he : P.val w e = 0) (hf : P.val w f = 0) (hg : P.val v g = 0)
    (hk : P.k = 0) (X Y : ℤ) : P.val X Y = 0 := by
  unfold ordering at ho
  have htu : (u:ℤ)-t ≠ 0 := by omega
  have hDw : D t u w ≠ 0 := mul_ne_zero (by omega : (w:ℤ)-t ≠ 0) (by omega : (w:ℤ)-u ≠ 0)
  have hDv : D t u v ≠ 0 := mul_ne_zero (by omega : (v:ℤ)-t ≠ 0) (by omega : (v:ℤ)-u ≠ 0)
  have h := factor_rows htu (row_zero ha ht hk) (row_zero hb hu hk)
  rw [h] at he hf hg ⊢
  have he' := (mul_eq_zero.mp he).resolve_left hDw
  have hf' := (mul_eq_zero.mp hf).resolve_left hDw
  have hg' := (mul_eq_zero.mp hg).resolve_left hDv
  have eq : ((f:ℤ)-e)*(v-w)*P.affine t u X Y =
      ((v-X)*(f-e) - ((v-w)*(Y-e)-(X-w)*(g-e)))*P.affine t u w e +
      ((v-w)*(Y-e)-(X-w)*(g-e))*P.affine t u w f +
      ((f:ℤ)-e)*(X-w)*P.affine t u v g := by
    unfold affine
    ring
  rw [he',hf',hg',mul_zero,mul_zero,mul_zero,add_zero,add_zero] at eq
  have hzero := (mul_eq_zero.mp eq).resolve_left
    (mul_ne_zero (by omega : (f:ℤ)-e ≠ 0) (by omega : (v:ℤ)-w ≠ 0))
  rw [hzero,mul_zero]

/- Expand the standard interpolant in the ten monomials of a cubic. -/
private def ofEval (t u : ℤ) (A B : Tri) (c : Coeff) : SmallPoly :=
  let S (T : Tri) : ℤ := (T.a:ℤ)+T.b+T.c
  let U (T : Tri) : ℤ := (T.a:ℤ)*T.b+(T.a:ℤ)*T.c+(T.b:ℤ)*T.c
  let V (T : Tri) : ℤ := (T.a:ℤ)*T.b*T.c
  ⟨c.K*(u-t),
   c.K*(S A-S B), c.K*(t*S B-u*S A),
   c.R, c.K*(U B-U A)-(t+u)*c.R, c.K*(u*U A-t*U B)+t*u*c.R,
   c.M, c.L-(t+u)*c.M, c.K*(V A-V B)+t*u*c.M-(t+u)*c.L,
   c.K*(t*V B-u*V A)+t*u*c.L⟩

private theorem ofEval_val (t u : ℤ) (A B : Tri) (c : Coeff) (X Y : ℤ) :
    (ofEval t u A B c).val X Y = eval t u A B c X Y := by
  unfold val ofEval eval H D Tri.P
  dsimp only
  ring

private def cancel (P Q : SmallPoly) : SmallPoly :=
  ⟨0, P.k*Q.p-Q.k*P.p, P.k*Q.q-Q.k*P.q, P.k*Q.r-Q.k*P.r,
   P.k*Q.s-Q.k*P.s, P.k*Q.u-Q.k*P.u, P.k*Q.v-Q.k*P.v,
   P.k*Q.w-Q.k*P.w, P.k*Q.x-Q.k*P.x, P.k*Q.y-Q.k*P.y⟩

private theorem cancel_val (P Q : SmallPoly) (X Y : ℤ) :
    (cancel P Q).val X Y = P.k*Q.val X Y - Q.k*P.val X Y := by
  unfold val cancel
  dsimp only
  ring

/-- Every zero of a nonzero cubic through the prescribed points is a
zero of the explicit interpolant. No bounds on the test point are needed. -/
theorem transfer (ho : ordering t u v w) (ha : A.good t) (hb : B.good u)
    (hef : e < f) (ht : ∀ i ∈ ({A.a,A.b,A.c} : Finset ℕ), P.val t i = 0)
    (hu : ∀ i ∈ ({B.a,B.b,B.c} : Finset ℕ), P.val u i = 0)
    (he : P.val w e = 0) (hf : P.val w f = 0) (hg : P.val v g = 0)
    (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) {X Y : ℤ} (hz : P.val X Y = 0) :
    F t u v w A B e f g X Y = 0 := by
  have hk : P.k ≠ 0 := by
    intro h
    obtain ⟨x,y,hxy⟩ := hne
    exact hxy (zero_of_nine ho ha hb hef ht hu he hf hg h x y)
  let Q := ofEval t u A B (coeff t u v w A B e f g)
  have cross (x y : ℤ) : (cancel P Q).val x y =
      P.k*F t u v w A B e f g x y - Q.k*P.val x y := by
    rw [cancel_val, show Q.val x y = F t u v w A B e f g x y from ofEval_val ..]
  have hc : (cancel P Q).val X Y = 0 := by
    refine zero_of_nine (g:=g) ho ha hb hef ?_ ?_ ?_ ?_ ?_ rfl X Y
    · intro i hi
      rw [cross, ht i hi, roots_t i hi, mul_zero, mul_zero, sub_zero]
    · intro i hi
      rw [cross, hu i hi, roots_u i hi, mul_zero, mul_zero, sub_zero]
    · rw [cross,he,root_e,mul_zero,mul_zero,sub_zero]
    · rw [cross,hf,root_f,mul_zero,mul_zero,sub_zero]
    · rw [cross,hg,root_g,mul_zero,mul_zero,sub_zero]
  rw [cross,hz,mul_zero,sub_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left hk

end Erdos699.Peaks.Eight.Cubic025.SmallPoly
