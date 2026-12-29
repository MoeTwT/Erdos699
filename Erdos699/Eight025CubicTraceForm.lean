module

public import Erdos699.Eight025CubicTest
import all Erdos699.Eight025CubicTest
import Mathlib.Tactic.Ring

/-!
# The cubic determined by three complete rows and the origin

The elimination expression test is itself a cubic. Its last prescribed
root is exactly the condition that the three root sums be affine.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

set_option Elab.async false
set_option maxHeartbeats 5000000

variable {t u v w : ℕ} {A B C : Tri} {e f : ℕ}

def trCoeff (t u v : ℤ) (A B C : Tri) : Coeff :=
  let i : ℤ := C.a
  let j : ℤ := C.b
  let h := H t u A B
  let d := D t u
  ⟨d v*(j-i)*v*d 0, -(d v*(j-i)*v*h 0 0),
    d v*(j-i)*h 0 0 - d 0*(j*h v i-i*h v j), -(d 0*v*(h v j-h v i))⟩

theorem tr_eq (t u v : ℤ) (A B C : Tri) (X Y : ℤ) :
    test t u v A B C X Y = eval t u A B (trCoeff t u v A B C) X Y := by
  unfold test eval trCoeff
  dsimp only
  ring

theorem tr_zero (t u v : ℤ) (A B C : Tri) : test t u v A B C 0 0 = 0 := by
  unfold test
  dsimp only
  ring

theorem tr_t (x : ℕ) (hx : x ∈ ({A.a,A.b,A.c} : Finset ℕ)) :
    test t u v A B C t x = 0 := by simp [test,D,H,Tri.root x hx]

theorem tr_u (x : ℕ) (hx : x ∈ ({B.a,B.b,B.c} : Finset ℕ)) :
    test t u v A B C u x = 0 := by simp [test,D,H,Tri.root x hx]

theorem tr_a : test t u v A B C v C.a = 0 := by
  unfold test
  dsimp only
  ring

theorem tr_b : test t u v A B C v C.b = 0 := by
  unfold test
  dsimp only
  ring

theorem tr_c (ht : trace t u v A B C = 0) : test t u v A B C v C.c = 0 := by
  let Δ : ℤ := ((C.b:ℤ)-C.a)*(C.c-C.a)*(C.c-C.b)
  have eq : test t u v A B C v C.c = D t u v*v*D t u 0 * (Δ * trace t u v A B C) := by
    calc
      _ = D t u v*v*D t u 0 *
          ((u-(v:ℤ))*(((C.b:ℤ)-C.a)*A.P C.c - ((C.c:ℤ)-C.a)*A.P C.b +
              ((C.c:ℤ)-C.b)*A.P C.a) +
           ((v:ℤ)-t)*(((C.b:ℤ)-C.a)*B.P C.c - ((C.c:ℤ)-C.a)*B.P C.b +
              ((C.c:ℤ)-C.b)*B.P C.a)) := by unfold test H; dsimp only; ring
      _ = _ := by rw [diff2 A C,diff2 B C]; unfold trace Δ; ring
  rw [eq,ht,mul_zero,mul_zero]

theorem tr_leading (ho : ordering t u v w) (hc : C.good v) :
    (trCoeff t u v A B C).K ≠ 0 := by
  unfold ordering at ho
  unfold Tri.good at hc
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by omega : (v:ℤ)-t ≠ 0) (by omega : (v:ℤ)-u ≠ 0))
    (by omega : (C.b:ℤ)-C.a ≠ 0)) (by omega : (v:ℤ) ≠ 0))
    (mul_ne_zero (by omega : (0:ℤ)-t ≠ 0) (by omega : (0:ℤ)-u ≠ 0))

private def delta (p q : Coeff) (X Y : ℤ) : ℤ :=
  p.K*(q.L+q.M*X+q.R*Y) - q.K*(p.L+p.M*X+p.R*Y)

private theorem identity (a b : ℤ) (p q : Coeff) (X Y : ℤ) :
    p.K*eval a b A B q X Y - q.K*eval a b A B p X Y =
      D a b X * delta p q X Y := by
  unfold eval delta
  ring

private theorem matching {a b X Y : ℤ} {p q : Coeff}
    (ha : X ≠ a) (hb : X ≠ b)
    (hp : eval a b A B p X Y = 0) (hq : eval a b A B q X Y = 0) :
    delta p q X Y = 0 := by
  have h := identity (A:=A) (B:=B) a b p q X Y
  rw [hp,hq,mul_zero,mul_zero,sub_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))

/-- The two roots on the fourth row identify the new cubic with the
previously constructed one, up to a nonzero scalar. -/
theorem tr_transfer {X Y : ℤ} (ho : ordering t u v w) (hc : C.good v)
    (hef : e < f) (he0 : test t u v A B C w e = 0) (hf0 : test t u v A B C w f = 0)
    (hp : test t u v A B C X Y = 0) :
    F t u v w A B e f C.a X Y = 0 := by
  let p := trCoeff t u v A B C
  let q := coeff t u v w A B e f C.a
  have hk : p.K ≠ 0 := tr_leading ho hc
  have h0 : test t u v A B C v C.a = 0 := tr_a
  rw [tr_eq] at he0 hf0 hp h0
  unfold ordering at ho
  have hwt : (w:ℤ) ≠ t := by omega
  have hwu : (w:ℤ) ≠ u := by omega
  have hvt : (v:ℤ) ≠ t := by omega
  have hvu : (v:ℤ) ≠ u := by omega
  have he : delta p q w e = 0 := matching hwt hwu he0 root_e
  have hf : delta p q w f = 0 := matching hwt hwu hf0 root_f
  have hg : delta p q v C.a = 0 := matching hvt hvu h0 root_g
  have heq : ((f:ℤ)-e)*(v-w)*delta p q X Y =
      ((v-X)*(f-e) - ((v-w)*(Y-e)-(X-w)*(C.a-e)))*delta p q w e +
      ((v-w)*(Y-e)-(X-w)*(C.a-e))*delta p q w f +
      ((f:ℤ)-e)*(X-w)*delta p q v C.a := by
    unfold delta
    ring
  rw [he,hf,hg,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at heq
  have hδ := (mul_eq_zero.mp heq).resolve_left
    (mul_ne_zero (by omega : (f:ℤ)-e ≠ 0) (by omega : (v:ℤ)-w ≠ 0))
  have h := identity (A:=A) (B:=B) t u p q X Y
  change eval t u A B p X Y = 0 at hp
  rw [hp,hδ,mul_zero,mul_zero,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hk

end Erdos699.Peaks.Eight.Cubic025
