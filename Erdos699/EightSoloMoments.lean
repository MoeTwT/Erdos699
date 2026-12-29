module

public import Erdos699.EightSoloTest
public import Erdos699.Eight025SmallQuarticTools
import all Erdos699.Eight025SmallQuarticTools
import Mathlib.Tactic.Ring

/-!
# First and second elementary sums of the roots of a split quartic

The coefficient of Y³ is affine in the offset and that of Y² is
quadratic. Both consequences use exact identities over the integers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Quartic025

set_option Elab.async false
set_option maxHeartbeats 2000000

def SectionAt (P : Poly) (t : ℕ) (R : Roots) : Prop :=
  ∀ y : ℤ, P.val t y = P.k * R.eval y

def alongY (P : Poly) (X Y : ℤ) :=
  4*P.k*Y^3 + 3*(P.p*X+P.q)*Y^2 + 2*(P.r*X^2+P.s*X+P.u)*Y +
    (P.v*X^3+P.w*X^2+P.x*X+P.y)

variable {P : Poly} {R A B C D : Roots} {t : ℕ}

private theorem coefficients (h : SectionAt P t R) :
    P.p*t+P.q = -P.k*R.total ∧ P.r*(t:ℤ)^2+P.s*t+P.u = P.k*R.pair ∧
    P.v*(t:ℤ)^3+P.w*(t:ℤ)^2+P.x*t+P.y =
      -P.k*((R.a:ℤ)*R.b*R.c + R.a*R.b*R.d + R.a*R.c*R.d + R.b*R.c*R.d) := by
  let L := P.p*t+P.q + P.k*R.total
  let M := P.r*(t:ℤ)^2+P.s*t+P.u - P.k*R.pair
  let N := P.v*(t:ℤ)^3+P.w*(t:ℤ)^2+P.x*t+P.y +
    P.k*((R.a:ℤ)*R.b*R.c + R.a*R.b*R.d + R.a*R.c*R.d + R.b*R.c*R.d)
  let Z := P.val t 0 - P.k*R.eval 0
  have H (Y : ℤ) : 0*Y^4+L*Y^3+M*Y^2+N*Y+Z = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr (h Y))
    unfold L M N Z Roots.total Roots.pair Poly.val Roots.eval
    simp only [Nat.cast_add,Nat.cast_mul]
    ring
  obtain ⟨_,hl,hm,hn,_⟩ := Poly.recover H
  rw [neg_mul,neg_mul]
  exact ⟨eq_neg_of_add_eq_zero_left hl,sub_eq_zero.mp hm,eq_neg_of_add_eq_zero_left hn⟩

theorem SectionAt.dy (h : SectionAt P t R) (Y : ℤ) :
    alongY P t Y = P.k*R.dy Y := by
  obtain ⟨hl,hm,hn⟩ := coefficients h
  rw [alongY,hl,hm,hn]
  simp only [Roots.total,Roots.pair,Roots.dy,Nat.cast_add,Nat.cast_mul]
  ring

theorem root_moments (hk : P.k ≠ 0) (ha : SectionAt P 3 A) (hb : SectionAt P 4 B)
    (hc : SectionAt P 6 C) (hd : SectionAt P 7 D) :
    C.total+2*A.total = 3*B.total ∧ D.total+3*A.total = 4*B.total ∧
    D.pair+2*B.pair = A.pair+2*C.pair := by
  obtain ⟨la,ma,_⟩ := coefficients ha
  obtain ⟨lb,mb,_⟩ := coefficients hb
  obtain ⟨lc,mc,_⟩ := coefficients hc
  obtain ⟨ld,md,_⟩ := coefficients hd
  have row (x y : ℕ) (h : -P.k*(x:ℤ) = -P.k*(y:ℤ)) : x = y :=
    Int.ofNat_inj.mp (mul_left_cancel₀ (neg_ne_zero.mpr hk) h)
  refine ⟨row _ _ ?_,row _ _ ?_,?_⟩
  · simp only [Nat.cast_add,Nat.cast_mul,mul_add,mul_left_comm (-P.k) (↑(2:ℕ)),
      mul_left_comm (-P.k) (↑(3:ℕ))]
    rw [← la,← lb,← lc]
    ring
  · simp only [Nat.cast_add,Nat.cast_mul,mul_add,mul_left_comm (-P.k) (↑(3:ℕ)),
      mul_left_comm (-P.k) (↑(4:ℕ))]
    rw [← la,← lb,← ld]
    ring
  apply Int.ofNat_inj.mp
  apply mul_left_cancel₀ hk
  simp only [Nat.cast_add,Nat.cast_mul,mul_add,mul_left_comm P.k (↑(2:ℕ))]
  rw [← ma,← mb,← mc,← md]
  ring

end Erdos699.Peaks.Eight.Solo
