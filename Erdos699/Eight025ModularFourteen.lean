module

public import Erdos699.Eight025ModularQuartic
import Mathlib.Tactic.Ring

/-!
# The reduced fourteen-column test at the origin

The origin fixes the constant coefficient. In the remaining columns,
order monomials by increasing total degree and then increasing degree
in Y. This is the order of the finite support enumeration.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Poly
open Modular025

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

variable {ρ : Type*} {p : ℕ} {P : Poly} {points : ρ → ℕ × ℕ}

def mono14 (X Y : ℤ) : Fin 14 → ℤ :=
  ![X,Y,X^2,X*Y,Y^2,X^3,X^2*Y,X*Y^2,Y^3,X^4,X^3*Y,X^2*Y^2,X*Y^3,Y^4]

def vector14 (P : Poly) : Fin 14 → ℤ :=
  ![P.d,P.y,P.c,P.x,P.u,P.b,P.w,P.s,P.q,P.a,P.v,P.r,P.p,P.k]

theorem val_vector14 (P : Poly) (X Y : ℤ) :
    P.val X Y-P.val 0 0 = ∑ i, P.vector14 i * mono14 X Y i := by
  simp [val,vector14,mono14,Fin.sum_univ_succ]
  ring

private theorem reduced (h0 : P.val 0 0 = 0)
    (hz : ∀ r, P.val (points r).1 (points r).2 = 0) (r : ρ) :
    ∑ i, P.vector14 i * mono14 (points r).1 (points r).2 i = 0 := by
  rw [← val_vector14,hz,h0,sub_zero]

/-- Full rank of the fourteen nonconstant columns suffices when the
origin is already a prescribed zero. -/
theorem no_vanishing14 (hp : 1 < p)
    (hA : Full p (fun r => mono14 (points r).1 (points r).2))
    (hk : P.k ≠ 0) (h0 : P.val 0 0 = 0)
    (hz : ∀ r, P.val (points r).1 (points r).2 = 0) : False :=
  hk (zero_of_full hp hA (x:=P.vector14) (reduced (points:=points) h0 hz) 13)

/-- When full rank fails, an exact row combination can still rule out
a nonzero coefficient of Y⁴, the final column. -/
theorem no_vanishing14_of_weights [Fintype ρ] {w : ρ → ℤ}
    (hc : isolates (fun r => mono14 (points r).1 (points r).2) w 13 = true)
    (hk : P.k ≠ 0) (h0 : P.val 0 0 = 0)
    (hz : ∀ r, P.val (points r).1 (points r).2 = 0) : False :=
  hk (zero_of_isolates hc (x:=P.vector14) (reduced (points:=points) h0 hz))

end Erdos699.Peaks.Eight.Quartic025.Poly
