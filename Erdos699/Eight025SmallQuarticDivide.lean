module

public import Erdos699.Eight025SmallQuartic
import Mathlib.Tactic.Ring

/-!
# Dividing an integral quartic by a line

Synthetic division in Y produces an integral cubic quotient. The remainder
has degree at most four in X, so five distinct abscissae suffice to kill it.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

set_option Elab.async false
set_option maxHeartbeats 3000000

/-- The third forward difference at X = 0 detects the coefficient of Y³. -/
theorem Cubic025.SmallPoly.exists_ne_zero {Q : Cubic025.SmallPoly} (hk : Q.k ≠ 0) :
    ∃ X Y : ℤ, Q.val X Y ≠ 0 := by
  by_contra h
  have hz (Y : ℤ) : Q.val 0 Y = 0 := by
    by_contra hy
    exact h ⟨0,Y,hy⟩
  have he : Q.val 0 3 - 3*Q.val 0 2 + 3*Q.val 0 1 - Q.val 0 0 = 6*Q.k := by
    unfold Cubic025.SmallPoly.val
    ring
  rw [hz,hz,hz,hz] at he
  omega

namespace Quartic025.Poly
open Cubic025

/- One divided difference removes one root and lowers the degree by one. -/
private def determined (n : ℕ) (F : ℤ → ℤ) : Prop :=
  ∀ (S : Finset ℕ), n < S.card → (∀ t ∈ S, F t = 0) → ∀ X : ℤ, F X = 0

private theorem step {n : ℕ} {F : ℤ → ℤ} (Q : ℤ → ℤ → ℤ)
    (he : ∀ t X : ℤ, F X-F t = (X-t)*Q t X)
    (hq : ∀ t : ℤ, determined n (Q t)) : determined (n+1) F := by
  intro S hS h X
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hs : n < (S.erase t).card := by
    rw [Finset.card_erase_of_mem ht]
    omega
  have hz : ∀ i ∈ S.erase t, Q t i = 0 := by
    intro i hi
    obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
    have hi0 := he t i
    rw [h i hi',h t ht,sub_zero] at hi0
    exact (mul_eq_zero.mp hi0.symm).resolve_left (by omega)
  have hX := he t X
  rw [h t ht,hq t (S.erase t) hs hz X,mul_zero,sub_zero] at hX
  exact hX

private theorem constant (a : ℤ) : determined 0 (fun _ => a) := by
  intro S hS h _
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hS
  exact h t ht

private theorem linear (a b : ℤ) : determined 1 (fun X => a*X+b) := by
  refine step (fun _ _ => a) ?_ (fun _ => constant a)
  intro t X
  ring

private theorem quadratic (a b c : ℤ) : determined 2 (fun X => a*X^2+b*X+c) := by
  refine step (fun t X => a*X+(a*t+b)) ?_ (fun _ => linear _ _)
  intro t X
  ring

private theorem cubic (a b c d : ℤ) :
    determined 3 (fun X => a*X^3+b*X^2+c*X+d) := by
  refine step (fun t X => a*X^2+(a*t+b)*X+((a*t+b)*t+c)) ?_ (fun _ => quadratic _ _ _)
  intro t X
  ring

private theorem quartic (a b c d e : ℤ) :
    determined 4 (fun X => a*X^4+b*X^3+c*X^2+d*X+e) := by
  refine step (fun t X => a*X^3+(a*t+b)*X^2+((a*t+b)*t+c)*X+(((a*t+b)*t+c)*t+d))
    ?_ (fun _ => cubic _ _ _ _)
  intro t X
  ring

/-- Synthetic division by Y − (cX + d). The quotient makes sense even
when the line is not a component. -/
def quotient (P : Poly) (c d : ℤ) : SmallPoly :=
  let p := P.p+P.k*c
  let q := P.q+P.k*d
  let r := P.r+p*c
  let s := P.s+p*d+q*c
  let u := P.u+q*d
  ⟨P.k,p,q,r,s,u,P.v+r*c,P.w+r*d+s*c,P.x+s*d+u*c,P.y+u*d⟩

private def rem (P : Poly) (c d X : ℤ) : ℤ :=
  let Q := P.quotient c d
  (P.a+Q.v*c)*X^4 + (P.b+Q.v*d+Q.w*c)*X^3 + (P.c+Q.w*d+Q.x*c)*X^2 +
    (P.d+Q.x*d+Q.y*c)*X + (P.e+Q.y*d)

private theorem division (P : Poly) (c d X Y : ℤ) :
    P.val X Y = (Y-(c*X+d))*(P.quotient c d).val X Y + P.rem c d X := by
  unfold val SmallPoly.val rem quotient
  dsimp only
  ring

/-- Five distinct points of the line force it to divide the quartic.
The coefficient of the highest power of Y is preserved. -/
theorem divide_of_five {P : Poly} {c d : ℤ} {S : Finset ℕ} (hS : 4 < S.card)
    (h : ∀ t ∈ S, P.val t (c*t+d) = 0) :
    ∃ Q : SmallPoly, Q.k = P.k ∧ ∀ X Y : ℤ, P.val X Y = (Y-(c*X+d))*Q.val X Y := by
  have hr : ∀ t ∈ S, P.rem c d t = 0 := by
    intro t ht
    have he := h t ht
    rw [division,sub_self,zero_mul,zero_add] at he
    exact he
  have hd : determined 4 (P.rem c d) := quartic _ _ _ _ _
  refine ⟨P.quotient c d,rfl,?_⟩
  intro X Y
  rw [division,hd S hS hr X,add_zero]

end Quartic025.Poly
end Erdos699.Peaks.Eight
