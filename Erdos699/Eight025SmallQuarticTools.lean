module

public import Erdos699.Eight025SmallQuartic
import Mathlib.Tactic.Ring

/-!
# Translation, detection and vertical factors of quartics

Translation carries an auxiliary polynomial on the centred grid back to
the original points. Evaluation on five consecutive integers detects the
coefficients in either variable. When the Y⁴ coefficient is zero, four
zeros on a vertical line suffice for division by its linear equation.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Poly
open Cubic025

set_option Elab.async false
set_option maxHeartbeats 3000000

/-- First translate the X coefficients, then apply the binomial expansion
in Y. The top homogeneous part is unchanged. -/
def shift (P : Poly) : Poly :=
  let q := P.q-3*P.p
  let s := P.s-6*P.r
  let u := P.u-3*P.s+9*P.r
  let w := P.w-9*P.v
  let x := P.x-6*P.w+27*P.v
  let y := P.y-3*P.x+9*P.w-27*P.v
  let b := P.b-12*P.a
  let c := P.c-9*P.b+54*P.a
  let d := P.d-6*P.c+27*P.b-108*P.a
  let e := P.e-3*P.d+9*P.c-27*P.b+81*P.a
  ⟨P.k, P.p, q-12*P.k, P.r, s-9*P.p, u-9*q+54*P.k,
   P.v, w-6*P.r, x-6*s+27*P.p, y-6*u+27*q-108*P.k,
   P.a, b-3*P.v, c-3*w+9*P.r, d-3*x+9*s-27*P.p, e-3*y+9*u-27*q+81*P.k⟩

theorem shift_val (P : Poly) (X Y : ℤ) : P.shift.val X Y = P.val (X-3) (Y-3) := by
  unfold val shift
  dsimp only
  ring

/-- The coefficients of a univariate quartic are determined by the
values at −2, −1, 0, 1, 2. -/
private theorem recover {a b c d e : ℤ} (h : ∀ X : ℤ, a*X^4+b*X^3+c*X^2+d*X+e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have hm2 := h (-2)
  have hm1 := h (-1)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  ring_nf at hm2 hm1 h0 h1 h2
  omega

/-- A nonzero coefficient vector has a nonzero evaluation over the integers. -/
theorem exists_ne_zero {P : Poly} (hne : P ≠ ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩) :
    ∃ X Y : ℤ, P.val X Y ≠ 0 := by
  by_contra h
  have hz (X Y : ℤ) : P.val X Y = 0 := by
    by_contra hxy
    exact h ⟨X,Y,hxy⟩
  unfold val at hz
  have row (X : ℤ) := recover (hz X)
  have hk := (row 0).1
  obtain ⟨_,_,_,hp,hq⟩ := recover (a:=0) (b:=0) (c:=0) (d:=P.p) (e:=P.q)
    (fun X => by simpa only [zero_mul,zero_add] using (row X).2.1)
  obtain ⟨_,_,hr,hs,hu⟩ := recover (a:=0) (b:=0) (c:=P.r) (d:=P.s) (e:=P.u)
    (fun X => by simpa only [zero_mul,zero_add] using (row X).2.2.1)
  obtain ⟨_,hv,hw,hx,hy⟩ := recover (a:=0) (b:=P.v) (c:=P.w) (d:=P.x) (e:=P.y)
    (fun X => by simpa only [zero_mul,zero_add] using (row X).2.2.2.1)
  obtain ⟨ha,hb,hc,hd,he⟩ := recover (fun X => (row X).2.2.2.2)
  apply hne
  calc
    P = ⟨P.k,P.p,P.q,P.r,P.s,P.u,P.v,P.w,P.x,P.y,P.a,P.b,P.c,P.d,P.e⟩ := rfl
    _ = _ := by rw [hk,hp,hq,hr,hs,hu,hv,hw,hx,hy,ha,hb,hc,hd,he]

/- Factoring out one root preserves all the other roots. -/
private theorem drop_root {n : ℕ} {S : Finset ℕ} {F : ℤ → ℤ}
    (hS : n+1 < S.card) (h : ∀ i ∈ S, F i = 0)
    (G : ℤ → ℤ → ℤ) (he : ∀ t Y : ℤ, F Y-F t = (Y-t)*G t Y) :
    ∃ (T : Finset ℕ) (t : ℤ), n < T.card ∧ (∀ i ∈ T, G t i = 0) ∧
      ∀ Y : ℤ, F Y = (Y-t)*G t Y := by
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  refine ⟨S.erase t,t,?_,?_,?_⟩
  · rw [Finset.card_erase_of_mem ht]
    omega
  · intro i hi
    obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
    have hi0 := he t i
    rw [h i hi',h t ht,sub_zero] at hi0
    exact (mul_eq_zero.mp hi0.symm).resolve_left (by omega)
  · intro Y
    have hY := he t Y
    rw [h t ht,sub_zero] at hY
    exact hY

private theorem four_roots {S : Finset ℕ} {a b c d : ℤ} (hS : 3 < S.card)
    (h : ∀ i ∈ S, a*(i:ℤ)^3+b*(i:ℤ)^2+c*i+d = 0) (Y : ℤ) :
    a*Y^3+b*Y^2+c*Y+d = 0 := by
  obtain ⟨S₁,t₁,hs₁,h₁,e₁⟩ := drop_root (F:=fun X => a*X^3+b*X^2+c*X+d)
    hS h (fun t X => a*X^2+(a*t+b)*X+((a*t+b)*t+c)) (by intros; ring)
  obtain ⟨S₂,t₂,hs₂,h₂,e₂⟩ := drop_root (F:=fun X => a*X^2+(a*t₁+b)*X+((a*t₁+b)*t₁+c))
    hs₁ h₁ (fun t X => a*X+(a*t+(a*t₁+b))) (by intros; ring)
  obtain ⟨S₃,t₃,hs₃,h₃,e₃⟩ := drop_root (F:=fun X => a*X+(a*t₂+(a*t₁+b)))
    hs₂ h₂ (fun _ _ => a) (by intros; ring)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hs₃
  have ha : a = 0 := h₃ i hi
  rw [e₁,e₂,e₃,ha,mul_zero,mul_zero,mul_zero]

/-- Synthetic division in X. The remainder is exactly the value on the row. -/
private def rowQuot (P : Poly) (t : ℤ) : SmallPoly :=
  ⟨P.p, P.r, P.r*t+P.s, P.v, P.v*t+P.w, (P.v*t+P.w)*t+P.x,
   P.a, P.a*t+P.b, (P.a*t+P.b)*t+P.c, ((P.a*t+P.b)*t+P.c)*t+P.d⟩

private theorem row_identity (P : Poly) (t X Y : ℤ) :
    P.val X Y-P.val t Y = (X-t)*(P.rowQuot t).val X Y := by
  unfold val SmallPoly.val rowQuot
  dsimp only
  ring

/-- When Y has degree at most three, four distinct roots on the row
force its equation to divide P. The quotient of a nonzero P is nonzero. -/
theorem divide_row {P : Poly} {t : ℕ} {S : Finset ℕ}
    (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) (hk : P.k = 0) (hS : 3 < S.card)
    (h : ∀ s ∈ S, P.val t s = 0) :
    ∃ Q : SmallPoly, (∃ X Y : ℤ, Q.val X Y ≠ 0) ∧
      ∀ X Y : ℤ, P.val X Y = (X-t)*Q.val X Y := by
  have hz (Y : ℤ) : P.val t Y = 0 := by
    simp only [val,hk,zero_mul,zero_add] at h ⊢
    exact four_roots hS h Y
  have eq (X Y : ℤ) : P.val X Y = (X-t)*(P.rowQuot t).val X Y := by
    simpa only [hz,sub_zero] using row_identity P t X Y
  refine ⟨P.rowQuot t,?_,eq⟩
  obtain ⟨X,Y,hxy⟩ := hne
  refine ⟨X,Y,?_⟩
  intro hq
  exact hxy (by rw [eq,hq,mul_zero])

end Erdos699.Peaks.Eight.Quartic025.Poly
