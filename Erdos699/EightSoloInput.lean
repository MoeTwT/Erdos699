module

public import Erdos699.Eight025ModularQuartic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Bounding the coefficients of a translated quartic

Apply the one-variable estimate first to each vertical line, then
to the five resulting coefficient polynomials. Only values on a
five by five square are needed.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Poly

set_option Elab.async false
set_option maxHeartbeats 2800000

private theorem univariate {a b c d e : ℤ} {B : ℕ}
    (h : ∀ x : ℕ, x ≤ 4 →
      (a*(x:ℤ)^4+b*(x:ℤ)^3+c*(x:ℤ)^2+d*x+e).natAbs ≤ B) :
    a.natAbs ≤ 16*B ∧ b.natAbs ≤ 16*B ∧ c.natAbs ≤ 16*B ∧
    d.natAbs ≤ 16*B ∧ e.natAbs ≤ 16*B := by
  have bounds (x : ℕ) (hx : x ≤ 4) :
      -(B:ℤ) ≤ a*(x:ℤ)^4+b*(x:ℤ)^3+c*(x:ℤ)^2+d*x+e ∧
      a*(x:ℤ)^4+b*(x:ℤ)^3+c*(x:ℤ)^2+d*x+e ≤ B := by
    have := h x hx
    omega
  have h0 := bounds 0 (by decide)
  have h1 := bounds 1 (by decide)
  have h2 := bounds 2 (by decide)
  have h3 := bounds 3 (by decide)
  have h4 := bounds 4 (by decide)
  ring_nf at h0 h1 h2 h3 h4
  omega

theorem vector_bound (P : Poly)
    (h : ∀ x : ℕ, x ≤ 4 → ∀ y : ℕ, y ≤ 4 → (P.val x y).natAbs ≤ 2^145)
    (i : Fin 15) : (P.vector i).natAbs ≤ 2^200 := by
  unfold val at h
  have row (x : ℕ) (hx : x ≤ 4) := univariate (h x hx)
  have hk := (row 0 (by decide)).1
  obtain ⟨_,_,_,hp,hq⟩ := univariate (a:=0) (b:=0) (c:=0) (d:=P.p) (e:=P.q)
    (B:=16*2^145) (fun x hx => by simpa only [zero_mul,zero_add] using (row x hx).2.1)
  obtain ⟨_,_,hr,hs,hu⟩ := univariate (a:=0) (b:=0) (c:=P.r) (d:=P.s) (e:=P.u)
    (B:=16*2^145) (fun x hx => by simpa only [zero_mul,zero_add] using (row x hx).2.2.1)
  obtain ⟨_,hv,hw,hx,hy⟩ := univariate (a:=0) (b:=P.v) (c:=P.w) (d:=P.x) (e:=P.y)
    (B:=16*2^145) (fun x hx => by simpa only [zero_mul,zero_add] using (row x hx).2.2.2.1)
  obtain ⟨ha,hb,hc,hd,he⟩ := univariate (fun x hx => (row x hx).2.2.2.2)
  have hk' := hk.trans (by decide : 16*2^145 ≤ 16*(16*2^145))
  refine le_trans ?_ (by decide : 16*(16*2^145) ≤ 2^200)
  fin_cases i
  · exact hk'
  · exact hp
  · exact hq
  · exact hr
  · exact hs
  · exact hu
  · exact hv
  · exact hw
  · exact hx
  · exact hy
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

end Erdos699.Peaks.Eight.Quartic025.Poly
