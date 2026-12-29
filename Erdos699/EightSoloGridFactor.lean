module

public import Erdos699.EightSoloRowWitness
public import Erdos699.EightSoloGridJetPoly
import Mathlib.Tactic.Ring

/-!
# Factoring a vertical quartic with repeated labels

Synthetic division at four ordered roots gives three quotients. A
coincident pair uses the first Taylor coefficient, and a coincident
triple uses the second. At least two distinct labels are needed.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Quartic025 JointForm.SoloGrid.Contact

set_option Elab.async false
set_option maxHeartbeats 2500000

private def val4 (K L M N D y : ℤ) := K*y^4+L*y^3+M*y^2+N*y+D
private def lin (K L M N y : ℤ) := 4*K*y^3+3*L*y^2+2*M*y+N
private def quad (K L M y : ℤ) := 6*K*y^2+3*L*y+M

private theorem synthetic {a b c d K L M N D : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (had : a < d)
    (ha : val4 K L M N D a = 0) (hb : val4 K L M N D b = 0)
    (hc : val4 K L M N D c = 0) (hd : val4 K L M N D d = 0)
    (hab' : a = b → lin K L M N a = 0) (hbc' : b = c → lin K L M N b = 0)
    (hcd' : c = d → lin K L M N c = 0)
    (hac' : a = c → quad K L M a = 0) (hbd' : b = d → quad K L M b = 0)
    (y : ℤ) :
    val4 K L M N D y = K*((y-a)*(y-b)*(y-c)*(y-d)) := by
  let A := L+a*K
  let B := M+a*A
  let C := A+b*K
  let q₁ := fun z => K*z^3+A*z^2+B*z+(N+a*B)
  let q₂ := fun z => K*z^2+C*z+(B+b*C)
  let q₃ := fun z => K*z+(C+c*K)
  have e₁ (z : ℤ) : val4 K L M N D z = (z-a)*q₁ z := by
    calc
      _ = (z-a)*q₁ z + val4 K L M N D a := by unfold val4 q₁ B A; ring
      _ = _ := by rw [ha,add_zero]
  have z₁ : q₁ b = 0 := by
    rcases hab.eq_or_lt with h|h
    · rw [← h]
      exact (show q₁ a = lin K L M N a by unfold lin q₁ B A; ring).trans (hab' h)
    rw [e₁] at hb
    exact (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr h.ne')
  have e₂ (z : ℤ) : q₁ z = (z-b)*q₂ z := by
    calc
      _ = (z-b)*q₂ z + q₁ b := by unfold q₁ q₂ C; ring
      _ = _ := by rw [z₁,add_zero]
  have l₂ : lin K L M N b = q₁ b+(b-a)*q₂ b := by
    unfold lin q₁ q₂ C B A
    ring
  have z₂ : q₂ c = 0 := by
    rcases hbc.eq_or_lt with h|h
    · rw [← h]
      rcases hab.eq_or_lt with e|e
      · have he := hac' (e.trans h)
        rw [← e]
        exact (show q₂ a = quad K L M a by unfold quad q₂ C B A; rw [← e]; ring).trans he
      rw [hbc' h,z₁,zero_add] at l₂
      exact (mul_eq_zero.mp l₂.symm).resolve_left (sub_ne_zero.mpr e.ne')
    rw [e₁,e₂] at hc
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (by omega))).resolve_left (by omega)
  have e₃ (z : ℤ) : q₂ z = (z-c)*q₃ z := by
    calc
      _ = (z-c)*q₃ z + q₂ c := by unfold q₂ q₃; ring
      _ = _ := by rw [z₂,add_zero]
  have l₃ : lin K L M N c = q₁ c+(c-a)*(q₂ c+(c-b)*q₃ c) := by
    unfold lin q₁ q₂ q₃ C B A
    ring
  have z₃ : q₃ d = 0 := by
    rcases hcd.eq_or_lt with h|h
    · rw [← h]
      rcases hbc.eq_or_lt with e|e
      · have he := hbd' (e.trans h)
        have hq : quad K L M c = q₂ c+(c-a)*q₃ c := by
          unfold quad q₂ q₃ C B A
          rw [e]
          ring
        rw [e] at he
        rw [he,z₂,zero_add] at hq
        exact (mul_eq_zero.mp hq.symm).resolve_left (by omega)
      rw [hcd' h,e₂,z₂,mul_zero,zero_add,zero_add] at l₃
      exact (mul_eq_zero.mp ((mul_eq_zero.mp l₃.symm).resolve_left (by omega))).resolve_left
        (by omega)
    rw [e₁,e₂,e₃] at hd
    have h1 := (mul_eq_zero.mp hd).resolve_left (by omega)
    have h2 := (mul_eq_zero.mp h1).resolve_left (by omega)
    exact (mul_eq_zero.mp h2).resolve_left (by omega)
  have e₄ : q₃ y = K*(y-d) := by
    calc
      _ = K*(y-d)+q₃ d := by unfold q₃; ring
      _ = _ := by rw [z₃,add_zero]
  rw [e₁,e₂,e₃,e₄]
  ring

theorem row_factor {P : Poly} {n j t : ℕ} {R : Roots}
    (hw : RowWitness P n j t R) (hne : R.a < R.d)
    (hz : ∀ s ∈ R.labels, P.val t s = 0) (y : ℤ) :
    P.val t y = P.k * R.eval y := by
  obtain ⟨hab,hbc,hcd,_,_,hab',hbc',hcd',hac',hbd'⟩ := hw
  let L := P.p*(t:ℤ)+P.q
  let M := P.r*(t:ℤ)^2+P.s*t+P.u
  let N := P.v*(t:ℤ)^3+P.w*(t:ℤ)^2+P.x*t+P.y
  let D := P.a*(t:ℤ)^4+P.b*(t:ℤ)^3+P.c*(t:ℤ)^2+P.d*t+P.e
  have h₁ (x : ℕ) (h : Singular P t x) : lin P.k L M N x = 0 := by
    rw [← h.2.2]
    unfold lin L M N JointForm.SoloGrid.Contact.translate
    dsimp only
    ring
  have h₂ (x : ℕ) (h : TriplePoint P t x) : quad P.k L M x = 0 := by
    rw [← h.2.2.2]
    unfold quad L M JointForm.SoloGrid.Contact.translate
    dsimp only
    ring
  exact synthetic (a:=R.a) (b:=R.b) (c:=R.c) (d:=R.d) (K:=P.k) (L:=L) (M:=M) (N:=N) (D:=D)
    (by omega) (by omega) (by omega) (by omega)
    (hz _ (by simp [Roots.labels] : R.a ∈ R.labels))
    (hz _ (by simp [Roots.labels] : R.b ∈ R.labels))
    (hz _ (by simp [Roots.labels] : R.c ∈ R.labels))
    (hz _ (by simp [Roots.labels] : R.d ∈ R.labels))
    (fun he => h₁ _ (hab' (by omega))) (fun he => h₁ _ (hbc' (by omega)))
    (fun he => h₁ _ (hcd' (by omega))) (fun he => h₂ _ (hac' (by omega)))
    (fun he => h₂ _ (hbd' (by omega))) y

end Erdos699.Peaks.Eight.Solo
