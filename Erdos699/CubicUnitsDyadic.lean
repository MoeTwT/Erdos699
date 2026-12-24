module

public import Erdos699.CubicHessianMinimum568
public import Erdos699.CubicDyadicSquare

/-!
# Dyadic square multiples of the two small odd discriminants

Descent leaves the last coefficient of the Hessian unchanged. Expressing
that coefficient and the power of two in the same representative supplies
the simultaneous cubic-order congruence at any chosen positive modulus.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Units.Sieve

private theorem represent (s : Bool) {g : Binary} {a : ℕ} (hv : g.Valid)
    (hd : g.disc = (if s then 469 else 229 : ℕ)) (ht : g.d = -(2^a:ℤ)) :
    ∃ x y : ℤ, (Odd x ∨ Odd y) ∧ F s x y = -(2^a:ℤ) ∧ Z s x y=g.C := by
  cases s
  · obtain ⟨x,y,ho,hf,hz⟩ := Binary.rep229 hv (by simpa using hd)
    refine ⟨x,y,ho,?_,hz⟩
    rw [← ht,← hf]
    simp [Binary.eval,F]
    ring
  · obtain ⟨x,y,ho,hf,hz⟩ := Binary.rep469 hv (by simpa using hd)
    refine ⟨x,y,ho,?_,hz⟩
    rw [← ht,← hf]
    simp [Binary.eval,F]
    ring

theorem dyadic_witness (s : Bool) (f : Binary) {a e' k : ℕ} (hv : f.Valid)
    (hd : f.disc=e') (ht : f.d=-(2^a:ℤ)) (he : e'=(if s then 469 else 229)*4^k)
    (h8 : f.C%8=1) (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e':ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e':ℤ)*(2^a:ℤ)^2+12*(e':ℤ)*f.C=y^2)
    (L : ℕ) (hL : 0 < L) :
    ∃ b c : ℕ, ∃ x y p z : ℤ, Cong L (-x,y,0)
      (mul s (mul s (pow s (pi s) (a+k)) (pow s (u s) b)) (pow s (v s) c)) ∧
      Z s x y=z ∧ z%8=1 ∧ 4*z^3-27*e s*(F s x y)^2+12*e s*4^k*z=p^2 := by
  obtain ⟨g,hv',hd',ht',-,h8',-,p,hp'⟩ :=
    f.descend_dyadic_tests hv hd ht he (by cases s <;> decide) h8 hq hp
  obtain ⟨x,y,ho,hf,hz⟩ := represent s hv' hd' ht'
  have hn : norm s (-x,y,0) = - F s x y := by cases s <;> simp [norm,F] <;> ring
  rw [hf,neg_neg] at hn
  obtain ⟨w,hw,hpi⟩ := pi_factor ho hn
  obtain ⟨b,c,hbc⟩ := unit_factor s L hL w hw
  refine ⟨b,c,x,y,p,g.C,?_,hz,h8',?_⟩
  · rw [hpi,mul_assoc]
    exact (Cong.refl _ _).mul hbc
  · rw [hf,neg_sq]
    cases s <;> simpa [e] using hp'

end Erdos699I3.Hessian.Units.Sieve
