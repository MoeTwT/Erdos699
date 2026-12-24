module

public import Erdos699.CubicU1944Factor
public import Erdos699.CubicU1944Rep
public import Erdos699.CubicU1944One
public import Erdos699.CubicU1944Three

/-!
# A pair of exponential equations of discriminant 1944

The lower bound eight on the exponent is sharp for the pair. The point
(6,5) gives -384, with odd coordinate difference, at exponent seven.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1944

theorem thue {x y : ℤ} {a : ℕ} (s : Bool) (ha : 8 ≤ a) (ho : Odd (-x+y+0))
    (he : x^3-9*x*y^2+6*y^3 = -(2^a:ℤ)*(if s then 3 else 1)) : False := by
  have hn : norm (-x,y,0) = (2:ℤ)^a*(if s then 3 else 1) := by
    calc
      _ = -(x^3-9*x*y^2+6*y^3) := by simp only [norm]; ring
      _ = _ := by rw [he]; ring
  obtain ⟨q,hq,hpq⟩ := prime_factor (p:=(-x,y,0)) (a:=a) s ho hn
  obtain ⟨b,c,hbc⟩ := unit_factor Sieve.modulus (by decide) q hq
  have hc : Cong Sieve.modulus (-x,y,0)
      (mul (seed s) (mul (mul (pow pi a) (pow u b)) (pow v c))) := by
    rw [hpq,mul_assoc (pow pi a) (pow u b) (pow v c)]
    exact (Cong.refl _ _).mul ((Cong.refl _ _).mul hbc)
  cases s
  · exact Sieve.exclude ha hc Sieve.legal.1 Sieve.empty_one
  · exact Sieve.exclude ha hc Sieve.legal.2 Sieve.empty_three

theorem no_tail {f : Binary} {a : ℕ} (s : Bool) (hv : f.Valid) (hd : f.disc=1944)
    (ha : 8 ≤ a) (ht : f.d = -(2^a:ℤ)*(if s then 3 else 1)) : False := by
  obtain ⟨x,y,hF,ho,-⟩ := Binary.rep1944 hv hd
  exact thue s ha ho (hF.trans ht)

end Erdos699I3.Hessian.U1944
