module

public import Erdos699.CubicDyadicProjection
public import Erdos699.CubicSmallPowers
public import Erdos699.CubicUnitsDyadic
public import Erdos699.CubicUnitsTriples
public import Erdos699.CubicU316Dyadic
public import Erdos699.CubicU316Triples

/-!
# Excluding all dyadic square multiples of 229, 469 and 316

Choose one modulus for the triple restriction and the cyclic projection.
The same exponent triple then gives a short list of coordinate classes.
The last variable, the exponent of four, is eliminated by the square tests.
-/

@[expose] public section
namespace Erdos699I3.Hessian
namespace Cyclic

open Case

private def Z : Case → ℤ → ℤ → ℤ
  | d229 => Units.Sieve.Z false
  | d469 => Units.Sieve.Z true
  | d316 => U316.Sieve.Z

private def F : Case → ℤ → ℤ → ℤ
  | d229 => Units.Sieve.F false
  | d469 => Units.Sieve.F true
  | d316 => U316.Sieve.F

private def E : Case → ℤ
  | d229 => 229
  | d469 => 469
  | d316 => 316

private theorem square (s : Case) {p x y X Y : ℤ} {k : ℕ}
    (hp : 4*(Z s x y)^3-27*E s*(F s x y)^2+12*E s*4^k*Z s x y=p^2)
    (hx : x ≡ X [ZMOD (modulus s:ℤ)]) (hy : y ≡ Y [ZMOD (modulus s:ℤ)]) :
    p^2 ≡ (4*(Z s X Y)^3-27*E s*(F s X Y)^2)+(12*E s*Z s X Y)*4^k
      [ZMOD (modulus s:ℤ)] := by
  rw [← hp,mul_right_comm (12*E s) (4^k) (Z s x y)]
  have hz : Z s x y ≡ Z s X Y [ZMOD (modulus s:ℤ)] := by
    cases s <;> simp only [Z,Units.Sieve.Z,U316.Sieve.Z,ite_true,ite_false,Bool.false_eq_true] <;>
      gcongr
  have hf : F s x y ≡ F s X Y [ZMOD (modulus s:ℤ)] := by
    cases s <;> simp only [F,Units.Sieve.F,U316.Sieve.F,ite_true,ite_false,Bool.false_eq_true] <;>
      gcongr
  exact (((hz.pow 3).mul_left 4).sub ((hf.pow 2).mul_left _)).add
    ((hz.mul_left _).mul_right _)

private theorem impossible (s : Case) {a b c k : ℕ} {x y p : ℤ}
    (ha : (a%period s,b%period s,c%period s) ∈ seeds s)
    (hc : U316.Cong (modulus s) (-x,y,0)
      (mul s (mul s (pow s (pi s) a) (pow s (u s) b)) (pow s (v s) c)))
    (hp : 4*(Z s x y)^3-27*E s*(F s x y)^2+12*E s*4^k*Z s x y=p^2) : False := by
  obtain ⟨r,hr,hx,hy⟩ := project s ha hc
  have h := square s hp hx hy
  cases s <;> simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hr
  · rcases hr with rfl|rfl <;>
      norm_num [Z,F,E,Units.Sieve.F,Units.Sieve.Z] at h
    · exact Units.Dyadic.first h
    · exact Units.Dyadic.second h
  · subst r
    norm_num [Z,F,E,Units.Sieve.F,Units.Sieve.Z] at h
    exact Units.Dyadic.third h
  · rcases hr with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [Z,F,E,U316.Sieve.F,U316.Sieve.Z] at h
    · exact U316.Dyadic.first h
    · exact U316.Dyadic.second h
    · exact U316.Dyadic.third h
    · exact U316.Dyadic.fourth h
    · exact U316.Dyadic.fifth h

end Cyclic
namespace Binary

open Cyclic.Case

/-- The exponent of four can be arbitrarily large. -/
theorem exclude_229_family (f : Binary) {a e k : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) :
    e ≠ 229*4^k := by
  intro he
  let m := Units.Triples.modulus false * Cyclic.modulus d229
  obtain ⟨b,c,x,y,p,z,hc,hz,hz8,hs⟩ :=
    Units.Sieve.dyadic_witness false f hv hd ht he h8 hq hp m (by unfold m; decide)
  subst z
  have hr := Units.Triples.restrict false (a:=a+k) (b:=b) (c:=c) (x:=x) (y:=y) (by omega)
    (hc.of_dvd (dvd_mul_right _ _)) hz8
  exact Cyclic.impossible d229 (a:=a+k) (b:=b) (c:=c) (k:=k) (x:=x) (y:=y) (p:=p)
    hr (hc.of_dvd (dvd_mul_left _ _)) hs

/-- The exponent of four can be arbitrarily large. -/
theorem exclude_469_family (f : Binary) {a e k : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) :
    e ≠ 469*4^k := by
  intro he
  let m := Units.Triples.modulus true * Cyclic.modulus d469
  obtain ⟨b,c,x,y,p,z,hc,hz,hz8,hs⟩ :=
    Units.Sieve.dyadic_witness true f hv hd ht he h8 hq hp m (by unfold m; decide)
  subst z
  have hr := Units.Triples.restrict true (a:=a+k) (b:=b) (c:=c) (x:=x) (y:=y) (by omega)
    (hc.of_dvd (dvd_mul_right _ _)) hz8
  exact Cyclic.impossible d469 (a:=a+k) (b:=b) (c:=c) (k:=k) (x:=x) (y:=y) (p:=p)
    hr (hc.of_dvd (dvd_mul_left _ _)) hs


/-- The exponent of four can be arbitrarily large. -/
theorem exclude_316_family (f : Binary) {a e k : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2) :
    e ≠ 316*4^k := by
  intro he
  let m := U316.Triples.modulus * Cyclic.modulus d316
  obtain ⟨b,c,x,y,p,z,hc,hz,hz8,hs⟩ :=
    U316.Sieve.dyadic_witness f hv hd ht he h8 hq hp m (by unfold m; decide)
  subst z
  have hr := U316.Triples.restrict (a:=a+k) (b:=b) (c:=c) (x:=x) (y:=y) (by omega)
    (hc.of_dvd (dvd_mul_right _ _)) hz8
  exact Cyclic.impossible d316 (a:=a+k) (b:=b) (c:=c) (k:=k) (x:=x) (y:=y) (p:=p)
    hr (hc.of_dvd (dvd_mul_left _ _)) hs

end Binary
end Erdos699I3.Hessian
