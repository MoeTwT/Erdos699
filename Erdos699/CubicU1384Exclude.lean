module

public import Erdos699.CubicHessianSquare
public import Erdos699.CubicU1384Rep
public import Erdos699.CubicU1384Pi
public import Erdos699.CubicU1384Factor
public import Erdos699.CubicU1384Sieve
import all Erdos699.CubicU1384Factor

/-!
# Excluding the discriminant 1384

The odd Hessian value selects the simple factor at two. Exact removal of π
and reduction of the unit yield all three exponents of the modular sieve.
-/

@[expose] public section
namespace Erdos699I3.Hessian
namespace U1384.Sieve

private theorem pow_product (x y : T) (k : ℕ) :
    pow (mul x y) k = mul (pow x k) (pow y k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,pow_zero,one_mul]
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,pow_succ]
    exact exchange _ _ _ _

-- Both shifts are absorbed into a single nonnegative exponent modulo L.
private theorem absorb (L a b c : ℕ) (hL : 0 < L) :
    ∃ t : ℕ, Cong L (mul (mul (pow pi a) (pow u b)) (pow v c))
      (mul (mul (pow piShift a) (pow uShift b)) (pow v t)) := by
  let n := 60*a+25*b
  obtain ⟨k,hk⟩ := inverse_power hL mul_iv
  have hi : mul (pow v n) (pow iv n) = one := by
    rw [← pow_product,mul_iv]
    have hone (j : ℕ) : pow one j = one := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ,ih,one_mul]
    exact hone _
  have he : mul (pow piShift a) (pow uShift b) =
      mul (mul (pow pi a) (pow u b)) (pow v n) := by
    unfold piShift uShift n
    rw [pow_product,pow_product,pow_add,pow_mul,pow_mul]
    exact exchange _ _ _ _
  refine ⟨k*n+c,?_⟩
  rw [he,pow_add v (k*n) c,pow_mul v k n,mul_assoc _ (pow v n),← mul_assoc (pow v n)]
  have h := (Cong.refl L (pow v n)).mul (hk.pow n)
  rw [hi] at h
  have ht := h.mul (Cong.refl L (pow v c))
  rw [one_mul] at ht
  exact (Cong.refl _ _).mul ht

theorem primitive_congruence {a : ℕ} {x y : ℤ} (ho : Odd (-x)) (hf : F x y = -(2^a:ℤ))
    (L : ℕ) (hL : 0 < L) :
    ∃ b c : ℕ, Cong L (-x,y,0)
      (mul (mul (pow pi a) (pow u b)) (pow v c)) := by
  have hn : norm (-x,y,0) = - F x y := by simp [norm,F]; ring
  rw [hf,neg_neg] at hn
  obtain ⟨w,hw,he⟩ := extract_pi (p:=(-x,y,0)) ho hn
  obtain ⟨b,c,hbc⟩ := unit_factor L hL w hw
  refine ⟨b,c,?_⟩
  rw [he,mul_assoc]
  exact (Cong.refl _ _).mul hbc

theorem forbid {a : ℕ} {x y z p q : ℤ} (ha : 36 ≤ a) (ho : Odd (-x)) (hf : F x y = -(2^a:ℤ))
    (hz : Z x y = z) (h8 : z%8=1)
    (hp : 4*z^3-27*1384*(2^a:ℤ)^2+12*1384*z=p^2)
    (hq : (64:ℤ) ∣ z*(z^2+3*1384)-q^2) : False := by
  obtain ⟨b,c,hbc⟩ := primitive_congruence ho hf modulus (by decide)
  obtain ⟨t,ht⟩ := absorb modulus a b c (by decide)
  exact Erdos699I3.Hessian.U1384.Sieve.exclude ha (hbc.trans ht) hz h8 (p:=p)
    (by rw [hf,neg_sq]; exact hp) hq

end U1384.Sieve

/-- No binary cubic of discriminant 1384 can give the two square conditions
in the distinguished direction of a bad pair. -/
theorem Binary.not_1384 (f : Binary) {a : ℕ} (hv : f.Valid) (hd : f.disc=1384)
    (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*1384)-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*1384*(2^a:ℤ)^2+12*1384*f.C=y^2) : False := by
  obtain ⟨x,y,he,hz⟩ := Binary.rep1384 hv hd
  have hf : U1384.Sieve.F x y = -(2^a:ℤ) := he.trans ht
  have ho : Odd (-x) := by
    rw [Int.odd_iff]
    have hxx : (2:ℤ) ∣ x^2-x := by
      rcases (show (2:ℤ) ∣ x ∨ 2 ∣ x-1 by omega) with h|h
      · rw [sq]; exact dvd_sub (h.mul_right _) h
      rw [show x^2-x=x*(x-1) by ring]
      exact h.mul_left _
    rw [show 8*x*y=8*(x*y) by ring] at hz
    omega
  obtain ⟨q,hq⟩ := hq
  obtain ⟨p,hp⟩ := hp
  exact U1384.Sieve.forbid ha ho hf hz h8 hp hq

end Erdos699I3.Hessian
