module

public import Erdos699.CubicEvenHeight

/-!
# A companion integer quotient for rational slopes

Here D=n-1 and z=D-1. The polynomial S is divisible by z², and 27 S
is divisible by D³. Both divisibilities are coefficient identities.
-/

@[expose] public section
namespace Erdos699I3.SlopeElim
open EvenSlope

def A₀ (m b : ℤ) : ℤ := 132*b^4 - 19*b^2*m^2 - m^4
def B₀ (m b : ℤ) : ℤ := (b^2-m^2)*(4*b^2-m^2)*(9*b^2-m^2)^2
def L₀ (m b : ℤ) : ℤ := 1512*b^4 - 62*b^2*m^2 + 14*m^4
def K₀ (m b : ℤ) : ℤ :=
  28512*b^8 - 25272*b^6*m^2 + 6488*b^4*m^4 - 520*b^2*m^6 + 8*m^8

def C₂ (m b x : ℤ) : ℤ := 15*b^2 - 5*m^2 - 6*b*x
def C₁ (m b x D : ℤ) : ℤ :=
  -45*b^4-18*b^2*m^2-m^4 + D*(60*b^4+4*m^4) - 20*b*x*(b^2-m^2)
def C₀ (m b x D : ℤ) : ℤ :=
  -27*b^6+75*b^4*m^2-69*b^2*m^4+21*m^6 + D*(28*b^6-68*b^4*m^2+52*b^2*m^4-12*m^6)
    + b*x*(66*b^4-68*b^2*m^2+2*m^4) + D*b*x*(-72*b^4+80*b^2*m^2-8*m^4)

def S (m b x D : ℤ) : ℤ :=
  (x^2-m^2)^3 + D*(x^2-m^2)^2*C₂ m b x + D^2*(x^2-m^2)*C₁ m b x D +
    D^3*C₀ m b x D

private lemma first {m b x D : ℤ} (h : D ∣ 3*(x^2-m^2)) : D^3 ∣ 27*S m b x D := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k^3+3*k^2*C₂ m b x+9*k*C₁ m b x D+27*C₀ m b x D, ?_⟩
  unfold S
  linear_combination ((3*(x^2-m^2))^2+3*(x^2-m^2)*D*k+(D*k)^2 +
    3*D*C₂ m b x*(3*(x^2-m^2)+D*k) + 9*D^2*C₁ m b x D)*hk

private def J (m b x : ℤ) : ℤ := 31*b^3+3*b^2*x-13*b*m^2+6*b*x^2+5*m^2*x
private def V (m b x z : ℤ) : ℤ :=
  let u := x^2-m^2
  87*b^6 - 183*b^4*m^2 + 135*b^4*u + 105*b^2*m^4 - 18*b^2*m^2*u -
    9*m^6 + 11*m^4*u - 2*b*x*(b^2-m^2)*(117*b^2-21*m^2+10*u) +
  z*(85*b^6 - 197*b^4*m^2 + 60*b^4*u + 139*b^2*m^4 - 27*m^6 + 4*m^4*u -
    6*b*x*(b^2-m^2)*(37*b^2-5*m^2)) +
  z^2*(4*(b^2-m^2)^2*(7*b^2-3*m^2) - 8*b*x*(b^2-m^2)*(9*b^2-m^2))

private lemma second {m b x D : ℤ} (h : D-1 ∣ cubic m b x) :
    (D-1)^2 ∣ S m b x D := by
  have he : S m b x D = cubic m b x ^ 2 - (D-1)*cubic m b x*J m b x +
      (D-1)^2*V m b x (D-1) := by
    unfold S C₂ C₁ C₀ cubic J V
    ring
  obtain ⟨k, hk⟩ := h
  rw [he, hk]
  exact ⟨k^2 - k*J m b x + V m b x (D-1), by ring⟩

/-- The smaller jet integral, with its factor of 27 cleared. -/
theorem quotient {m b x D : ℤ} (hd : D ∣ 3*(x^2-m^2)) (hz : D-1 ∣ cubic m b x) :
    D^3*(D-1)^2 ∣ 27*S m b x D := by
  have h : IsCoprime D (D-1) := ⟨1, -1, by ring⟩
  exact h.pow.mul_dvd (first hd) ((second hz).mul_left _)

def R (m b x D : ℤ) : ℤ := eval terms m b x (D-1)

def A (m b x D : ℤ) : ℤ :=
  S m b x D ^ 2 + 72*b^2*A₀ m b*S m b x D*D^3*(D-1)^2 -
    2304*b^4*B₀ m b*D^6*(D-1)^4

def B (m b x D : ℤ) : ℤ :=
  3*S m b x D ^ 2 - 24*b^2*L₀ m b*S m b x D*D^3*(D-1)^2 +
    576*b^4*K₀ m b*D^6*(D-1)^4

def H (m b x D : ℤ) : ℤ := x*A m b x D + 3*b*D*R m b x D

def value (ts : List Term) (m b x D : ℤ) : ℤ :=
  (ts.map fun t => t.base m b x * D^t.i).sum

end Erdos699I3.SlopeElim
