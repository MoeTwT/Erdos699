module

public import Erdos699.EightShortLink
public import Erdos699.EightThreeBudget

/-!
# Two interpolation polynomials for each change of placement

In the first polynomial the terms are bounded by a constant times nm.
Its value cannot vanish even for the pair interchanging 1 and 2, since
a zero would force 10n − 14 to divide 504. The second polynomial has
a double contact in its first variable at each of the four pairs.
Its fourth-degree term dominates when the larger argument is small
compared to the square of the smaller one.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 3500000

def placement (w : Quad) : Prop :=
  w = ⟨2,0,1,5⟩ ∨ w = ⟨5,1,0,2⟩ ∨ w = ⟨1,0,2,5⟩

structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ

namespace Coeff

def val (q : Coeff) (x y : ℤ) : ℤ :=
  q.a + q.b*x + q.c*x^2 + q.d*x^3 + q.e*x^4 +
  q.f*y + q.g*(x*y) + q.h*(x^2*y) + q.i*y^2

def slope (q : Coeff) (x y : ℤ) : ℤ :=
  q.b + 2*q.c*x + 3*q.d*x^2 + 4*q.e*x^3 + q.g*y + 2*q.h*x*y

def A (q : Coeff) : ℤ[X] :=
  C q.a + C q.b*X + C q.c*X^2 + C q.d*X^3 + C q.e*X^4

def B (q : Coeff) : ℤ[X] := C q.f + C q.g*X + C q.h*X^2

theorem eval (q : Coeff) (n m : ℕ) :
    (form q.A q.B (C q.i) m).eval (n:ℤ) = q.val n m := by
  simp only [form, A, B, val, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

private theorem deriv (q : Coeff) (n m : ℕ) :
    (form q.A q.B (C q.i) m).derivative.eval (n:ℤ) = q.slope n m := by
  simp only [form, A, B, slope, derivative_add, derivative_mul, derivative_C, derivative_X,
    derivative_pow, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero, eval_one]
  ring

abbrev hit (q : Coeff) (k s t : ℕ) : Prop :=
  q.val s t = 0 ∧ (1 < k → q.slope s t = 0)

abbrev contacts (q : Coeff) (k : ℕ) (s t : Quad) : Prop :=
  q.hit k s.a t.a ∧ q.hit k s.b t.b ∧ q.hit k s.c t.c ∧ q.hit k s.d t.d

theorem vanish {n m k : ℕ} {q : Coeff} (hk : k ≤ 2)
    (hc : q.contacts k (residues n 3) (residues m 3)) :
    ∀ p ∈ indices 8, ∀ i < k, jet (form q.A q.B (C q.i) (m % p^3)) (n % p^3) i = 0 := by
  intro p hp i hi
  have ht : q.hit k (n % p^3) (m % p^3) := by
    rcases four_cases hp with rfl|rfl|rfl|rfl
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [jet, taylor_coeff_zero, eval]
    exact ht.1
  · rw [jet, taylor_coeff_one, deriv]
    exact ht.2 hi

def p₁ : Coeff := ⟨5,-5,0,0,0,-5,3,0,0⟩
def p₂ : Coeff := ⟨0,19,-11,0,0,-14,10,0,0⟩
def p₃ : Coeff := ⟨380,-435,55,0,0,-190,122,0,0⟩
def p₄ : Coeff := ⟨170,25,-55,0,0,-170,142,0,0⟩

def q₁ : Coeff := ⟨3205,-7280,5080,-1140,135,-2270,7280,-2004,-935⟩
def q₂ : Coeff := ⟨0,0,4513,-1914,223,-4875,-1956,-66,2743⟩
def q₃ : Coeff := ⟨1602490,-3829080,2921435,-765590,70745,-98535,1914540,-525306,-351355⟩
def q₄ : Coeff := ⟨-2037260,713220,1030705,-546990,53995,2384365,-713220,221646,-347105⟩

def Simple (p : Coeff) : Prop := p = p₁ ∨ p = p₂ ∨ p = p₃ ∨ p = p₄
def Double (p : Coeff) : Prop := p = q₁ ∨ p = q₂ ∨ p = q₃ ∨ p = q₄

theorem pair {u v : Quad} (hu : placement u) (hv : placement v) (hne : u ≠ v) :
    ∃ p q : Coeff, p.Simple ∧ q.Double ∧ p.contacts 1 u v ∧ q.contacts 2 u v := by
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact ⟨p₁,q₁,.inl rfl,.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨p₂,q₂,.inr (.inl rfl),.inr (.inl rfl),by decide +kernel,by decide +kernel⟩
  · exact ⟨p₁,q₁,.inl rfl,.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact (hne rfl).elim
  · exact ⟨p₃,q₃,.inr (.inr (.inl rfl)),.inr (.inr (.inl rfl)),by decide +kernel,by decide +kernel⟩
  · exact ⟨p₂,q₂,.inr (.inl rfl),.inr (.inl rfl),by decide +kernel,by decide +kernel⟩
  · exact ⟨p₄,q₄,.inr (.inr (.inr rfl)),.inr (.inr (.inr rfl)),by decide +kernel,by decide +kernel⟩
  · exact (hne rfl).elim

private theorem no_root {x y : ℤ} (hx : 1024 ≤ x) : p₂.val x y ≠ 0 := by
  intro hz
  have hd : 10*x-14 ∣ (504:ℤ) := by
    refine ⟨110*x-100*y-36, ?_⟩
    calc
      _ = 504 - 100 * p₂.val x y := by rw [hz]; ring
      _ = _ := by unfold val p₂; dsimp; ring
  have := Int.natAbs_le_of_dvd_ne_zero hd (by decide)
  omega

theorem simple_bounds {p : Coeff} (hw : p.Simple) {x y : ℤ}
    (hx : 1024 ≤ x) (hxy : x ≤ y) :
    p.val x y ≠ 0 ∧ |p.val x y| ≤ 2^30*(x*y) := by
  have h1 : x^2 ≤ x*y := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hxy (by omega)
  have h2 := mul_le_mul_of_nonneg_right hx (by omega : 0 ≤ y)
  have h3 : 0 ≤ x^2 := sq_nonneg _
  have hp := no_root (y:=y) hx
  rw [abs_le]
  rcases hw with rfl|rfl|rfl|rfl <;>
    simp only [val, p₁, p₂, p₃, p₄, zero_mul, add_zero, zero_add] at hp ⊢ <;> omega

theorem double_bounds {q : Coeff} (hw : q.Double) {x y : ℤ}
    (hx : 2^30 ≤ x) (hxy : x ≤ y) (hy : 2^30*y ≤ x^2) :
    0 < q.val x y ∧ |q.val x y| ≤ 2^30*x^4 := by
  have hx0 : 0 < x := by omega
  have h2 : x ≤ x^2 := by rw [sq]; exact le_mul_of_one_le_left hx0.le (by omega)
  have h3 : x^2 ≤ x^3 := by rw [pow_succ x 2]; exact le_mul_of_one_le_right (by omega) (by omega)
  have h4 : 2^30*x^3 ≤ x^4 := by rw [pow_succ' x 3]; exact mul_le_mul_of_nonneg_right hx (by omega)
  have h5 : 2^30*(x^2*y) ≤ x^4 := by
    calc
      _ = x^2*(2^30*y) := by ring
      _ ≤ x^2*x^2 := mul_le_mul_of_nonneg_left hy (by omega)
      _ = _ := by ring
  have h6 : y^2 ≤ x^2*y := by rw [sq y]; exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hy2 : 0 ≤ y^2 := sq_nonneg _
  have h7 := mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ y)
  have h8 := mul_le_mul_of_nonneg_right hx (by omega : 0 ≤ y)
  rw [abs_le]
  rcases hw with rfl|rfl|rfl|rfl <;>
    simp only [val, q₁, q₂, q₃, q₄, zero_mul, add_zero, zero_add] <;> omega

end Coeff
end Erdos699.Peaks.Eight.ShortSpan.Three
