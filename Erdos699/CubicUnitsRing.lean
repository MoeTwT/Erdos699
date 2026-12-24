module

public import Erdos699.CubicHessian

/-!
# Two monogenic cubic orders

The parameter selects θ³ = 1 + 4θ or θ³ = 4 + 5θ − θ².
All calculations use triples in the indicated power basis.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Units

abbrev T := ℤ × ℤ × ℤ

def one : T := (1,0,0)
def pi (s : Bool) : T := if s then (-2,-1,0) else (-1,-1,0)
def u (s : Bool) : T := if s then (-1,-1,0) else (0,1,0)
def v (s : Bool) : T := if s then (-1,2,1) else (2,1,0)
def iu (s : Bool) : T := if s then (-5,0,1) else (-4,0,1)
def iv (s : Bool) : T := if s then (3,3,-2) else (0,-2,1)

def mul (s : Bool) (a b : T) : T :=
  let z₀ : ℤ := if s then 4 else 1
  let z₁ : ℤ := if s then 5 else 4
  let z₂ : ℤ := if s then -1 else 0
  let t := a.2.2*b.2.2
  let w := a.2.1*b.2.2+a.2.2*b.2.1+z₂*t
  (a.1*b.1+z₀*w, a.1*b.2.1+a.2.1*b.1+z₁*w+z₀*t,
    a.1*b.2.2+a.2.1*b.2.1+a.2.2*b.1+z₂*w+z₁*t)

def pow (s : Bool) (a : T) : ℕ → T
  | 0 => one
  | n+1 => mul s (pow s a n) a

def Cong (L : ℕ) (a b : T) : Prop :=
  a.1 ≡ b.1 [ZMOD (L:ℤ)] ∧ a.2.1 ≡ b.2.1 [ZMOD (L:ℤ)] ∧ a.2.2 ≡ b.2.2 [ZMOD (L:ℤ)]

variable {s : Bool} {a b c d : T} {L : ℕ}

theorem one_mul (s : Bool) (a : T) : mul s one a = a := by simp [mul,one]
theorem mul_one (s : Bool) (a : T) : mul s a one = a := by simp [mul,one]

theorem mul_comm (s : Bool) (a b : T) : mul s a b = mul s b a := by
  simp only [mul,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem mul_assoc (s : Bool) (a b c : T) : mul s (mul s a b) c = mul s a (mul s b c) := by
  cases s <;> simp [mul] <;> refine ⟨?_,?_,?_⟩ <;> ring

theorem mul_iu (s : Bool) : mul s (u s) (iu s) = one := by cases s <;> decide
theorem mul_iv (s : Bool) : mul s (v s) (iv s) = one := by cases s <;> decide

theorem pow_zero (s : Bool) (a : T) : pow s a 0 = one := rfl
theorem pow_succ (s : Bool) (a : T) (n : ℕ) : pow s a (n+1) = mul s (pow s a n) a := rfl

theorem pow_add (s : Bool) (a : T) (m n : ℕ) :
    pow s a (m+n) = mul s (pow s a m) (pow s a n) := by
  induction n with
  | zero => rw [Nat.add_zero,pow_zero,mul_one]
  | succ n ih => rw [← Nat.add_assoc,pow_succ,ih,mul_assoc,pow_succ]

theorem pow_mul (s : Bool) (a : T) (m n : ℕ) :
    pow s a (m*n) = pow s (pow s a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero,pow_zero,pow_zero]
  | succ n ih => rw [Nat.mul_succ,pow_add,ih,pow_succ]

@[refl] theorem Cong.refl (L : ℕ) (a : T) : Cong L a a := ⟨.refl _,.refl _,.refl _⟩
@[symm] theorem Cong.symm (h : Cong L a b) : Cong L b a :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
theorem Cong.trans (h : Cong L a b) (k : Cong L b c) : Cong L a c :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.trans k.2.2⟩

theorem Cong.mul (h : Cong L a b) (k : Cong L c d) :
    Cong L (mul s a c) (mul s b d) := by
  have ht := h.2.2.mul k.2.2
  have hw := ((h.2.1.mul k.2.2).add (h.2.2.mul k.2.1)).add
    (ht.mul_left (if s then -1 else 0))
  exact ⟨(h.1.mul k.1).add (hw.mul_left _),
    (((h.1.mul k.2.1).add (h.2.1.mul k.1)).add (hw.mul_left _)).add (ht.mul_left _),
    ((((h.1.mul k.2.2).add (h.2.1.mul k.2.1)).add (h.2.2.mul k.1)).add
      (hw.mul_left _)).add (ht.mul_left _)⟩

theorem Cong.of_dvd {M : ℕ} (h : Cong L a b) (hd : M ∣ L) : Cong M a b := by
  have hh : (M:ℤ) ∣ (L:ℤ) := by exact_mod_cast hd
  exact ⟨h.1.of_dvd hh,h.2.1.of_dvd hh,h.2.2.of_dvd hh⟩

theorem Cong.pow (h : Cong L a b) (n : ℕ) : Cong L (pow s a n) (pow s b n) := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih => exact ih.mul h

def norm (s : Bool) (q : T) : ℤ :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2
  if s then x^3+4*y^3+16*z^3-x^2*y-5*x*y^2+11*x^2*z+33*x*z^2-4*y^2*z-20*y*z^2-7*x*y*z
  else x^3+y^3+z^3-4*x*y^2+8*x^2*z+16*x*z^2-4*y*z^2-3*x*y*z

set_option maxHeartbeats 2400000 in
theorem norm_mul (s : Bool) (a b : T) : norm s (mul s a b) = norm s a * norm s b := by
  cases s <;> simp [norm,mul] <;> ring

end Erdos699I3.Hessian.Units
