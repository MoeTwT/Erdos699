module

public import Erdos699.CubicHessian

/-!
# The cubic order of discriminant 961

The integral basis is 1, α, β, with α² = 10 − α + 2β,
αβ = 4 and β² = 2 + 2α − 5β. This allows the leading coefficient
two in the binary cubic. The form value is twice a norm.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U961

abbrev T := ℤ × ℤ × ℤ

def one : T := (1,0,0)
def pi : T := (-1,-1,0)
def u : T := (-1,2,-4)
def v : T := (7,-4,2)
def iu : T := (-25,-6,-4)
def iv : T := (-1,-4,10)

def mul (a b : T) : T :=
  let r := a.2.1*b.2.1
  let s := a.2.2*b.2.2
  let t := a.2.1*b.2.2+a.2.2*b.2.1
  (a.1*b.1+10*r+4*t+2*s, a.1*b.2.1+a.2.1*b.1-r+2*s,
    a.1*b.2.2+a.2.2*b.1+2*r-5*s)

def pow (a : T) : ℕ → T
  | 0 => one
  | n+1 => mul (pow a n) a

def Cong (L : ℕ) (a b : T) : Prop :=
  a.1 ≡ b.1 [ZMOD (L:ℤ)] ∧ a.2.1 ≡ b.2.1 [ZMOD (L:ℤ)] ∧ a.2.2 ≡ b.2.2 [ZMOD (L:ℤ)]

variable {a b c d : T} {L : ℕ}

theorem one_mul (a : T) : mul one a = a := by simp [mul,one]
theorem mul_one (a : T) : mul a one = a := by simp [mul,one]

theorem mul_comm (a b : T) : mul a b = mul b a := by
  simp only [mul,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem mul_assoc (a b c : T) : mul (mul a b) c = mul a (mul b c) := by
  simp [mul]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem mul_iu : mul u iu = one := by decide
theorem mul_iv : mul v iv = one := by decide

theorem pow_zero (a : T) : pow a 0 = one := rfl
theorem pow_succ (a : T) (n : ℕ) : pow a (n+1) = mul (pow a n) a := rfl

theorem pow_add (a : T) (m n : ℕ) :
    pow a (m+n) = mul (pow a m) (pow a n) := by
  induction n with
  | zero => rw [Nat.add_zero,pow_zero,mul_one]
  | succ n ih => rw [← Nat.add_assoc,pow_succ,ih,mul_assoc,pow_succ]

theorem pow_mul (a : T) (m n : ℕ) :
    pow a (m*n) = pow (pow a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero,pow_zero,pow_zero]
  | succ n ih => rw [Nat.mul_succ,pow_add,ih,pow_succ]

@[refl] theorem Cong.refl (L : ℕ) (a : T) : Cong L a a := ⟨.refl _,.refl _,.refl _⟩
@[symm] theorem Cong.symm (h : Cong L a b) : Cong L b a :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
theorem Cong.trans (h : Cong L a b) (k : Cong L b c) : Cong L a c :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.trans k.2.2⟩

theorem Cong.mul (h : Cong L a b) (k : Cong L c d) :
    Cong L (mul a c) (mul b d) := by
  have hr := h.2.1.mul k.2.1
  have hs := h.2.2.mul k.2.2
  have ht := (h.2.1.mul k.2.2).add (h.2.2.mul k.2.1)
  exact ⟨(((h.1.mul k.1).add (hr.mul_left _)).add (ht.mul_left _)).add (hs.mul_left _),
    (((h.1.mul k.2.1).add (h.2.1.mul k.1)).sub hr).add (hs.mul_left _),
    (((h.1.mul k.2.2).add (h.2.2.mul k.1)).add (hr.mul_left _)).sub (hs.mul_left _)⟩

theorem Cong.of_dvd {M : ℕ} (h : Cong L a b) (hd : M ∣ L) : Cong M a b := by
  have hh : (M:ℤ) ∣ (L:ℤ) := by exact_mod_cast hd
  exact ⟨h.1.of_dvd hh,h.2.1.of_dvd hh,h.2.2.of_dvd hh⟩

theorem Cong.pow (h : Cong L a b) (n : ℕ) : Cong L (pow a n) (pow b n) := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih => exact ih.mul h

def norm (q : T) : ℤ :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2
  x^3+8*y^3+8*z^3-x^2*y-5*x^2*z-10*x*y^2-2*x*z^2-7*x*y*z+58*y^2*z+42*y*z^2

set_option maxHeartbeats 2400000 in
theorem norm_mul (a b : T) : norm (mul a b) = norm a * norm b := by
  simp [norm,mul]
  ring

end Erdos699I3.Hessian.U961
