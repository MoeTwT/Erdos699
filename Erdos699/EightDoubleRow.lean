module

public import Mathlib.Algebra.Ring.Int.Defs

/-! # Multiplicities in a vertical section of the triangular grid -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ
  deriving DecidableEq

def Row.get (r : Row) : ℕ → ℕ
  | 0 => r.a
  | 1 => r.b
  | 2 => r.c
  | 3 => r.d
  | 4 => r.e
  | 5 => r.f
  | 6 => r.g
  | 7 => r.h
  | _ => 0

def Row.ofFun (m : ℕ → ℕ) : Row := ⟨m 0,m 1,m 2,m 3,m 4,m 5,m 6,m 7⟩

theorem Row.get_ofFun (m : ℕ → ℕ) {i : ℕ} (hi : i < 8) : (Row.ofFun m).get i = m i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def Row.total (r : Row) : ℕ := r.a + r.b + r.c + r.d + r.e + r.f + r.g + r.h

def Row.first (r : Row) : ℕ :=
  r.b + 2*r.c + 3*r.d + 4*r.e + 5*r.f + 6*r.g + 7*r.h

def Row.second (r : Row) : ℕ :=
  r.b + 4*r.c + 9*r.d + 16*r.e + 25*r.f + 36*r.g + 49*r.h

def Row.count (r : Row) : ℕ :=
  (if r.a = 0 then 0 else 1) + (if r.b = 0 then 0 else 1) +
  (if r.c = 0 then 0 else 1) + (if r.d = 0 then 0 else 1) +
  (if r.e = 0 then 0 else 1) + (if r.f = 0 then 0 else 1) +
  (if r.g = 0 then 0 else 1) + (if r.h = 0 then 0 else 1)

def Row.value (r : Row) (y : ℤ) : ℤ :=
  y^r.a * (y-1)^r.b * (y-2)^r.c * (y-3)^r.d *
    (y-4)^r.e * (y-5)^r.f * (y-6)^r.g * (y-7)^r.h

end Erdos699.Peaks.Eight.Quint.Wide
