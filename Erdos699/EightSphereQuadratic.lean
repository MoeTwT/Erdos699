module

public import Erdos699.EightGeoSignedGenusCut
import Mathlib.Tactic.Ring

/-!
# Checking quadratic identities in integer coordinates

A term is a signed multiple of two linear forms. At each step, collect
the coefficients of monomials containing the first coordinate. Its
square is counted once, and each mixed term gets the sum of the two
ordered contributions. Remove the coordinate and continue on the tails.
Rows of different lengths are implicitly padded with zeros.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
set_option Elab.async false
set_option maxHeartbeats 1400000

abbrev QuadTerm := ℤ × Row × Row

def dotZ : List ℤ → Row → ℤ
  | x::xs, a::as => a*x + dotZ xs as
  | _, _ => 0

def squareSum (x : List ℤ) : List QuadTerm → ℤ
  | [] => 0
  | (k,a,b)::ts => k * dotZ x a * dotZ x b + squareSum x ts

theorem dotZ_add (x : List ℤ) (a b : Row) :
    dotZ x (add a b) = dotZ x a + dotZ x b := by
  induction a generalizing b x with
  | nil => cases x <;> simp [add,dotZ]
  | cons u a ih =>
    cases b with
    | nil => cases x <;> simp [add,dotZ]
    | cons v b =>
      cases x with
      | nil => simp [dotZ]
      | cons x xs => simp only [dotZ,add,ih]; ring

theorem dotZ_mul (x : List ℤ) (a : Row) (k : ℤ) :
    dotZ x (mul k a) = k * dotZ x a := by
  induction a generalizing x with
  | nil => cases x <;> simp [dotZ,mul]
  | cons u a ih =>
    cases x with
    | nil => simp [dotZ]
    | cons z xs =>
      change (k*u)*z + dotZ xs (mul k a) = k*(u*z + dotZ xs a)
      rw [ih]
      ring

theorem dotZ_nat (x : List ℕ) (a : Row) :
    dotZ (x.map Int.ofNat) a = dot x a := by
  induction x generalizing a with
  | nil => simp [dotZ,dot]
  | cons u x ih =>
    cases a with
    | nil => simp [dotZ,dot]
    | cons z a =>
      rw [List.map_cons,dotZ,dot,ih]
      rfl

def scale (k : ℤ) (a : Row) := if k = 0 then [] else mul k a

private theorem dotZ_scale (x : List ℤ) (a : Row) (k : ℤ) :
    dotZ x (scale k a) = k * dotZ x a := by
  by_cases h : k = 0
  · cases x <;> simp [scale,h,dotZ]
  · simp only [scale,ite_eq_right h,dotZ_mul]

def leading : List QuadTerm → Row
  | [] => []
  | (k,a::as,b::bs)::s =>
      add ((k*a*b) :: add (scale (k*a) bs) (scale (k*b) as)) (leading s)
  | _::s => leading s

def strip : List QuadTerm → List QuadTerm
  | [] => []
  | (k,_::as,_::bs)::s => (k,as,bs) :: strip s
  | _::s => strip s

def width : List QuadTerm → ℕ
  | [] => 0
  | (_,a,_)::s => max a.length (width s)

def run : ℕ → List QuadTerm → Bool
  | 0, s => s.all (fun q => q.2.1.isEmpty)
  | n+1, s => (leading s).all (fun z => decide (z = 0)) && run n (strip s)

def checkZero (s : List QuadTerm) := run (width s) s

private theorem empty_dot (a : Row) : dotZ [] a = 0 := by cases a <;> rfl

private theorem empty_sum (s : List QuadTerm) : squareSum [] s = 0 := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    obtain ⟨k,a,b⟩ := q
    simp only [squareSum,empty_dot,mul_zero,zero_add,ih]

private theorem split_sum (x : List ℤ) (z : ℤ) (s : List QuadTerm) :
    squareSum (z::x) s = z * dotZ (z::x) (leading s) + squareSum x (strip s) := by
  induction s with
  | nil => simp [squareSum,leading,strip,dotZ]
  | cons q s ih =>
    obtain ⟨k,a,b⟩ := q
    cases a with
    | nil => simp [squareSum,leading,strip,dotZ,ih]
    | cons u a =>
      cases b with
      | nil => simp [squareSum,leading,strip,dotZ,ih]
      | cons v b =>
        rw [squareSum,leading,strip,dotZ_add,dotZ,dotZ,dotZ,dotZ_add,
          dotZ_scale,dotZ_scale,ih,squareSum]
        ring

private theorem row_zero (x : List ℤ) {a : Row}
    (h : a.all (fun z => decide (z = 0)) = true) : dotZ x a = 0 := by
  induction a generalizing x with
  | nil => cases x <;> rfl
  | cons u a ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    cases x with
    | nil => rfl
    | cons z x => rw [dotZ,h.1,zero_mul,zero_add,ih x h.2]

private theorem run_sound {n : ℕ} {s : List QuadTerm} (h : run n s = true) (x : List ℤ) :
    squareSum x s = 0 := by
  induction n generalizing s x with
  | zero =>
    rw [run] at h
    induction s with
    | nil => rfl
    | cons q s ih =>
      obtain ⟨k,a,b⟩ := q
      simp only [List.all_cons,Bool.and_eq_true] at h
      cases a with
      | nil =>
        have hv : dotZ x [] = 0 := by cases x <;> rfl
        rw [squareSum,hv,mul_zero,zero_mul,zero_add,ih h.2]
      | cons u a => exact (by simpa using h.1 : False).elim
  | succ n ih =>
    rw [run,Bool.and_eq_true] at h
    cases x with
    | nil => exact empty_sum _
    | cons z x => rw [split_sum,row_zero _ h.1,mul_zero,zero_add,ih h.2 x]

theorem zero_sound {s : List QuadTerm} (h : checkZero s = true) (x : List ℤ) :
    squareSum x s = 0 := run_sound h x

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
