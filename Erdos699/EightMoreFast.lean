module

public import Erdos699.EightMoreOccupied

/-!
# Explicit capacities for the occupied rows

The first three horizontal lines and their reflections contain every
order of rows 0, 1 and 2 twice, and every order of row 5 once. Their
combined spare capacity therefore bounds the total on rows 0, 1 and 2.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false

def allowance (d : ℕ) (A B C D : Row) : ℕ :=
  d+C.d+D.d+D.e-(A.b+A.c+B.c+1)

def directCap (d : ℕ) (v : Grid) : ℕ → ℕ → ℕ
  | 0, 0 => d - max (v.r3.a+v.r4.a+v.r6.a+v.r7.a) (v.r3.d+v.r4.e+v.r6.g+v.r7.h)
  | 1, 0 => d - max (v.r0.a+v.r3.a+v.r4.a+v.r6.a+v.r7.a) (v.r3.c+v.r4.d+v.r6.f+v.r7.g)
  | 1, 1 => d - max (v.r3.b+v.r4.b+v.r6.b+v.r7.b) (v.r0.a+v.r3.d+v.r4.e+v.r6.g+v.r7.h)
  | 2, 0 => d - max (v.r0.a+v.r1.a+v.r3.a+v.r4.a+v.r6.a+v.r7.a) (v.r3.b+v.r4.c+v.r6.e+v.r7.f)
  | 2, 1 => d - max (v.r1.b+v.r3.b+v.r4.b+v.r6.b+v.r7.b) (v.r1.a+v.r3.c+v.r4.d+v.r6.f+v.r7.g)
  | 2, 2 => d - max (v.r3.c+v.r4.c+v.r6.c+v.r7.c) (v.r0.a+v.r1.b+v.r3.d+v.r4.e+v.r6.g+v.r7.h)
  | 5, 0 => d - max (v.r0.a+v.r1.a+v.r2.a+v.r3.a+v.r4.a+v.r6.a+v.r7.a) (v.r6.b+v.r7.c)
  | 5, 1 => d - max (v.r1.b+v.r2.b+v.r3.b+v.r4.b+v.r6.b+v.r7.b) (v.r4.a+v.r6.c+v.r7.d)
  | 5, 2 => d - max (v.r2.c+v.r3.c+v.r4.c+v.r6.c+v.r7.c) (v.r3.a+v.r4.b+v.r6.d+v.r7.e)
  | 5, 3 => d - max (v.r3.d+v.r4.d+v.r6.d+v.r7.d) (v.r2.a+v.r3.b+v.r4.c+v.r6.e+v.r7.f)
  | 5, 4 => d - max (v.r4.e+v.r6.e+v.r7.e) (v.r1.a+v.r2.b+v.r3.c+v.r4.d+v.r6.f+v.r7.g)
  | 5, 5 => d - max (v.r6.f+v.r7.f) (v.r0.a+v.r1.b+v.r2.c+v.r3.d+v.r4.e+v.r6.g+v.r7.h)
  | _, _ => 0

def quickReject (d : ℕ) (w : Grid) : Bool :=
  !w.aligned d false || !w.aligned d true || !w.fits d

def fast5 (d n m : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 5
  decide (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 < n) ||
  each (min (u 0) n) fun a =>
  each (min (u 1) (n-a)) fun b =>
  each (min (u 2) (n-a-b)) fun c =>
  each (min (u 3) (n-a-b-c)) fun x =>
  each (min (u 4) (n-a-b-c-x)) fun y =>
    let z := n-a-b-c-x-y
    let r := put5 a b c x y z
    decide (u 5 < z) || decide (21 < m+r.count) || quickReject d {v with r5 := r}

def fast2 (d n m budget : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 2
  each (min (u 0) budget) fun a =>
  each (min (u 1) (budget-a)) fun b =>
  each (min (u 2) (budget-a-b)) fun c =>
    let r := put2 a b c
    let z := n-a-b-c
    decide (a+b+c = 0) ||
    decide (d = 8 ∧ v.r1.total < 2 ∧ (a+b+c < 2 ∨ z < 2)) ||
    decide (21 < m+r.count+1) ||
    fast5 d z (m+r.count) {v with r2 := r}

def fast1 (d n m budget : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 1
  each (min (u 0) (budget-1)) fun a =>
  each (min (u 1) (budget-a-1)) fun b =>
    let r := put1 a b
    decide (a+b = 0) || decide (21 < m+r.count+2) ||
    fast2 d (n-a-b) (m+r.count) (budget-a-b) {v with r1 := r}

def fastOccupied (d : ℕ) (A B C D : Row) : Bool :=
  let v : Grid := ⟨blank,blank,blank,A,B,blank,C,D⟩
  let budget := min d (allowance d A B C D)
  let base := if 7 ≤ d then 2 else 1
  let tail := if d = 8 then 3 else 2
  decide (budget < base+tail) ||
  each (min (directCap d v 0 0) (budget-tail)) fun a =>
    decide (a < base) ||
    fast1 d (d+1-a) (A.count+B.count+C.count+D.count+1) (budget-a) {v with r0 := put0 a}

end Erdos699.Peaks.Eight.Quint.Wide
