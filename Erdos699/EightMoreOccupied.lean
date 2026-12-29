module

public import Erdos699.EightMoreCapacity

/-!
# Completing the four occupied rows of a grid

Fill the rows in order 0, 1, 2, 5. Each entry is bounded by the
remaining order and both graph capacities. The last entry on row five
is determined by the total. The tests concern suborders of the true
orders, so the support may have fewer than twenty-one points.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false

def put0 (a : ℕ) : Row := ⟨a,0,0,0,0,0,0,0⟩
def put1 (a b : ℕ) : Row := ⟨a,b,0,0,0,0,0,0⟩
def put2 (a b c : ℕ) : Row := ⟨a,b,c,0,0,0,0,0⟩
def put5 (a b c x y z : ℕ) : Row := ⟨a,b,c,x,y,z,0,0⟩

def occupied5 (d n m : ℕ) (v : Grid) : Bool :=
  let u := capacity d v 5
  decide (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 < n) ||
  each (min (u 0) n) fun a =>
  each (min (u 1) (n-a)) fun b =>
  each (min (u 2) (n-a-b)) fun c =>
  each (min (u 3) (n-a-b-c)) fun x =>
  each (min (u 4) (n-a-b-c-x)) fun y =>
    let z := n-a-b-c-x-y
    let r := put5 a b c x y z
    decide (u 5 < z) || decide (21 < m+r.count) || !passes d {v with r5 := r}

def occupied2 (d n m : ℕ) (v : Grid) : Bool :=
  let u := capacity d v 2
  each (min (u 0) (n-1)) fun a =>
  each (min (u 1) (n-a-1)) fun b =>
  each (min (u 2) (n-a-b-1)) fun c =>
    let r := put2 a b c
    let z := n-a-b-c
    decide (a+b+c = 0) ||
    decide (d = 8 ∧ v.r1.total < 2 ∧ (a+b+c < 2 ∨ z < 2)) ||
    decide (21 < m+r.count+1) ||
    occupied5 d z (m+r.count) {v with r2 := r}

def occupied1 (d n m : ℕ) (v : Grid) : Bool :=
  let u := capacity d v 1
  each (min (u 0) (n-2)) fun a =>
  each (min (u 1) (n-a-2)) fun b =>
    let r := put1 a b
    decide (a+b = 0) || decide (21 < m+r.count+2) ||
    occupied2 d (n-a-b) (m+r.count) {v with r1 := r}

def occupied (d : ℕ) (A B C D : Row) : Bool :=
  let v : Grid := ⟨blank,blank,blank,A,B,blank,C,D⟩
  each (min (capacity d v 0 0) (d+1-3)) fun a =>
    decide (a = 0) || decide (7 ≤ d ∧ a < 2) ||
    occupied1 d (d+1-a) (A.count+B.count+C.count+D.count+1) {v with r0 := put0 a}

end Erdos699.Peaks.Eight.Quint.Wide
