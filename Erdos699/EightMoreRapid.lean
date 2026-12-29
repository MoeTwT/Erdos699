module

public import Erdos699.EightMoreFast
public import Erdos699.EightWideLineFast

/-! # Testing the occupied rows with direct graph intersections -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false

def rapid5 (d n m : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 5
  decide (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 < n) ||
  each (min (u 0) n) fun a =>
  each (min (u 1) (n-a)) fun b =>
  each (min (u 2) (n-a-b)) fun c =>
  each (min (u 3) (n-a-b-c)) fun x =>
  each (min (u 4) (n-a-b-c-x)) fun y =>
    let z := n-a-b-c-x-y
    let r := put5 a b c x y z
    decide (u 5 < z) || decide (21 < m+r.count) || !fastPass d {v with r5 := r}

def rapid2 (d n m budget : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 2
  each (min (u 0) budget) fun a =>
  each (min (u 1) (budget-a)) fun b =>
  each (min (u 2) (budget-a-b)) fun c =>
    let r := put2 a b c
    let z := n-a-b-c
    decide (a+b+c = 0) ||
    decide (d = 8 ∧ v.r1.total < 2 ∧ (a+b+c < 2 ∨ z < 2)) ||
    decide (21 < m+r.count+1) ||
    rapid5 d z (m+r.count) {v with r2 := r}

def rapid1 (d n m budget : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 1
  each (min (u 0) (budget-1)) fun a =>
  each (min (u 1) (budget-a-1)) fun b =>
    let r := put1 a b
    decide (a+b = 0) || decide (21 < m+r.count+2) ||
    rapid2 d (n-a-b) (m+r.count) (budget-a-b) {v with r1 := r}

def rapidOccupied (d : ℕ) (A B C D : Row) : Bool :=
  let v : Grid := ⟨blank,blank,blank,A,B,blank,C,D⟩
  let budget := min d (allowance d A B C D)
  let base := if 7 ≤ d then 2 else 1
  let tail := if d = 8 then 3 else 2
  decide (budget < base+tail) ||
  each (min (directCap d v 0 0) (budget-tail)) fun a =>
    decide (a < base) ||
    rapid1 d (d+1-a) (A.count+B.count+C.count+D.count+1) (budget-a) {v with r0 := put0 a}

end Erdos699.Peaks.Eight.Quint.Wide
