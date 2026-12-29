module

public import Erdos699.EightNonicRows

/-! # A moment and capacity scan for nonics with at most two simple marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def singles (v : Grid) := v.r3.singles+v.r4.singles+v.r6.singles+v.r7.singles+
  v.r0.singles+v.r1.singles+v.r2.singles+v.r5.singles

def support (v : Grid) := v.r3.count+v.r4.count+v.r6.count+v.r7.count+
  v.r0.count+v.r1.count+v.r2.count+v.r5.count

def complete5 (d n m : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 5
  decide (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 < n) ||
  each (min (u 0) n) fun a =>
  each (min (u 1) (n-a)) fun b =>
  each (min (u 2) (n-a-b)) fun c =>
  each (min (u 3) (n-a-b-c)) fun x =>
  each (min (u 4) (n-a-b-c-x)) fun y =>
    let z := n-a-b-c-x-y
    let r := put5 a b c x y z
    decide (u 5 < z) || decide (m+r.count ≠ 22) ||
      decide (2 < singles {v with r5 := r}) || quickReject d {v with r5 := r}

def complete2 (d n m budget : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 2
  each (min (u 0) budget) fun a =>
  each (min (u 1) (budget-a)) fun b =>
  each (min (u 2) (budget-a-b)) fun c =>
    let r := put2 a b c
    let z := n-a-b-c
    decide (a+b+c = 0) ||
    decide (2 < singles {v with r2 := r}) ||
    decide (22 < m+r.count+1) ||
    complete5 d z (m+r.count) {v with r2 := r}

def complete1 (d n m budget : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 1
  each (min (u 0) (budget-1)) fun a =>
  each (min (u 1) (budget-a-1)) fun b =>
    let r := put1 a b
    decide (a+b = 0) || decide (2 < singles {v with r1 := r}) || decide (22 < m+r.count+2) ||
    complete2 d (n-a-b) (m+r.count) (budget-a-b) {v with r1 := r}

def completeOccupied (d : ℕ) (A B C D : Row) : Bool :=
  let v : Grid := ⟨blank,blank,blank,A,B,blank,C,D⟩
  let budget := min d (allowance d A B C D)
  let base := 2
  let tail := 2
  decide (budget < base+tail+A.singles+B.singles+C.singles+D.singles) ||
  each (min (directCap d v 0 0) (budget-tail)) fun a =>
    decide (a < base) ||
    complete1 d (d+1-a) (A.count+B.count+C.count+D.count+1) (budget-a) {v with r0 := put0 a}

def getRows (f : ℕ → List Row) (left val : ℕ) : List Row :=
  if left = 0 then f val else f val ++ f (100000 + val)

def checkLast (A B C D : Row) : Bool :=
  decide (2 < A.singles+B.singles+C.singles+D.singles) ||
    !(freeFit 9 A B C D) || completeOccupied 9 A B C D

def checkC (seven : ℕ → List Row) (A B C : Row) : Bool :=
  decide (2 < A.singles+B.singles+C.singles) ||
  !(freeFit3 9 A B C) ||
  (getRows seven (1-(loss A+loss B+loss C))
    (512*(4*B.first-3*A.first) + (A.second+2*C.second-2*B.second))).all (checkLast A B C)

def checkB (six seven : ℕ → List Row) (A B : Row) : Bool :=
  decide (1 < loss A+loss B) || decide (2 < A.singles+B.singles) ||
  !(freeFit2 9 A B) ||
  (getRows six (1-(loss A+loss B)) (3*B.first-2*A.first)).all (checkC seven A B)

def checkA (six seven : ℕ → List Row) (A : Row) : Bool :=
  (rowList 4).all (checkB six seven A)

end Erdos699.Peaks.Eight.Quint.Nonic
