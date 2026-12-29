module

public import Erdos699.EightMoreRapid
public import Erdos699.EightWideBlocks
public import Erdos699.EightDoubleMirror

/-!
# A section test independent of the number of strong marks

The saturated graphs have affine first moments. We test this relation on
the first five graphs of each family after checking the crossing products.
The occupied search uses the combined order on rows zero and one.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false

def affine (d : ℕ) (w : Grid) (dir : Bool) : Bool :=
  let L := fun i => w.line dir i
  let K := (List.range 5).filter fun i => (L i).total == d
  K.all fun i => K.all fun j => K.all fun k =>
    decide (j*(L i).first + k*(L j).first + i*(L k).first =
      k*(L i).first + i*(L j).first + j*(L k).first)

def consistent (d : ℕ) (w : Grid) : Bool :=
  fastPass d w && affine d w false && affine d w true

def sweep5 (d n : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 5
  decide (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 < n) ||
  each (min (u 0) n) fun a =>
  each (min (u 1) (n-a)) fun b =>
  each (min (u 2) (n-a-b)) fun c =>
  each (min (u 3) (n-a-b-c)) fun x =>
  each (min (u 4) (n-a-b-c-x)) fun y =>
    let z := n-a-b-c-x-y
    let r := put5 a b c x y z
    decide (u 5 < z) || !consistent d {v with r5 := r}

def sweep2 (d n budget : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 2
  each (min (u 0) budget) fun a =>
  each (min (u 1) (budget-a)) fun b =>
  each (min (u 2) (budget-a-b)) fun c =>
    let r := put2 a b c
    let z := n-a-b-c
    decide (a+b+c = 0) ||
    sweep5 d z {v with r2 := r}

def sweep1 (d n budget : ℕ) (v : Grid) : Bool :=
  let u := directCap d v 1
  each (min (u 0) (budget-1)) fun a =>
  each (min (u 1) (budget-a-1)) fun b =>
    let r := put1 a b
    decide (a+b = 0) || decide (d = 8 ∧ v.r0.a + a + b < 4) ||
    sweep2 d (n-a-b) (budget-a-b) {v with r1 := r}

def sweepOccupied (d : ℕ) (A B C D : Row) : Bool :=
  let v : Grid := ⟨blank,blank,blank,A,B,blank,C,D⟩
  let budget := min d (allowance d A B C D)
  let base := if 7 ≤ d then 2 else 1
  let tail := 2
  decide (budget < base+tail) || decide (d = 8 ∧ budget < 5) ||
  each (min (directCap d v 0 0) (budget-tail)) fun a =>
    decide (a < base) ||
    sweep1 d (d+1-a) (budget-a) {v with r0 := put0 a}


def last (d : ℕ) (A B C D : Row) : Bool :=
  decide (A.count+B.count+C.count+D.count < 14) ||
    !(freeFit d A B C D) || sweepOccupied d A B C D

def third (seventh : ℕ → List Row) (d : ℕ) (A B C : Row) : Bool :=
  !(freeFit3 d A B C) ||
    (seventh (512*(4*B.first-3*A.first) + (A.second+2*C.second-2*B.second))).all
      (last d A B C)

def pair (sixth seventh : ℕ → List Row) (d : ℕ) (A B : Row) : Bool :=
  !(freeFit2 d A B) ||
    (sixth (3*B.first-2*A.first)).all (third seventh d A B)

def firstRow (sixth seventh : ℕ → List Row) (d : ℕ) (A : Row) : Bool :=
  (freeRows 4 d).all (pair sixth seventh d A)

theorem join {sixth seventh : ℕ → List Row} {d : ℕ} {A : Row}
    (h : suffix d (pair sixth seventh d A) 0 = true) : firstRow sixth seventh d A = true := by
  rwa [suffix,List.drop_zero] at h

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
