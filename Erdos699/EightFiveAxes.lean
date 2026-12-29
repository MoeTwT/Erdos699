module

public import Erdos699.EightFiveRoots

/-! # Tests on four horizontal lines and four lines of slope one -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint

/-- Count the prescribed orders on the lines `Y = i` and `Y = X - i`.
The two additional points are `(0,0)` and `(1,u)`. -/
def lineTest (A B C D : Roots) (u : ℕ) : Bool :=
  (List.range 4).all fun i =>
    decide (A.labels.count i + B.labels.count i + C.labels.count i + D.labels.count i +
      (if i = 0 then 1 else 0) + (if i = u then 1 else 0) ≤ 5) &&
    decide (A.labels.count (3-i) + B.labels.count (4-i) + C.labels.count (6-i) +
      D.labels.count (7-i) + (if i = 0 then 1 else 0) + (if i = 1-u then 1 else 0) ≤ 5)

end Erdos699.Peaks.Eight.Quint
