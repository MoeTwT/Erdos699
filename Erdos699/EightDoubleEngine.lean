module

public import Erdos699.EightDoubleFree

/-!
# A moment-indexed scan of the four free sections

The first two sections determine the sums in the other two. The third
section then determines the last sum of squares. We prune a partial tuple
when even the first four horizontal or diagonal line bounds fail.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false

def reserve (d : ℕ) : ℕ := if 7 ≤ d then 2 else 1

def simplePattern (A B C D : Row) : Bool :=
  let n := A.singles+B.singles+C.singles+D.singles
  let m := max (max A.singles B.singles) (max C.singles D.singles)
  decide (n ≤ 3) || decide (m ≤ 1) || (m == n)

def freeFit (d : ℕ) (A B C D : Row) : Bool :=
  decide (A.a+B.a+C.a+D.a+reserve d ≤ d) &&
  decide (A.d+B.e+C.g+D.h+reserve d ≤ d) &&
  decide (A.b+B.b+C.b+D.b ≤ d) && decide (A.c+B.d+C.f+D.g ≤ d) &&
  decide (A.c+B.c+C.c+D.c ≤ d) && decide (A.b+B.c+C.e+D.f ≤ d) &&
  decide (A.d+B.d+C.d+D.d ≤ d) && decide (A.a+B.b+C.d+D.e ≤ d)

def freeFit3 (d : ℕ) (A B C : Row) : Bool :=
  decide (A.a+B.a+C.a+reserve d ≤ d) && decide (A.d+B.e+C.g+reserve d ≤ d) &&
  decide (A.b+B.b+C.b ≤ d) && decide (A.c+B.d+C.f ≤ d) &&
  decide (A.c+B.c+C.c ≤ d) && decide (A.b+B.c+C.e ≤ d) &&
  decide (A.d+B.d+C.d ≤ d) && decide (A.a+B.b+C.d ≤ d)

def freeFit2 (d : ℕ) (A B : Row) : Bool :=
  decide (A.a+B.a+reserve d ≤ d) && decide (A.d+B.e+reserve d ≤ d) &&
  decide (A.b+B.b ≤ d) && decide (A.c+B.d ≤ d) &&
  decide (A.c+B.c ≤ d) && decide (A.b+B.c ≤ d) &&
  decide (A.d+B.d ≤ d) && decide (A.a+B.b ≤ d)

abbrev FinalTest := Row → Row → Row → Row → Bool

def scanLast (d : ℕ) (p : FinalTest) (A B C D : Row) : Bool :=
  let n := A.count+B.count+C.count+D.count
  decide (n < 14) || decide (17 < n) || !(freeFit d A B C D) ||
    (d == 8 && !(simplePattern A B C D)) || p A B C D

def scanThird (seventh : ℕ → List Row) (d : ℕ) (p : FinalTest) (A B C : Row) : Bool :=
  !(freeFit3 d A B C) ||
    (seventh (512*(4*B.first-3*A.first) + (A.second+2*C.second-2*B.second))).all
      (scanLast d p A B C)

def scanOne (sixth seventh : ℕ → List Row) (d : ℕ) (p : FinalTest) (A : Row) : Bool :=
  (freeRows 4 d).all fun B => !(freeFit2 d A B) ||
    (sixth (3*B.first-2*A.first)).all (scanThird seventh d p A B)

end Erdos699.Peaks.Eight.Quint.Wide
