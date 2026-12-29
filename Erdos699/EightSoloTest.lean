module

public import Erdos699.EightSoloRoots

/-!
# Integer tests on four split vertical sections

The four derivatives are multiplied by 6048. The common correction
uses the zero at (0,0). For a triple root on row three we also test
the mixed derivative, where the correction is constant in Y.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo

def Roots.count (A : Roots) : ℕ :=
  1 + (if A.a = A.b then 0 else 1) + (if A.b = A.c then 0 else 1) +
    (if A.c = A.d then 0 else 1)

def Roots.dy (A : Roots) (y : ℤ) : ℤ :=
  (y-A.b)*(y-A.c)*(y-A.d) + (y-A.a)*(y-A.c)*(y-A.d) +
    (y-A.a)*(y-A.b)*(y-A.d) + (y-A.a)*(y-A.b)*(y-A.c)

def correction (A B C D : Roots) : ℤ :=
  168*A.eval 0 - 252*B.eval 0 + 168*C.eval 0 - 72*D.eval 0

def test3 (A B C D : Roots) (s : ℕ) : ℤ :=
  -9576*A.eval s + 12096*B.eval s - 4032*C.eval s + 1512*D.eval s + 12*correction A B C D
def test4 (A B C D : Roots) (s : ℕ) : ℤ :=
  -3024*A.eval s + 1008*B.eval s + 3024*C.eval s - 1008*D.eval s - 6*correction A B C D
def test6 (A B C D : Roots) (s : ℕ) : ℤ :=
  1008*A.eval s - 3024*B.eval s - 1008*C.eval s + 3024*D.eval s + 6*correction A B C D
def test7 (A B C D : Roots) (s : ℕ) : ℤ :=
  -1512*A.eval s + 4032*B.eval s - 12096*C.eval s + 9576*D.eval s - 12*correction A B C D
def testXY (A B C D : Roots) (s : ℕ) : ℤ :=
  -9576*A.dy s + 12096*B.dy s - 4032*C.dy s + 1512*D.dy s

def Roots.repeated (R : Roots) (f : ℕ → ℤ) : Bool :=
  (R.a != R.b || f R.a == 0) && (R.b != R.c || f R.b == 0) &&
    (R.c != R.d || f R.c == 0)

def checked (A B C D : Roots) : Bool :=
  !(A.a == 0 && B.a == 0 && C.a == 0 && D.a == 0) &&
  !(A.d == 3 && B.d == 4 && C.d == 6 && D.d == 7) &&
  A.repeated (test3 A B C D) && B.repeated (test4 A B C D) &&
  C.repeated (test6 A B C D) && D.repeated (test7 A B C D) &&
  (A.a != A.c || testXY A B C D A.a == 0) &&
  (A.b != A.d || testXY A B C D A.b == 0)

/-- At least one point on row one lies on the quartic. -/
def test1 (A B C D : Roots) (s : ℕ) : ℤ :=
  45360*A.eval s - 60480*B.eval s + 36288*C.eval s - 15120*D.eval s - 180*correction A B C D

def passes (A B C D : Roots) : Bool :=
  checked A B C D && (A.count+B.count+C.count+D.count < 16 ||
    test1 A B C D 0 == 0 || test1 A B C D 1 == 0)

end Erdos699.Peaks.Eight.Solo
