module

public import Erdos699.EightFiveRoots

/-!
# Integer weights for the four vertical sections

For W(X) = (X-3)(X-4)(X-6)(X-7), each weight is
10080 / ((t-i) W'(i)). At a root t of W, omit the term i = t.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint

def V0 (A B C D : Roots) (y : ℤ) : ℤ :=
  280*A.val y - 420*B.val y + 280*C.val y - 120*D.val y

def V1 (A B C D : Roots) (y : ℤ) : ℤ :=
  420*A.val y - 560*B.val y + 336*C.val y - 140*D.val y

def V3 (_A B C D : Roots) (y : ℤ) : ℤ := -1680*B.val y + 560*C.val y - 210*D.val y
def V4 (A _B C D : Roots) (y : ℤ) : ℤ := -840*A.val y + 840*C.val y - 280*D.val y
def V6 (A B _C D : Roots) (y : ℤ) : ℤ := -280*A.val y + 840*B.val y - 840*D.val y
def V7 (A B C _D : Roots) (y : ℤ) : ℤ := -210*A.val y + 560*B.val y - 1680*C.val y

def Vt (A B C D : Roots) (t : ℕ) (y : ℤ) : ℤ :=
  match t with
  | 3 => V3 A B C D y
  | 4 => V4 A B C D y
  | 6 => V6 A B C D y
  | 7 => V7 A B C D y
  | _ => 0

end Erdos699.Peaks.Eight.Quint
