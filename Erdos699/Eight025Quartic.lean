module

public import Erdos699.Eight025CubicTest

/-!
# Interpolating quartics on the four unoccupied rows
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025

def pair (A : Tri) : ℤ := (A.a:ℤ)*A.b + (A.a:ℤ)*A.c + (A.b:ℤ)*A.c
def triple (A : Tri) : ℤ := (A.a:ℤ)*A.b*A.c
def diff (A : Tri) : ℤ := pair A - A.total^2

def alpha (A B C D : Tri) : ℤ := -A.total + 2*B.total - 2*C.total + D.total
def beta (B C D : Tri) : ℤ := -2*B.total + 6*C.total - 4*D.total
def gamma (A B C D : Tri) : ℤ := -diff A + 2*diff B - 2*diff C + diff D

def L (A : Tri) (a b c i Y : ℤ) : ℤ := (a*(Y+A.total)+b+(i-3)*c)*A.P Y
def R (X : ℤ) : ℤ := (X-3)*(X-4)*(X-6)*(X-7)

def raw (A B C D : Tri) (a b c X Y : ℤ) : ℤ :=
  -(X-4)*(X-6)*(X-7)*L A a b c 3 Y +
  2*(X-3)*(X-6)*(X-7)*L B a b c 4 Y -
  2*(X-3)*(X-4)*(X-7)*L C a b c 6 Y +
  (X-3)*(X-4)*(X-6)*L D a b c 7 Y

def F (A B C D : Tri) (a b c X Y : ℤ) : ℤ :=
  504*raw A B C D a b c X Y - raw A B C D a b c 0 0 * R X

def first (A B C D : Tri) (X Y : ℤ) : ℤ :=
  F A B C D 0 (beta B C D) (alpha A B C D) X Y

def second (A B C D : Tri) (X Y : ℤ) : ℤ :=
  F A B C D (beta B C D) 0 (-gamma A B C D) X Y

end Erdos699.Peaks.Eight.Quartic025
