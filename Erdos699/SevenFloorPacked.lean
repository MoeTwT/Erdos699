module

public import Erdos699.SevenFloorMask

/-!
# A packed certificate for weighted floor inequalities

The list of rational directions covers all positive jumps and all downward
jumps of the carry indicator. Each window is checked at once, treating the
weighted jump series as a base-2^(w+1) integer.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic
namespace Packed
open Series Sweep

def phases (x y z : ℕ) : List Term := samples [] x y z

def weights (Q n s u v : ℕ) (L : List Term) :=
  (L.map fun e => e.w * jumpsFrom Q n s (e.a*u) (e.b*v)).sum

def charges (Q n s u v : ℕ) (C : List Tail) :=
  (C.map fun e => e.w * pulse Q n ((e.c*v + (u-1))/u - s)).sum

def window (P B : List Term) (C : List Tail) (x y z d w u v s t : ℕ) : Bool :=
  let n := t-s
  let Q := 2^(w+1)
  let H := 2^w
  let V := phases x y z
  let a := geom Q n
  let L := weights Q n s u v P * a
  let R := (weights Q n s u v B + charges Q n s u v C) * a
  let X := (weights Q n s u v V + 2) * a
  let Y := jumpsFrom Q n s u v * a
  decide (0 < u) && decide (0 < v) &&
  decide (floors P (t*u) v < H) &&
  decide (floors B (t*u) v + (C.map Tail.w).sum + d < H) &&
  decide (floors V (t*u) v + 2 < H) && decide (t*u/v < H) &&
  masks w n L R d X Y

def axis (P B : List Term) (C : List Tail) (x y z d w u v : ℕ) : Bool :=
  window P B C x y z d w u v 0 (last C*v/u+1)

def covers (dirs : List (ℕ × ℕ)) (e : Term) : Bool :=
  e.a == 0 || dirs.any fun p => decide (e.a*p.1 ∣ e.b*p.2)

def ready (P B : List Term) (C : List Tail) (x y z d : ℕ)
    (dirs : List (ℕ × ℕ)) : Bool :=
  let D := den (P ++ B)
  decide (0 < x+y+z) && decide (0 < D) && good D P && good D B &&
    decide (slope D P ≤ slope D B) && decide ((B.map Term.w).sum ≤ (C.map Tail.w).sum) &&
    atPoint P B C x y z d 0 1 && (samples P x y z).all (covers dirs)

def check (P B : List Term) (C : List Tail) (x y z d w : ℕ)
    (dirs : List (ℕ × ℕ)) : Bool :=
  ready P B C x y z d dirs && dirs.all fun p => axis P B C x y z d w p.1 p.2

end Packed
end Erdos699.Seven.Analytic
