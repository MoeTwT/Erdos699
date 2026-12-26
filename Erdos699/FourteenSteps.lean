module

/-!
# Two triples of prime powers on fourteen consecutive integers

For each triple the three pair certificates force two of the three peaks
below the common bound 2^t. Newton iteration only supplies a candidate.
Every final congruence and every signed difference is checked in the kernel.
-/

@[expose] public section
namespace Erdos699.Peaks.FourteenCRT

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def square (x : Nat) := x*x

def bp (p e : Nat) : Nat :=
  square (square (square (square (square (square (p^(e/64))))))) * p^(e%64)

def inv (q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | k+1, a, x => if a ≤ 1 then (x%q)^(q-2)%q else
    let b := (a+1)/2
    let w := inv q k b (x % bp q b)
    let m := bp q a
    w*(m+2-x*w%m)%m

def balanced (y z g : Nat) : Bool :=
  (List.range' 1 13).all fun d =>
    let r := z*d%y
    decide (g ≤ r ∧ g+r ≤ y)

def pair (t b p q e f : Nat) : Bool :=
  let x := bp p (e+1)
  let y := bp q (f+1)
  let z := inv q 31 (f+1) x
  let g := bp 2 (b-(t-1))
  decide (0 < p ∧ 0 < q ∧ bp p e ≤ bp 2 t ∧ bp q f ≤ bp 2 t ∧
    bp 2 (t-1) ≤ x ∧ g ≤ y ∧ z*x%y = 1) && balanced y z g

def triple (t b p q r e f g : Nat) : Bool :=
  pair t b r p g e && pair t b q p f e && pair t b r q g f

def ok (a b : Nat) : Bool :=
  let t := 7*a/12
  triple t b 2 5 11 t (t*10000000000/23219280949) (t*10000000000/34594316187) &&
  triple t b 3 7 13 (t*10000000000/15849625008)
    (t*10000000000/28073549221) (t*10000000000/37004397182)

inductive Chain : Nat → Nat → Prop
  | step {a b : Nat} : ok a b = true → Chain a b
  | join {a b c : Nat} : Chain a b → Chain b c → Chain a c

end Erdos699.Peaks.FourteenCRT
