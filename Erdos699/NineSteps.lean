module

public import Erdos699.FourteenSteps

/-!
# Four prime powers below the ninth-column cutoff

The pair verifier applies to all differences from −13 to 13.
A complete graph on the four bases leaves at most one peak above 2^t.
-/

@[expose] public section
namespace Erdos699.Peaks.NineLarge
open FourteenCRT

def exponent (p t : Nat) : Nat :=
  match p with
  | 2 => t
  | 3 => t*10000000000/15849625008
  | 5 => t*10000000000/23219280949
  | _ => t*10000000000/28073549221

def test (a b p q : Nat) : Bool :=
  let t := 5*a/9
  pair t b p q (exponent p t) (exponent q t)

def ok (a b : Nat) : Bool :=
  test a b 3 2 && test a b 5 2 && test a b 7 2 &&
  test a b 5 3 && test a b 7 3 && test a b 7 5

inductive Chain : Nat → Nat → Prop
  | step {a b : Nat} : ok a b = true → Chain a b
  | join {a b c : Nat} : Chain a b → Chain b c → Chain a c

theorem pairs {a b : Nat} (h32 : test a b 3 2 = true) (h52 : test a b 5 2 = true)
    (h72 : test a b 7 2 = true) (h53 : test a b 5 3 = true)
    (h73 : test a b 7 3 = true) (h75 : test a b 7 5 = true) : Chain a b :=
  .step (by simp only [ok,h32,h52,h72,h53,h73,h75,Bool.and_true])

end Erdos699.Peaks.NineLarge
