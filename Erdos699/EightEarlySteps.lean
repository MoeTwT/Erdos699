module

public import Erdos699.NineSteps

/-!
# Asymmetric thresholds for the eighth column

For each ordered pair of primes we test the two exponents 17/24 and 11/24.
FourteenCRT supplies the inverse candidate and the signed distance check.
The tests are independent of the certificates for the symmetric threshold.
-/

@[expose] public section
namespace Erdos699.Peaks.EightLarge
open FourteenCRT NineLarge

def directed (t s b p q e f : Nat) : Bool :=
  let x := bp p (e+1)
  let y := bp q (f+1)
  let z := inv q 31 (f+1) x
  let g := bp 2 (b-(t-1))
  decide (0 < p ∧ 0 < q ∧ bp p e ≤ bp 2 t ∧ bp q f ≤ bp 2 s ∧
    bp 2 (t-1) ≤ x ∧ g ≤ y ∧ z*x%y = 1) && balanced y z g

def test (a b p q : Nat) : Bool :=
  let t := 17*a/24
  let s := 11*a/24
  directed t s b p q (exponent p t) (exponent q s)

def ok (a b : Nat) : Bool :=
  test a b 2 3 && test a b 2 5 && test a b 2 7 &&
  test a b 3 2 && test a b 3 5 && test a b 3 7 &&
  test a b 5 2 && test a b 5 3 && test a b 5 7 &&
  test a b 7 2 && test a b 7 3 && test a b 7 5

inductive Chain : Nat → Nat → Prop
  | step {a b : Nat} : ok a b = true → Chain a b
  | join {a b c : Nat} : Chain a b → Chain b c → Chain a c

theorem pairs {a b : Nat}
    (h23 : test a b 2 3 = true) (h25 : test a b 2 5 = true) (h27 : test a b 2 7 = true)
    (h32 : test a b 3 2 = true) (h35 : test a b 3 5 = true) (h37 : test a b 3 7 = true)
    (h52 : test a b 5 2 = true) (h53 : test a b 5 3 = true) (h57 : test a b 5 7 = true)
    (h72 : test a b 7 2 = true) (h73 : test a b 7 3 = true) (h75 : test a b 7 5 = true) : Chain a b :=
  .step (by simp only [ok,h23,h25,h27,h32,h35,h37,h52,h53,h57,h72,h73,h75,Bool.and_true])

end Erdos699.Peaks.EightLarge
