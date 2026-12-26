module

/-!
# Modular certificates for the remaining finite range in column seven

Each step computes an inverse of 5^f modulo 2^e. The verification uses
the inverse equation and two inequalities on the representative.
All tests are checked by kernel reduction on natural numbers.
-/

@[expose] public section
namespace Erdos699.Seven.LargeCRT

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def square (x : Nat) := x*x

/-- Split the exponent so that the initial natural power is small. -/
def blockPow (p e : Nat) : Nat :=
  square (square (square (square (square (square (p^(e/64))))))) * p^(e%64)

/-- Lift the candidate inverse by doubling the number of bits.
The congruence itself is checked in `ok`. -/
def inverse (x : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, a => if a ≤ 1 then 1 else
    let w := inverse x k ((a+1)/2)
    let m := blockPow 2 a
    w*(m+2-(x%m)*w%m)%m

def ok (a b : Nat) : Bool :=
  let e := a*51/80
  let f := a*3/14
  let g := b-f*30/13
  let x := blockPow 5 f
  let m := blockPow 2 e
  let z := inverse x 31 e
  decide (z*x%m = 1 ∧ blockPow 2 g ≤ z ∧ blockPow 2 g + z ≤ m)

inductive Chain : Nat → Nat → Prop
  | step {a b : Nat} : ok a b = true → Chain a b
  | join {a b c : Nat} : Chain a b → Chain b c → Chain a c

private theorem band00 : ok 524288 592445 = true := by decide +kernel
private theorem band01 : ok 592445 669462 = true := by decide +kernel
private theorem band02 : ok 669462 756492 = true := by decide +kernel
private theorem band03 : ok 756492 854835 = true := by decide +kernel
private theorem band04 : ok 854835 965963 = true := by decide +kernel
private theorem band05 : ok 965963 1091538 = true := by decide +kernel
private theorem band06 : ok 1091538 1233437 = true := by decide +kernel
private theorem band07 : ok 1233437 1393783 = true := by decide +kernel
private theorem band08 : ok 1393783 1574974 = true := by decide +kernel
private theorem band09 : ok 1574974 1779720 = true := by decide +kernel
private theorem band10 : ok 1779720 2011083 = true := by decide +kernel
private theorem band11 : ok 2011083 2272523 = true := by decide +kernel
private theorem band12 : ok 2272523 2567950 = true := by decide +kernel
private theorem band13 : ok 2567950 2901783 = true := by decide +kernel
private theorem band14 : ok 2901783 3279014 = true := by decide +kernel
private theorem band15 : ok 3279014 3705285 = true := by decide +kernel
private theorem band16 : ok 3705285 4186972 = true := by decide +kernel
private theorem band17 : ok 4186972 4731278 = true := by decide +kernel
private theorem band18 : ok 4731278 5346344 = true := by decide +kernel
private theorem band19 : ok 5346344 6041368 = true := by decide +kernel
private theorem band20 : ok 6041368 6826745 = true := by decide +kernel
private theorem band21 : ok 6826745 7714221 = true := by decide +kernel
private theorem band22 : ok 7714221 8717069 = true := by decide +kernel
private theorem band23 : ok 8717069 9850287 = true := by decide +kernel
private theorem band24 : ok 9850287 11130824 = true := by decide +kernel
private theorem band25 : ok 11130824 12577831 = true := by decide +kernel
private theorem band26 : ok 12577831 14212949 = true := by decide +kernel
private theorem band27 : ok 14212949 16060632 = true := by decide +kernel
private theorem band28 : ok 16060632 18148514 = true := by decide +kernel
private theorem band29 : ok 18148514 20507820 = true := by decide +kernel
private theorem band30 : ok 20507820 23173836 = true := by decide +kernel
private theorem band31 : ok 23173836 26186434 = true := by decide +kernel
private theorem band32 : ok 26186434 29590670 = true := by decide +kernel
private theorem band33 : ok 29590670 33437457 = true := by decide +kernel
private theorem band34 : ok 33437457 37784326 = true := by decide +kernel
private theorem band35 : ok 37784326 42696288 = true := by decide +kernel
private theorem band36 : ok 42696288 48246805 = true := by decide +kernel
private theorem band37 : ok 48246805 54518889 = true := by decide +kernel
private theorem band38 : ok 54518889 61606344 = true := by decide +kernel
private theorem band39 : ok 61606344 69615168 = true := by decide +kernel
private theorem band40 : ok 69615168 78665139 = true := by decide +kernel
private theorem band41 : ok 78665139 88891607 = true := by decide +kernel
private theorem band42 : ok 88891607 100447515 = true := by decide +kernel
private theorem band43 : ok 100447515 113505691 = true := by decide +kernel
private theorem band44 : ok 113505691 128261430 = true := by decide +kernel
private theorem band45 : ok 128261430 144935415 = true := by decide +kernel
private theorem band46 : ok 144935415 163777018 = true := by decide +kernel
private theorem band47 : ok 163777018 185068030 = true := by decide +kernel
private theorem band48 : ok 185068030 209126873 = true := by decide +kernel
private theorem band49 : ok 209126873 236313366 = true := by decide +kernel
private theorem band50 : ok 236313366 267034103 = true := by decide +kernel
private theorem band51 : ok 267034103 301748536 = true := by decide +kernel
private theorem band52 : ok 301748536 332200004 = true := by decide +kernel

theorem intervals : Chain 524288 332200004 :=
  (.join (.join (.join (.join (.join (.step band00)
    (.join (.step band01)
    (.step band02)))
    (.join (.step band03)
    (.join (.step band04)
    (.step band05))))
    (.join (.join (.step band06)
    (.join (.step band07)
    (.step band08)))
    (.join (.join (.step band09)
    (.step band10))
    (.join (.step band11)
    (.step band12)))))
    (.join (.join (.join (.step band13)
    (.join (.step band14)
    (.step band15)))
    (.join (.step band16)
    (.join (.step band17)
    (.step band18))))
    (.join (.join (.step band19)
    (.join (.step band20)
    (.step band21)))
    (.join (.join (.step band22)
    (.step band23))
    (.join (.step band24)
    (.step band25))))))
    (.join (.join (.join (.join (.step band26)
    (.join (.step band27)
    (.step band28)))
    (.join (.step band29)
    (.join (.step band30)
    (.step band31))))
    (.join (.join (.step band32)
    (.join (.step band33)
    (.step band34)))
    (.join (.join (.step band35)
    (.step band36))
    (.join (.step band37)
    (.step band38)))))
    (.join (.join (.join (.step band39)
    (.join (.step band40)
    (.step band41)))
    (.join (.join (.step band42)
    (.step band43))
    (.join (.step band44)
    (.step band45))))
    (.join (.join (.step band46)
    (.join (.step band47)
    (.step band48)))
    (.join (.join (.step band49)
    (.step band50))
    (.join (.step band51)
    (.step band52)))))))

end Erdos699.Seven.LargeCRT
