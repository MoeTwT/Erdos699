module

public meta import Lean.Elab.Term
public import Erdos699.SevenLargeBands

/-!
# A representative for three simultaneous congruences

The elaborator proposes the quotient of the representative by the power of
two. Only a natural number literal enters the declaration. The inequalities
and the two remaining congruences are checked separately by the kernel.
-/

namespace Erdos699.Seven.LargeCRT

public meta section
open Lean Elab

private def liftInverse (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x % p
  | fuel+1, a, x => if a ≤ 1 then x % p else
    let b := (a+1)/2
    let m := p^a
    let w := liftInverse p fuel b (x % (p^b))
    (w*(m+2 - x*w%m))%m

private def liftBinary : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel+1, a, x => if a ≤ 1 then 1 else
    let b := (a+1)/2
    let m := (1:Nat) <<< a
    let w := liftBinary fuel b (x &&& (((1:Nat) <<< b)-1))
    (w*(m+2 - ((x*w) &&& (m-1)))) &&& (m-1)

elab "sevenCRTQuot! " e:num f:num g:num : term => do
  let m := (1:Nat) <<< e.getNat
  let x := 5^f.getNat
  let y := 3^g.getNat
  let u := liftInverse 3 32 g.getNat (x % y)
  let d := 1+x*u
  let D := x*y
  let v := liftBinary 32 e.getNat (D &&& (m-1))
  let k := (m - (((d &&& (m-1))*v) &&& (m-1))) &&& (m-1)
  return mkRawNatLit ((d+D*k) >>> e.getNat)

end

@[expose] public section

def test021 (b e f g q : Nat) : Bool :=
  let m := blockPow 2 e
  let x := blockPow 5 f
  let y := blockPow 3 g
  decide (q < x*y ∧ blockPow 2 b ≤ q*m ∧ q*m % x = 1 ∧ q*m % y = 2)

def Rise021 (a b : Nat) : Prop :=
  ∃ e f g q : Nat, 2400*e ≤ 1602*a ∧ 5600*f ≤ 1216*a ∧ 3840*g ≤ 1249*a ∧
    test021 b e f g q = true

end
end Erdos699.Seven.LargeCRT
