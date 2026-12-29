module

public import Erdos699.NineSteps

/-! # Modular inverse certificate from 2^950000000 to 2^1100000000 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.OrdThree
open FourteenCRT NineLarge

set_option Elab.async false
set_option exponentiation.threshold 2000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

/-- Reduce both parts before reassembling a modular product. -/
def splitMod (z x y a : Nat) : Nat :=
  (z%a*x%y + a*((z/a*x)%y))%y

theorem splitMod_eq (z x y a : Nat) : splitMod z x y a = z*x%y := by
  unfold splitMod
  rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod_mod, ← Nat.add_mod,
    ← Nat.mul_assoc a (z/a) x, ← Nat.add_mul, Nat.mod_add_div]

def splitPair (t b p q e f : Nat) : Bool :=
  let x := bp p (e+1)
  let y := bp q (f+1)
  let z := inv q 31 (f+1) x
  let g := bp 2 (b-(t-1))
  decide (0 < p ∧ 0 < q ∧ bp p e ≤ bp 2 t ∧ bp q f ≤ bp 2 t ∧
    bp 2 (t-1) ≤ x ∧ g ≤ y ∧ splitMod z x y (bp 2 (t/2)) = 1) && balanced y z g

theorem splitPair_eq (t b p q e f : Nat) :
    splitPair t b p q e f = pair t b p q e f := by
  simp only [splitPair, pair, splitMod_eq]

theorem pair_950_1100 :
    pair 560499999 1100000000 3 2 (exponent 3 560499999) 560499999 = true := by
  rw [← splitPair_eq]
  decide +kernel

end Erdos699.Peaks.Eight.OrdThree
