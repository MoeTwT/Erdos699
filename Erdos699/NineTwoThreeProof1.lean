module

public import Erdos699.FourteenEdgeLink
public import Erdos699.NineJoint
public import Erdos699.NineTwoThreeRows1
public import Erdos699.NineGcd11_18_22
public import Erdos699.NineGcd8_12_17

/-!
# Common factors and ordered edge proofs, block 1
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.TwoThree

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

theorem common1 : r1.seed.common :=
  common_from r1.seed Factors.f8_17_12 (by decide +kernel)

def j1 : Joint := ⟨r1.seed, .one r1.left, .one r1.right⟩

theorem ready1 : j1.numeric 1000000 100000000 ∧ j1.seed.common :=
  ⟨⟨rfl, numeric1⟩, common1⟩

theorem edge1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,828105,700277) :=
  holds_swap (holds_pair r1 hn hn14 numeric1 common1 700277 828105 (by decide +kernel))

theorem common2 : r2.seed.common :=
  common_from r2.seed Factors.f11_22_18 (by decide +kernel)

def j2 : Joint := ⟨r2.seed, .one r2.left, .one r2.right⟩

theorem ready2 : j2.numeric 1000000 100000000 ∧ j2.seed.common :=
  ⟨⟨rfl, numeric2⟩, common2⟩

theorem edge2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,798105,713853) :=
  holds_swap (holds_pair r2 hn hn14 numeric2 common2 713853 798105 (by decide +kernel))

theorem block1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (2,3,828105,700277),
  (2,3,798105,713853)] :=
  (holds_cons (edge1 hn hn14)
    (holds_cons (edge2 hn hn14)
    holds_nil))

end Erdos699.Peaks.Nine.TwoThree
