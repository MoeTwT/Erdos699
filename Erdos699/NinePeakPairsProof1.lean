module

public import Erdos699.FourteenEdgeLink
public import Erdos699.NineJoint
public import Erdos699.NinePeakPairsRows1
public import Erdos699.NineGcd11_16_25
public import Erdos699.NineGcd13_18_18
public import Erdos699.NineGcd8_12_17
public import Erdos699.NineGcd9_13_21

/-!
# Common factors and ordered edge proofs, block 1
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.PeakPairs

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

theorem common1 : r1.seed.common :=
  common_from r1.seed Factors.f9_21_13 (by decide +kernel)

def j1 : Joint := ⟨r1.seed, .one r1.left, .one r1.right⟩

theorem ready1 : j1.numeric 1000000 100000000 ∧ j1.seed.common :=
  ⟨⟨rfl, numeric1⟩, common1⟩

theorem edge1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,532605,876171) :=
  holds_pair r1 hn hn14 numeric1 common1 532605 876171 (by decide +kernel)

theorem common2 : r2.seed.common :=
  common_from r2.seed Factors.f8_17_12 (by decide +kernel)

def j2 : Joint := ⟨r2.seed, .one r2.left, .one r2.right⟩

theorem ready2 : j2.numeric 1000000 100000000 ∧ j2.seed.common :=
  ⟨⟨rfl, numeric2⟩, common2⟩

theorem edge2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,562605,849792) :=
  holds_pair r2 hn hn14 numeric2 common2 562605 849792 (by decide +kernel)

theorem common3 : r3.seed.common :=
  common_from r3.seed Factors.f13_18_18 (by decide +kernel)

def j3 : Joint := ⟨r3.seed, .one r3.left, .one r3.right⟩

theorem ready3 : j3.numeric 1000000 100000000 ∧ j3.seed.common :=
  ⟨⟨rfl, numeric3⟩, common3⟩

theorem edge3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,7,630105,883253) :=
  holds_swap (holds_pair r3 hn hn14 numeric3 common3 883253 630105 (by decide +kernel))

theorem common4 : r4.seed.common :=
  common_from r4.seed Factors.f11_25_16 (by decide +kernel)

def j4 : Joint := ⟨r4.seed, .one r4.left, .one r4.right⟩

theorem ready4 : j4.numeric 1000000 100000000 ∧ j4.seed.common :=
  ⟨⟨rfl, numeric4⟩, common4⟩

theorem edge4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,540105,869420) :=
  holds_pair r4 hn hn14 numeric4 common4 540105 869420 (by decide +kernel)

theorem block1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (5,7,532605,876171),
  (5,7,562605,849792),
  (2,7,630105,883253),
  (5,7,540105,869420)] :=
  (holds_cons (edge1 hn hn14)
    (holds_cons (edge2 hn hn14)
    (holds_cons (edge3 hn hn14)
    (holds_cons (edge4 hn hn14)
    holds_nil))))

end Erdos699.Peaks.Nine.PeakPairs
