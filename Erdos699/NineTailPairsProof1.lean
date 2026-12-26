module

public import Erdos699.FourteenEdgeLink
public import Erdos699.NineJoint
public import Erdos699.NineTailPairsRows1
public import Erdos699.NineHeightGcd1_2_2
public import Erdos699.NineHeightGcd6_10_13
public import Erdos699.NineHeightGcd6_21_23
public import Erdos699.NineHeightGcd6_21_25
public import Erdos699.NineTailGcd10_15_21
public import Erdos699.NineTailGcd4_13_16
public import Erdos699.NineTailGcd4_6_9
public import Erdos699.NineTailGcd6_19_25
public import Erdos699.NineTailGcd6_20_25
public import Erdos699.NineTailGcd7_10_16
public import Erdos699.NineTailGcd7_11_14
public import Erdos699.NineTailGcd9_14_20

/-!
# Common factors and ordered edge proofs, block 1
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.TailPairs

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

theorem common1 : r1.seed.common :=
  common_from r1.seed HeightFactors.f1_2_2 (by decide +kernel)

def j1 : Joint := ⟨r1.seed, .one r1.left, .one r1.right⟩

theorem ready1 : j1.numeric 1000000 475000000 ∧ j1.seed.common :=
  ⟨⟨rfl, numeric1⟩, common1⟩

theorem edge1 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,7,750815,677601) :=
  holds_pair r1 hn hn14 numeric1 common1 750815 677601 (by decide +kernel)

theorem common2 : r2.seed.common :=
  common_from r2.seed TailFactors.f4_9_6 (by decide +kernel)

def j2 : Joint := ⟨r2.seed, .one r2.left, .one r2.right⟩

theorem ready2 : j2.numeric 1000000 475000000 ∧ j2.seed.common :=
  ⟨⟨rfl, numeric2⟩, common2⟩

theorem edge2 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,839915,677030) :=
  holds_swap (holds_pair r2 hn hn14 numeric2 common2 677030 839915 (by decide +kernel))

theorem common3 : r3.seed.common :=
  common_from r3.seed HeightFactors.f6_13_10 (by decide +kernel)

def j3 : Joint := ⟨r3.seed, .one r3.left, .one r3.right⟩

theorem ready3 : j3.numeric 1000000 475000000 ∧ j3.seed.common :=
  ⟨⟨rfl, numeric3⟩, common3⟩

theorem edge3 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,792665,704889) :=
  holds_swap (holds_pair r3 hn hn14 numeric3 common3 704889 792665 (by decide +kernel))

theorem common4 : r4.seed.common :=
  common_from r4.seed TailFactors.f6_20_25 (by decide +kernel)

def j4 : Joint := ⟨r4.seed, .one r4.left, .one r4.right⟩

theorem ready4 : j4.numeric 1000000 475000000 ∧ j4.seed.common :=
  ⟨⟨rfl, numeric4⟩, common4⟩

theorem edge4 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,831815,690751) :=
  holds_pair r4 hn hn14 numeric4 common4 831815 690751 (by decide +kernel)

theorem common5 : r5.seed.common :=
  common_from r5.seed TailFactors.f9_20_14 (by decide +kernel)

def j5 : Joint := ⟨r5.seed, .one r5.left, .one r5.right⟩

theorem ready5 : j5.numeric 1000000 475000000 ∧ j5.seed.common :=
  ⟨⟨rfl, numeric5⟩, common5⟩

theorem edge5 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,825065,691393) :=
  holds_swap (holds_pair r5 hn hn14 numeric5 common5 691393 825065 (by decide +kernel))

theorem common6 : r6.seed.common :=
  common_from r6.seed HeightFactors.f6_21_23 (by decide +kernel)

def j6 : Joint := ⟨r6.seed, .one r6.left, .one r6.right⟩

theorem ready6 : j6.numeric 1000000 475000000 ∧ j6.seed.common :=
  ⟨⟨rfl, numeric6⟩, common6⟩

theorem edge6 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,789965,723840) :=
  holds_pair r6 hn hn14 numeric6 common6 789965 723840 (by decide +kernel)

theorem common7 : r7.seed.common :=
  common_from r7.seed TailFactors.f7_11_14 (by decide +kernel)

def j7 : Joint := ⟨r7.seed, .one r7.left, .one r7.right⟩

theorem ready7 : j7.numeric 1000000 475000000 ∧ j7.seed.common :=
  ⟨⟨rfl, numeric7⟩, common7⟩

theorem edge7 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,7,857465,671431) :=
  holds_pair r7 hn hn14 numeric7 common7 857465 671431 (by decide +kernel)

theorem common8 : r8.seed.common :=
  common_from r8.seed TailFactors.f6_19_25 (by decide +kernel)

def j8 : Joint := ⟨r8.seed, .one r8.left, .one r8.right⟩

theorem ready8 : j8.numeric 1000000 475000000 ∧ j8.seed.common :=
  ⟨⟨rfl, numeric8⟩, common8⟩

theorem edge8 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,852065,681372) :=
  holds_pair r8 hn hn14 numeric8 common8 852065 681372 (by decide +kernel)

theorem common9 : r9.seed.common :=
  common_from r9.seed HeightFactors.f6_21_25 (by decide +kernel)

def j9 : Joint := ⟨r9.seed, .one r9.left, .one r9.right⟩

theorem ready9 : j9.numeric 1000000 475000000 ∧ j9.seed.common :=
  ⟨⟨rfl, numeric9⟩, common9⟩

theorem edge9 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,810215,702029) :=
  holds_pair r9 hn hn14 numeric9 common9 810215 702029 (by decide +kernel)

theorem common10 : r10.seed.common :=
  common_from r10.seed TailFactors.f4_13_16 (by decide +kernel)

def j10 : Joint := ⟨r10.seed, .one r10.left, .one r10.right⟩

theorem ready10 : j10.numeric 1000000 475000000 ∧ j10.seed.common :=
  ⟨⟨rfl, numeric10⟩, common10⟩

theorem edge10 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,823715,699258) :=
  holds_pair r10 hn hn14 numeric10 common10 823715 699258 (by decide +kernel)

theorem common11 : r11.seed.common :=
  common_from r11.seed TailFactors.f4_9_6 (by decide +kernel)

def j11 : Joint := ⟨r11.seed, .one r11.left, .one r11.right⟩

theorem ready11 : j11.numeric 1000000 475000000 ∧ j11.seed.common :=
  ⟨⟨rfl, numeric11⟩, common11⟩

theorem edge11 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,842615,676191) :=
  holds_swap (holds_pair r11 hn hn14 numeric11 common11 676191 842615 (by decide +kernel))

theorem common12 : r12.seed.common :=
  common_from r12.seed TailFactors.f10_15_21 (by decide +kernel)

def j12 : Joint := ⟨r12.seed, .one r12.left, .one r12.right⟩

theorem ready12 : j12.numeric 1000000 475000000 ∧ j12.seed.common :=
  ⟨⟨rfl, numeric12⟩, common12⟩

theorem edge12 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,7,876365,660285) :=
  holds_pair r12 hn hn14 numeric12 common12 876365 660285 (by decide +kernel)

theorem common13 : r13.seed.common :=
  common_from r13.seed TailFactors.f7_16_10 (by decide +kernel)

def j13 : Joint := ⟨r13.seed, .one r13.left, .one r13.right⟩

theorem ready13 : j13.numeric 1000000 475000000 ∧ j13.seed.common :=
  ⟨⟨rfl, numeric13⟩, common13⟩

theorem edge13 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,865565,668942) :=
  holds_swap (holds_pair r13 hn hn14 numeric13 common13 668942 865565 (by decide +kernel))

theorem common14 : r14.seed.common :=
  common_from r14.seed TailFactors.f4_13_16 (by decide +kernel)

def j14 : Joint := ⟨r14.seed, .one r14.left, .one r14.right⟩

theorem ready14 : j14.numeric 1000000 475000000 ∧ j14.seed.common :=
  ⟨⟨rfl, numeric14⟩, common14⟩

theorem edge14 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,827765,695891) :=
  holds_pair r14 hn hn14 numeric14 common14 827765 695891 (by decide +kernel)

theorem common15 : r15.seed.common :=
  common_from r15.seed TailFactors.f10_21_15 (by decide +kernel)

def j15 : Joint := ⟨r15.seed, .one r15.left, .one r15.right⟩

theorem ready15 : j15.numeric 1000000 475000000 ∧ j15.seed.common :=
  ⟨⟨rfl, numeric15⟩, common15⟩

theorem edge15 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,822365,699839) :=
  holds_swap (holds_pair r15 hn hn14 numeric15 common15 699839 822365 (by decide +kernel))

theorem common16 : r16.seed.common :=
  common_from r16.seed HeightFactors.f1_2_2 (by decide +kernel)

def j16 : Joint := ⟨r16.seed, .one r16.left, .one r16.right⟩

theorem ready16 : j16.numeric 1000000 475000000 ∧ j16.seed.common :=
  ⟨⟨rfl, numeric16⟩, common16⟩

theorem edge16 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,707615,710201) :=
  holds_swap (holds_pair r16 hn hn14 numeric16 common16 710201 707615 (by decide +kernel))

theorem common17 : r17.seed.common :=
  common_from r17.seed TailFactors.f10_21_15 (by decide +kernel)

def j17 : Joint := ⟨r17.seed, .one r17.left, .one r17.right⟩

theorem ready17 : j17.numeric 1000000 475000000 ∧ j17.seed.common :=
  ⟨⟨rfl, numeric17⟩, common17⟩

theorem edge17 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,823715,699346) :=
  holds_swap (holds_pair r17 hn hn14 numeric17 common17 699346 823715 (by decide +kernel))

theorem block1 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (2,7,750815,677601),
  (2,3,839915,677030),
  (2,3,792665,704889),
  (2,5,831815,690751),
  (2,3,825065,691393),
  (2,5,789965,723840),
  (2,7,857465,671431),
  (2,5,852065,681372),
  (2,5,810215,702029),
  (2,5,823715,699258),
  (2,3,842615,676191),
  (2,7,876365,660285),
  (2,3,865565,668942),
  (2,5,827765,695891),
  (2,3,822365,699839),
  (2,3,707615,710201),
  (2,3,823715,699346)] :=
  (holds_cons (edge1 hn hn14)
    (holds_cons (edge2 hn hn14)
    (holds_cons (edge3 hn hn14)
    (holds_cons (edge4 hn hn14)
    (holds_cons (edge5 hn hn14)
    (holds_cons (edge6 hn hn14)
    (holds_cons (edge7 hn hn14)
    (holds_cons (edge8 hn hn14)
    (holds_cons (edge9 hn hn14)
    (holds_cons (edge10 hn hn14)
    (holds_cons (edge11 hn hn14)
    (holds_cons (edge12 hn hn14)
    (holds_cons (edge13 hn hn14)
    (holds_cons (edge14 hn hn14)
    (holds_cons (edge15 hn hn14)
    (holds_cons (edge16 hn hn14)
    (holds_cons (edge17 hn hn14)
    holds_nil)))))))))))))))))

end Erdos699.Peaks.Nine.TailPairs
