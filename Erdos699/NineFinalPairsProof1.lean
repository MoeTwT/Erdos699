module

public import Erdos699.FourteenEdgeLink
public import Erdos699.NineJoint
public import Erdos699.NineFinalPairsRows1
public import Erdos699.NineFinalGcd16_55_67
public import Erdos699.NineFinalGcd1_2_2
public import Erdos699.NineFinalGcd20_73_83
public import Erdos699.NineFinalGcd23_36_50
public import Erdos699.NineFinalGcd35_55_76
public import Erdos699.NineFinalGcd7_25_29
public import Erdos699.NineHeightGcd6_10_13
public import Erdos699.NineHeightGcd6_21_23
public import Erdos699.NineHeightGcd6_21_25
public import Erdos699.NineTailGcd4_6_9
public import Erdos699.NineTailGcd5_8_10
public import Erdos699.NineTailGcd6_18_25
public import Erdos699.NineTailGcd6_19_25
public import Erdos699.NineTailGcd6_20_25
public import Erdos699.NineTailGcd9_14_20

/-!
# Common factors and ordered edge proofs, block 1
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.FinalPairs

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

theorem common1 : r1.seed.common :=
  common_from r1.seed FinalFactors.f1_2_2 (by decide +kernel)

def j1 : Joint := ⟨r1.seed, .one r1.left, .one r1.right⟩

theorem ready1 : j1.numeric 1000000 475000000 ∧ j1.seed.common :=
  ⟨⟨rfl, numeric1⟩, common1⟩

theorem edge1 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,7,750365,677301) :=
  holds_pair r1 hn hn14 numeric1 common1 750365 677301 (by decide +kernel)

theorem common2 : r2.seed.common :=
  common_from r2.seed TailFactors.f4_9_6 (by decide +kernel)

def j2 : Joint := ⟨r2.seed, .one r2.left, .one r2.right⟩

theorem ready2 : j2.numeric 1000000 475000000 ∧ j2.seed.common :=
  ⟨⟨rfl, numeric2⟩, common2⟩

theorem edge2 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,840065,676972) :=
  holds_swap (holds_pair r2 hn hn14 numeric2 common2 676972 840065 (by decide +kernel))

theorem common3 : r3.seed.common :=
  common_from r3.seed HeightFactors.f6_13_10 (by decide +kernel)

def j3 : Joint := ⟨r3.seed, .one r3.left, .one r3.right⟩

theorem ready3 : j3.numeric 1000000 475000000 ∧ j3.seed.common :=
  ⟨⟨rfl, numeric3⟩, common3⟩

theorem edge3 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,792455,704961) :=
  holds_swap (holds_pair r3 hn hn14 numeric3 common3 704961 792455 (by decide +kernel))

theorem common4 : r4.seed.common :=
  common_from r4.seed TailFactors.f6_20_25 (by decide +kernel)

def j4 : Joint := ⟨r4.seed, .one r4.left, .one r4.right⟩

theorem ready4 : j4.numeric 1000000 475000000 ∧ j4.seed.common :=
  ⟨⟨rfl, numeric4⟩, common4⟩

theorem edge4 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,831785,690751) :=
  holds_pair r4 hn hn14 numeric4 common4 831785 690751 (by decide +kernel)

theorem common5 : r5.seed.common :=
  common_from r5.seed FinalFactors.f23_50_36 (by decide +kernel)

def j5 : Joint := ⟨r5.seed, .one r5.left, .one r5.right⟩

theorem ready5 : j5.numeric 1000000 475000000 ∧ j5.seed.common :=
  ⟨⟨rfl, numeric5⟩, common5⟩

theorem edge5 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,820055,699495) :=
  holds_swap (holds_pair r5 hn hn14 numeric5 common5 699495 820055 (by decide +kernel))

theorem common6 : r6.seed.common :=
  common_from r6.seed FinalFactors.f20_73_83 (by decide +kernel)

def j6 : Joint := ⟨r6.seed, .one r6.left, .one r6.right⟩

theorem ready6 : j6.numeric 1000000 475000000 ∧ j6.seed.common :=
  ⟨⟨rfl, numeric6⟩, common6⟩

theorem edge6 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,793835,712448) :=
  holds_pair r6 hn hn14 numeric6 common6 793835 712448 (by decide +kernel)

theorem common7 : r7.seed.common :=
  common_from r7.seed TailFactors.f9_20_14 (by decide +kernel)

def j7 : Joint := ⟨r7.seed, .one r7.left, .one r7.right⟩

theorem ready7 : j7.numeric 1000000 475000000 ∧ j7.seed.common :=
  ⟨⟨rfl, numeric7⟩, common7⟩

theorem edge7 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,825575,691393) :=
  holds_swap (holds_pair r7 hn hn14 numeric7 common7 691393 825575 (by decide +kernel))

theorem common8 : r8.seed.common :=
  common_from r8.seed TailFactors.f5_8_10 (by decide +kernel)

def j8 : Joint := ⟨r8.seed, .one r8.left, .one r8.right⟩

theorem ready8 : j8.numeric 1000000 475000000 ∧ j8.seed.common :=
  ⟨⟨rfl, numeric8⟩, common8⟩

theorem edge8 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,7,849035,672481) :=
  holds_pair r8 hn hn14 numeric8 common8 849035 672481 (by decide +kernel)

theorem common9 : r9.seed.common :=
  common_from r9.seed HeightFactors.f6_21_23 (by decide +kernel)

def j9 : Joint := ⟨r9.seed, .one r9.left, .one r9.right⟩

theorem ready9 : j9.numeric 1000000 475000000 ∧ j9.seed.common :=
  ⟨⟨rfl, numeric9⟩, common9⟩

theorem edge9 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,791765,723211) :=
  holds_pair r9 hn hn14 numeric9 common9 791765 723211 (by decide +kernel)

theorem common10 : r10.seed.common :=
  common_from r10.seed FinalFactors.f16_55_67 (by decide +kernel)

def j10 : Joint := ⟨r10.seed, .one r10.left, .one r10.right⟩

theorem ready10 : j10.numeric 1000000 475000000 ∧ j10.seed.common :=
  ⟨⟨rfl, numeric10⟩, common10⟩

theorem edge10 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,819365,697465) :=
  holds_pair r10 hn hn14 numeric10 common10 819365 697465 (by decide +kernel)

theorem common11 : r11.seed.common :=
  common_from r11.seed FinalFactors.f7_25_29 (by decide +kernel)

def j11 : Joint := ⟨r11.seed, .one r11.left, .one r11.right⟩

theorem ready11 : j11.numeric 1000000 475000000 ∧ j11.seed.common :=
  ⟨⟨rfl, numeric11⟩, common11⟩

theorem edge11 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,801425,708667) :=
  holds_pair r11 hn hn14 numeric11 common11 801425 708667 (by decide +kernel)

theorem common12 : r12.seed.common :=
  common_from r12.seed TailFactors.f4_9_6 (by decide +kernel)

def j12 : Joint := ⟨r12.seed, .one r12.left, .one r12.right⟩

theorem ready12 : j12.numeric 1000000 475000000 ∧ j12.seed.common :=
  ⟨⟨rfl, numeric12⟩, common12⟩

theorem edge12 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,835235,678830) :=
  holds_swap (holds_pair r12 hn hn14 numeric12 common12 678830 835235 (by decide +kernel))

theorem common13 : r13.seed.common :=
  common_from r13.seed FinalFactors.f1_2_2 (by decide +kernel)

def j13 : Joint := ⟨r13.seed, .one r13.left, .one r13.right⟩

theorem ready13 : j13.numeric 1000000 475000000 ∧ j13.seed.common :=
  ⟨⟨rfl, numeric13⟩, common13⟩

theorem edge13 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,707585,709918) :=
  holds_swap (holds_pair r13 hn hn14 numeric13 common13 709918 707585 (by decide +kernel))

theorem common14 : r14.seed.common :=
  common_from r14.seed TailFactors.f6_19_25 (by decide +kernel)

def j14 : Joint := ⟨r14.seed, .one r14.left, .one r14.right⟩

theorem ready14 : j14.numeric 1000000 475000000 ∧ j14.seed.common :=
  ⟨⟨rfl, numeric14⟩, common14⟩

theorem edge14 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,851105,681731) :=
  holds_pair r14 hn hn14 numeric14 common14 851105 681731 (by decide +kernel)

theorem common15 : r15.seed.common :=
  common_from r15.seed FinalFactors.f35_76_55 (by decide +kernel)

def j15 : Joint := ⟨r15.seed, .one r15.left, .one r15.right⟩

theorem ready15 : j15.numeric 1000000 475000000 ∧ j15.seed.common :=
  ⟨⟨rfl, numeric15⟩, common15⟩

theorem edge15 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,818675,700938) :=
  holds_swap (holds_pair r15 hn hn14 numeric15 common15 700938 818675 (by decide +kernel))

theorem common16 : r16.seed.common :=
  common_from r16.seed TailFactors.f6_18_25 (by decide +kernel)

def j16 : Joint := ⟨r16.seed, .one r16.left, .one r16.right⟩

theorem ready16 : j16.numeric 1000000 475000000 ∧ j16.seed.common :=
  ⟨⟨rfl, numeric16⟩, common16⟩

theorem edge16 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,862835,672092) :=
  holds_pair r16 hn hn14 numeric16 common16 862835 672092 (by decide +kernel)

theorem common17 : r17.seed.common :=
  common_from r17.seed HeightFactors.f6_21_23 (by decide +kernel)

def j17 : Joint := ⟨r17.seed, .one r17.left, .one r17.right⟩

theorem ready17 : j17.numeric 1000000 475000000 ∧ j17.seed.common :=
  ⟨⟨rfl, numeric17⟩, common17⟩

theorem edge17 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,789005,724176) :=
  holds_pair r17 hn hn14 numeric17 common17 789005 724176 (by decide +kernel)

theorem common18 : r18.seed.common :=
  common_from r18.seed HeightFactors.f6_21_25 (by decide +kernel)

def j18 : Joint := ⟨r18.seed, .one r18.left, .one r18.right⟩

theorem ready18 : j18.numeric 1000000 475000000 ∧ j18.seed.common :=
  ⟨⟨rfl, numeric18⟩, common18⟩

theorem edge18 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,810395,701963) :=
  holds_pair r18 hn hn14 numeric18 common18 810395 701963 (by decide +kernel)

theorem block1 {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (2,7,750365,677301),
  (2,3,840065,676972),
  (2,3,792455,704961),
  (2,5,831785,690751),
  (2,3,820055,699495),
  (2,5,793835,712448),
  (2,3,825575,691393),
  (2,7,849035,672481),
  (2,5,791765,723211),
  (2,5,819365,697465),
  (2,5,801425,708667),
  (2,3,835235,678830),
  (2,3,707585,709918),
  (2,5,851105,681731),
  (2,3,818675,700938),
  (2,5,862835,672092),
  (2,5,789005,724176),
  (2,5,810395,701963)] :=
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
    (holds_cons (edge18 hn hn14)
    holds_nil))))))))))))))))))

end Erdos699.Peaks.Nine.FinalPairs
