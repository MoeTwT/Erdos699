module

public import Erdos699.FourteenEdgeLink
public import Erdos699.NineJoint
public import Erdos699.NinePairBoundsRows1
public import Erdos699.NineGcd2_6_9
public import Erdos699.NineGcd2_7_8
public import Erdos699.NineGcd3_3_5
public import Erdos699.NineGcd4_13_16
public import Erdos699.NineGcd5_7_11
public import Erdos699.NineGcd6_11_11
public import Erdos699.NineGcd6_7_10
public import Erdos699.NineGcd6_7_12
public import Erdos699.NineGcd6_8_11
public import Erdos699.NineGcd6_8_9
public import Erdos699.NineGcd7_10_14
public import Erdos699.NineGcd7_10_15
public import Erdos699.NineGcd7_9_18
public import Erdos699.NineGcd8_11_18

/-!
# Common factors and ordered edge proofs, block 1
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.PairBounds

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

theorem common1 : r1.seed.common :=
  common_from r1.seed Factors.f5_11_7 (by decide +kernel)

def j1 : Joint := ⟨r1.seed, .one r1.left, .one r1.right⟩

theorem ready1 : j1.numeric 1000000 100000000 ∧ j1.seed.common :=
  ⟨⟨rfl, numeric1⟩, common1⟩

theorem edge1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,872612,683272) :=
  holds_swap (holds_pair r1 hn hn14 numeric1 common1 683272 872612 (by decide +kernel))

theorem common2 : r2.seed.common :=
  common_from r2.seed Factors.f7_18_9 (by decide +kernel)

def j2 : Joint := ⟨r2.seed, .one r2.left, .one r2.right⟩

theorem ready2 : j2.numeric 1000000 100000000 ∧ j2.seed.common :=
  ⟨⟨rfl, numeric2⟩, common2⟩

theorem edge2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,902612,617533) :=
  holds_swap (holds_pair r2 hn hn14 numeric2 common2 617533 902612 (by decide +kernel))

theorem common3 : r3.seed.common :=
  common_from r3.seed Factors.f2_6_9 (by decide +kernel)

def j3 : Joint := ⟨r3.seed, .one r3.left, .one r3.right⟩

theorem ready3 : j3.numeric 1000000 100000000 ∧ j3.seed.common :=
  ⟨⟨rfl, numeric3⟩, common3⟩

theorem edge3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,885112,639951) :=
  holds_pair r3 hn hn14 numeric3 common3 885112 639951 (by decide +kernel)

theorem common4 : r4.seed.common :=
  common_from r4.seed Factors.f6_7_12 (by decide +kernel)

def j4 : Joint := ⟨r4.seed, .one r4.left, .one r4.right⟩

theorem ready4 : j4.numeric 1000000 100000000 ∧ j4.seed.common :=
  ⟨⟨rfl, numeric4⟩, common4⟩

theorem edge4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,787612,682979) :=
  holds_pair r4 hn hn14 numeric4 common4 787612 682979 (by decide +kernel)

theorem common5 : r5.seed.common :=
  common_from r5.seed Factors.f6_12_7 (by decide +kernel)

def j5 : Joint := ⟨r5.seed, .one r5.left, .one r5.right⟩

theorem ready5 : j5.numeric 1000000 100000000 ∧ j5.seed.common :=
  ⟨⟨rfl, numeric5⟩, common5⟩

theorem edge5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,875112,513939) :=
  holds_swap (holds_pair r5 hn hn14 numeric5 common5 513939 875112 (by decide +kernel))

theorem common6 : r6.seed.common :=
  common_from r6.seed Factors.f6_11_8 (by decide +kernel)

def j6 : Joint := ⟨r6.seed, .one r6.left, .one r6.right⟩

theorem ready6 : j6.numeric 1000000 100000000 ∧ j6.seed.common :=
  ⟨⟨rfl, numeric6⟩, common6⟩

theorem edge6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,822612,565526) :=
  holds_swap (holds_pair r6 hn hn14 numeric6 common6 565526 822612 (by decide +kernel))

theorem common7 : r7.seed.common :=
  common_from r7.seed Factors.f3_3_5 (by decide +kernel)

def j7 : Joint := ⟨r7.seed, .one r7.left, .one r7.right⟩

theorem ready7 : j7.numeric 1000000 100000000 ∧ j7.seed.common :=
  ⟨⟨rfl, numeric7⟩, common7⟩

theorem edge7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,677612,774780) :=
  holds_swap (holds_pair r7 hn hn14 numeric7 common7 774780 677612 (by decide +kernel))

theorem common8 : r8.seed.common :=
  common_from r8.seed Factors.f8_11_18 (by decide +kernel)

def j8 : Joint := ⟨r8.seed, .one r8.left, .one r8.right⟩

theorem ready8 : j8.numeric 1000000 100000000 ∧ j8.seed.common :=
  ⟨⟨rfl, numeric8⟩, common8⟩

theorem edge8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,632612,911987) :=
  holds_swap (holds_pair r8 hn hn14 numeric8 common8 911987 632612 (by decide +kernel))

theorem common9 : r9.seed.common :=
  common_from r9.seed Factors.f6_11_11 (by decide +kernel)

def j9 : Joint := ⟨r9.seed, .one r9.left, .one r9.right⟩

theorem ready9 : j9.numeric 1000000 100000000 ∧ j9.seed.common :=
  ⟨⟨rfl, numeric9⟩, common9⟩

theorem edge9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,625112,755098) :=
  holds_pair r9 hn hn14 numeric9 common9 625112 755098 (by decide +kernel)

theorem common10 : r10.seed.common :=
  common_from r10.seed Factors.f6_7_10 (by decide +kernel)

def j10 : Joint := ⟨r10.seed, .one r10.left, .one r10.right⟩

theorem ready10 : j10.numeric 1000000 100000000 ∧ j10.seed.common :=
  ⟨⟨rfl, numeric10⟩, common10⟩

theorem edge10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,702612,729019) :=
  holds_swap (holds_pair r10 hn hn14 numeric10 common10 729019 702612 (by decide +kernel))

theorem common11 : r11.seed.common :=
  common_from r11.seed Factors.f6_12_7 (by decide +kernel)

def j11 : Joint := ⟨r11.seed, .one r11.left, .one r11.right⟩

theorem ready11 : j11.numeric 1000000 100000000 ∧ j11.seed.common :=
  ⟨⟨rfl, numeric11⟩, common11⟩

theorem edge11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,860112,528407) :=
  holds_swap (holds_pair r11 hn hn14 numeric11 common11 528407 860112 (by decide +kernel))

theorem common12 : r12.seed.common :=
  common_from r12.seed Factors.f6_9_8 (by decide +kernel)

def j12 : Joint := ⟨r12.seed, .one r12.left, .one r12.right⟩

theorem ready12 : j12.numeric 1000000 100000000 ∧ j12.seed.common :=
  ⟨⟨rfl, numeric12⟩, common12⟩

theorem edge12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,797612,621239) :=
  holds_swap (holds_pair r12 hn hn14 numeric12 common12 621239 797612 (by decide +kernel))

theorem common13 : r13.seed.common :=
  common_from r13.seed Factors.f7_10_15 (by decide +kernel)

def j13 : Joint := ⟨r13.seed, .one r13.left, .one r13.right⟩

theorem ready13 : j13.numeric 1000000 100000000 ∧ j13.seed.common :=
  ⟨⟨rfl, numeric13⟩, common13⟩

theorem edge13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,642612,892273) :=
  holds_swap (holds_pair r13 hn hn14 numeric13 common13 892273 642612 (by decide +kernel))

theorem common14 : r14.seed.common :=
  common_from r14.seed Factors.f7_14_10 (by decide +kernel)

def j14 : Joint := ⟨r14.seed, .one r14.left, .one r14.right⟩

theorem ready14 : j14.numeric 1000000 100000000 ∧ j14.seed.common :=
  ⟨⟨rfl, numeric14⟩, common14⟩

theorem edge14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,567612,861464) :=
  holds_pair r14 hn hn14 numeric14 common14 567612 861464 (by decide +kernel)

theorem common15 : r15.seed.common :=
  common_from r15.seed Factors.f6_8_11 (by decide +kernel)

def j15 : Joint := ⟨r15.seed, .one r15.left, .one r15.right⟩

theorem ready15 : j15.numeric 1000000 100000000 ∧ j15.seed.common :=
  ⟨⟨rfl, numeric15⟩, common15⟩

theorem edge15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,737612,731078) :=
  holds_pair r15 hn hn14 numeric15 common15 737612 731078 (by decide +kernel)

theorem common16 : r16.seed.common :=
  common_from r16.seed Factors.f6_9_8 (by decide +kernel)

def j16 : Joint := ⟨r16.seed, .one r16.left, .one r16.right⟩

theorem ready16 : j16.numeric 1000000 100000000 ∧ j16.seed.common :=
  ⟨⟨rfl, numeric16⟩, common16⟩

theorem edge16 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,815112,612926) :=
  holds_swap (holds_pair r16 hn hn14 numeric16 common16 612926 815112 (by decide +kernel))

theorem common17 : r17.seed.common :=
  common_from r17.seed Factors.f6_9_8 (by decide +kernel)

def j17 : Joint := ⟨r17.seed, .one r17.left, .one r17.right⟩

theorem ready17 : j17.numeric 1000000 100000000 ∧ j17.seed.common :=
  ⟨⟨rfl, numeric17⟩, common17⟩

theorem edge17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,810112,615301) :=
  holds_swap (holds_pair r17 hn hn14 numeric17 common17 615301 810112 (by decide +kernel))

theorem common18 : r18.seed.common :=
  common_from r18.seed Factors.f7_15_10 (by decide +kernel)

def j18 : Joint := ⟨r18.seed, .one r18.left, .one r18.right⟩

theorem ready18 : j18.numeric 1000000 100000000 ∧ j18.seed.common :=
  ⟨⟨rfl, numeric18⟩, common18⟩

theorem edge18 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,852612,690509) :=
  holds_swap (holds_pair r18 hn hn14 numeric18 common18 690509 852612 (by decide +kernel))

theorem common19 : r19.seed.common :=
  common_from r19.seed Factors.f2_7_8 (by decide +kernel)

def j19 : Joint := ⟨r19.seed, .one r19.left, .one r19.right⟩

theorem ready19 : j19.numeric 1000000 100000000 ∧ j19.seed.common :=
  ⟨⟨rfl, numeric19⟩, common19⟩

theorem edge19 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,800112,714513) :=
  holds_pair r19 hn hn14 numeric19 common19 800112 714513 (by decide +kernel)

theorem common20 : r20.seed.common :=
  common_from r20.seed Factors.f7_14_10 (by decide +kernel)

def j20 : Joint := ⟨r20.seed, .one r20.left, .one r20.right⟩

theorem ready20 : j20.numeric 1000000 100000000 ∧ j20.seed.common :=
  ⟨⟨rfl, numeric20⟩, common20⟩

theorem edge20 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,837612,707622) :=
  holds_swap (holds_pair r20 hn hn14 numeric20 common20 707622 837612 (by decide +kernel))

theorem common21 : r21.seed.common :=
  common_from r21.seed Factors.f4_13_16 (by decide +kernel)

def j21 : Joint := ⟨r21.seed, .one r21.left, .one r21.right⟩

theorem ready21 : j21.numeric 1000000 100000000 ∧ j21.seed.common :=
  ⟨⟨rfl, numeric21⟩, common21⟩

theorem edge21 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,827612,699956) :=
  holds_pair r21 hn hn14 numeric21 common21 827612 699956 (by decide +kernel)

theorem common22 : r22.seed.common :=
  common_from r22.seed Factors.f7_14_10 (by decide +kernel)

def j22 : Joint := ⟨r22.seed, .one r22.left, .one r22.right⟩

theorem ready22 : j22.numeric 1000000 100000000 ∧ j22.seed.common :=
  ⟨⟨rfl, numeric22⟩, common22⟩

theorem edge22 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,842612,705876) :=
  holds_swap (holds_pair r22 hn hn14 numeric22 common22 705876 842612 (by decide +kernel))

theorem common23 : r23.seed.common :=
  common_from r23.seed Factors.f4_13_16 (by decide +kernel)

def j23 : Joint := ⟨r23.seed, .one r23.left, .one r23.right⟩

theorem ready23 : j23.numeric 1000000 100000000 ∧ j23.seed.common :=
  ⟨⟨rfl, numeric23⟩, common23⟩

theorem edge23 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,835112,697474) :=
  holds_pair r23 hn hn14 numeric23 common23 835112 697474 (by decide +kernel)

theorem common24 : r24.seed.common :=
  common_from r24.seed Factors.f8_18_11 (by decide +kernel)

def j24 : Joint := ⟨r24.seed, .one r24.left, .one r24.right⟩

theorem ready24 : j24.numeric 1000000 100000000 ∧ j24.seed.common :=
  ⟨⟨rfl, numeric24⟩, common24⟩

theorem edge24 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,880112,677164) :=
  holds_swap (holds_pair r24 hn hn14 numeric24 common24 677164 880112 (by decide +kernel))

theorem block1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (2,3,872612,683272),
  (2,3,902612,617533),
  (2,5,885112,639951),
  (5,7,787612,682979),
  (3,5,875112,513939),
  (3,5,822612,565526),
  (3,5,677612,774780),
  (2,3,632612,911987),
  (5,7,625112,755098),
  (3,5,702612,729019),
  (3,5,860112,528407),
  (3,5,797612,621239),
  (2,3,642612,892273),
  (5,7,567612,861464),
  (5,7,737612,731078),
  (3,5,815112,612926),
  (3,5,810112,615301),
  (2,3,852612,690509),
  (2,5,800112,714513),
  (2,3,837612,707622),
  (2,5,827612,699956),
  (2,3,842612,705876),
  (2,5,835112,697474),
  (2,3,880112,677164)] :=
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
    (holds_cons (edge19 hn hn14)
    (holds_cons (edge20 hn hn14)
    (holds_cons (edge21 hn hn14)
    (holds_cons (edge22 hn hn14)
    (holds_cons (edge23 hn hn14)
    (holds_cons (edge24 hn hn14)
    holds_nil))))))))))))))))))))))))

end Erdos699.Peaks.Nine.PairBounds
