module

public import Erdos699.FourteenEdgeLink
public import Erdos699.NineJoint
public import Erdos699.NinePairBoundsRows3
public import Erdos699.NineGcd2_6_9
public import Erdos699.NineGcd2_7_8
public import Erdos699.NineGcd3_3_5
public import Erdos699.NineGcd4_15_15
public import Erdos699.NineGcd6_7_12
public import Erdos699.NineGcd6_8_11
public import Erdos699.NineGcd6_8_9

/-!
# Common factors and ordered edge proofs, block 3
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.PairBounds

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

theorem common49 : r49.seed.common :=
  common_from r49.seed Factors.f4_15_15 (by decide +kernel)

def j49 : Joint := ⟨r49.seed, .one r49.left, .one r49.right⟩

theorem ready49 : j49.numeric 1000000 100000000 ∧ j49.seed.common :=
  ⟨⟨rfl, numeric49⟩, common49⟩

theorem edge49 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,747612,743221) :=
  holds_pair r49 hn hn14 numeric49 common49 747612 743221 (by decide +kernel)

theorem common50 : r50.seed.common :=
  common_from r50.seed Factors.f6_7_12 (by decide +kernel)

def j50 : Joint := ⟨r50.seed, .one r50.left, .one r50.right⟩

theorem ready50 : j50.numeric 1000000 100000000 ∧ j50.seed.common :=
  ⟨⟨rfl, numeric50⟩, common50⟩

theorem edge50 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,795112,680245) :=
  holds_pair r50 hn hn14 numeric50 common50 795112 680245 (by decide +kernel)

theorem common51 : r51.seed.common :=
  common_from r51.seed Factors.f7_6_12 (by decide +kernel)

def j51 : Joint := ⟨r51.seed, .one r51.left, .one r51.right⟩

theorem ready51 : j51.numeric 1000000 100000000 ∧ j51.seed.common :=
  ⟨⟨rfl, numeric51⟩, common51⟩

theorem edge51 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,660112,809610) :=
  holds_swap (holds_pair r51 hn hn14 numeric51 common51 809610 660112 (by decide +kernel))

theorem common52 : r52.seed.common :=
  common_from r52.seed Factors.f2_8_7 (by decide +kernel)

def j52 : Joint := ⟨r52.seed, .one r52.left, .one r52.right⟩

theorem ready52 : j52.numeric 1000000 100000000 ∧ j52.seed.common :=
  ⟨⟨rfl, numeric52⟩, common52⟩

theorem edge52 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,720112,794565) :=
  holds_pair r52 hn hn14 numeric52 common52 720112 794565 (by decide +kernel)

theorem common53 : r53.seed.common :=
  common_from r53.seed Factors.f6_9_8 (by decide +kernel)

def j53 : Joint := ⟨r53.seed, .one r53.left, .one r53.right⟩

theorem ready53 : j53.numeric 1000000 100000000 ∧ j53.seed.common :=
  ⟨⟨rfl, numeric53⟩, common53⟩

theorem edge53 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,817612,611738) :=
  holds_swap (holds_pair r53 hn hn14 numeric53 common53 611738 817612 (by decide +kernel))

theorem common54 : r54.seed.common :=
  common_from r54.seed Factors.f6_8_11 (by decide +kernel)

def j54 : Joint := ⟨r54.seed, .one r54.left, .one r54.right⟩

theorem ready54 : j54.numeric 1000000 100000000 ∧ j54.seed.common :=
  ⟨⟨rfl, numeric54⟩, common54⟩

theorem edge54 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,745112,728342) :=
  holds_pair r54 hn hn14 numeric54 common54 745112 728342 (by decide +kernel)

theorem common55 : r55.seed.common :=
  common_from r55.seed Factors.f3_3_5 (by decide +kernel)

def j55 : Joint := ⟨r55.seed, .one r55.left, .one r55.right⟩

theorem ready55 : j55.numeric 1000000 100000000 ∧ j55.seed.common :=
  ⟨⟨rfl, numeric55⟩, common55⟩

theorem edge55 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,685112,761390) :=
  holds_swap (holds_pair r55 hn hn14 numeric55 common55 761390 685112 (by decide +kernel))

theorem common56 : r56.seed.common :=
  common_from r56.seed Factors.f4_15_15 (by decide +kernel)

def j56 : Joint := ⟨r56.seed, .one r56.left, .one r56.right⟩

theorem ready56 : j56.numeric 1000000 100000000 ∧ j56.seed.common :=
  ⟨⟨rfl, numeric56⟩, common56⟩

theorem edge56 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,750112,742362) :=
  holds_pair r56 hn hn14 numeric56 common56 750112 742362 (by decide +kernel)

theorem common57 : r57.seed.common :=
  common_from r57.seed Factors.f3_3_5 (by decide +kernel)

def j57 : Joint := ⟨r57.seed, .one r57.left, .one r57.right⟩

theorem ready57 : j57.numeric 1000000 100000000 ∧ j57.seed.common :=
  ⟨⟨rfl, numeric57⟩, common57⟩

theorem edge57 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,675112,780785) :=
  holds_swap (holds_pair r57 hn hn14 numeric57 common57 780785 675112 (by decide +kernel))

theorem common58 : r58.seed.common :=
  common_from r58.seed Factors.f7_6_12 (by decide +kernel)

def j58 : Joint := ⟨r58.seed, .one r58.left, .one r58.right⟩

theorem ready58 : j58.numeric 1000000 100000000 ∧ j58.seed.common :=
  ⟨⟨rfl, numeric58⟩, common58⟩

theorem edge58 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,652612,827467) :=
  holds_swap (holds_pair r58 hn hn14 numeric58 common58 827467 652612 (by decide +kernel))

theorem common59 : r59.seed.common :=
  common_one r59.seed rfl

def j59 : Joint := ⟨r59.seed, .one r59.left, .one r59.right⟩

theorem ready59 : j59.numeric 1000000 100000000 ∧ j59.seed.common :=
  ⟨⟨rfl, numeric59⟩, common59⟩

theorem edge59 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,692612,863798) :=
  holds_pair r59 hn hn14 numeric59 common59 692612 863798 (by decide +kernel)

theorem common60 : r60.seed.common :=
  common_from r60.seed Factors.f2_9_6 (by decide +kernel)

def j60 : Joint := ⟨r60.seed, .one r60.left, .one r60.right⟩

theorem ready60 : j60.numeric 1000000 100000000 ∧ j60.seed.common :=
  ⟨⟨rfl, numeric60⟩, common60⟩

theorem edge60 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,647612,880894) :=
  holds_pair r60 hn hn14 numeric60 common60 647612 880894 (by decide +kernel)

theorem block3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (2,5,747612,743221),
  (5,7,795112,680245),
  (3,5,660112,809610),
  (2,5,720112,794565),
  (3,5,817612,611738),
  (5,7,745112,728342),
  (3,5,685112,761390),
  (2,5,750112,742362),
  (3,5,675112,780785),
  (3,5,652612,827467),
  (2,5,692612,863798),
  (2,5,647612,880894)] :=
  (holds_cons (edge49 hn hn14)
    (holds_cons (edge50 hn hn14)
    (holds_cons (edge51 hn hn14)
    (holds_cons (edge52 hn hn14)
    (holds_cons (edge53 hn hn14)
    (holds_cons (edge54 hn hn14)
    (holds_cons (edge55 hn hn14)
    (holds_cons (edge56 hn hn14)
    (holds_cons (edge57 hn hn14)
    (holds_cons (edge58 hn hn14)
    (holds_cons (edge59 hn hn14)
    (holds_cons (edge60 hn hn14)
    holds_nil))))))))))))

end Erdos699.Peaks.Nine.PairBounds
