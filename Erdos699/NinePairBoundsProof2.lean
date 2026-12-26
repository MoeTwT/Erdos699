module

public import Erdos699.FourteenEdgeLink
public import Erdos699.NineJoint
public import Erdos699.NinePairBoundsRows2
public import Erdos699.FourteenGcd7_10_16
public import Erdos699.NineGcd2_7_8
public import Erdos699.NineGcd3_10_12
public import Erdos699.NineGcd3_3_5
public import Erdos699.NineGcd3_4_4
public import Erdos699.NineGcd5_7_11
public import Erdos699.NineGcd6_7_10
public import Erdos699.NineGcd6_7_12
public import Erdos699.NineGcd6_8_11
public import Erdos699.NineGcd6_8_9
public import Erdos699.NineGcd7_10_14
public import Erdos699.NineGcd7_10_15
public import Erdos699.NineGcd7_9_18

/-!
# Common factors and ordered edge proofs, block 2
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.PairBounds

open Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

theorem common25 : r25.seed.common :=
  common_from r25.seed Factors.f7_14_10 (by decide +kernel)

def j25 : Joint := ⟨r25.seed, .one r25.left, .one r25.right⟩

theorem ready25 : j25.numeric 1000000 100000000 ∧ j25.seed.common :=
  ⟨⟨rfl, numeric25⟩, common25⟩

theorem edge25 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,832612,709368) :=
  holds_swap (holds_pair r25 hn hn14 numeric25 common25 709368 832612 (by decide +kernel))

theorem common26 : r26.seed.common :=
  common_from r26.seed Factors.f7_15_10 (by decide +kernel)

def j26 : Joint := ⟨r26.seed, .one r26.left, .one r26.right⟩

theorem ready26 : j26.numeric 1000000 100000000 ∧ j26.seed.common :=
  ⟨⟨rfl, numeric26⟩, common26⟩

theorem edge26 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,845112,704508) :=
  holds_swap (holds_pair r26 hn hn14 numeric26 common26 704508 845112 (by decide +kernel))

theorem common27 : r27.seed.common :=
  common_from r27.seed Factors.f3_10_12 (by decide +kernel)

def j27 : Joint := ⟨r27.seed, .one r27.left, .one r27.right⟩

theorem ready27 : j27.numeric 1000000 100000000 ∧ j27.seed.common :=
  ⟨⟨rfl, numeric27⟩, common27⟩

theorem edge27 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,820112,704908) :=
  holds_pair r27 hn hn14 numeric27 common27 820112 704908 (by decide +kernel)

theorem common28 : r28.seed.common :=
  common_from r28.seed Factors.f7_15_10 (by decide +kernel)

def j28 : Joint := ⟨r28.seed, .one r28.left, .one r28.right⟩

theorem ready28 : j28.numeric 1000000 100000000 ∧ j28.seed.common :=
  ⟨⟨rfl, numeric28⟩, common28⟩

theorem edge28 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,847612,693147) :=
  holds_swap (holds_pair r28 hn hn14 numeric28 common28 693147 847612 (by decide +kernel))

theorem common29 : r29.seed.common :=
  common_from r29.seed Factors.f6_7_10 (by decide +kernel)

def j29 : Joint := ⟨r29.seed, .one r29.left, .one r29.right⟩

theorem ready29 : j29.numeric 1000000 100000000 ∧ j29.seed.common :=
  ⟨⟨rfl, numeric29⟩, common29⟩

theorem edge29 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,710112,723123) :=
  holds_swap (holds_pair r29 hn hn14 numeric29 common29 723123 710112 (by decide +kernel))

theorem common30 : r30.seed.common :=
  common_from r30.seed Factors.f6_7_10 (by decide +kernel)

def j30 : Joint := ⟨r30.seed, .one r30.left, .one r30.right⟩

theorem ready30 : j30.numeric 1000000 100000000 ∧ j30.seed.common :=
  ⟨⟨rfl, numeric30⟩, common30⟩

theorem edge30 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,705112,725017) :=
  holds_swap (holds_pair r30 hn hn14 numeric30 common30 725017 705112 (by decide +kernel))

theorem common31 : r31.seed.common :=
  common_from r31.seed Factors.f2_7_8 (by decide +kernel)

def j31 : Joint := ⟨r31.seed, .one r31.left, .one r31.right⟩

theorem ready31 : j31.numeric 1000000 100000000 ∧ j31.seed.common :=
  ⟨⟨rfl, numeric31⟩, common31⟩

theorem edge31 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,5,805112,713065) :=
  holds_pair r31 hn hn14 numeric31 common31 805112 713065 (by decide +kernel)

theorem common32 : r32.seed.common :=
  common_from r32.seed Factors.f7_15_10 (by decide +kernel)

def j32 : Joint := ⟨r32.seed, .one r32.left, .one r32.right⟩

theorem ready32 : j32.numeric 1000000 100000000 ∧ j32.seed.common :=
  ⟨⟨rfl, numeric32⟩, common32⟩

theorem edge32 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,555112,864966) :=
  holds_pair r32 hn hn14 numeric32 common32 555112 864966 (by decide +kernel)

theorem common33 : r33.seed.common :=
  common_from r33.seed Factors.f7_14_10 (by decide +kernel)

def j33 : Joint := ⟨r33.seed, .one r33.left, .one r33.right⟩

theorem ready33 : j33.numeric 1000000 100000000 ∧ j33.seed.common :=
  ⟨⟨rfl, numeric33⟩, common33⟩

theorem edge33 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,835112,708495) :=
  holds_swap (holds_pair r33 hn hn14 numeric33 common33 708495 835112 (by decide +kernel))

theorem common34 : r34.seed.common :=
  common_from r34.seed Factors.f7_16_10 (by decide +kernel)

def j34 : Joint := ⟨r34.seed, .one r34.left, .one r34.right⟩

theorem ready34 : j34.numeric 1000000 100000000 ∧ j34.seed.common :=
  ⟨⟨rfl, numeric34⟩, common34⟩

theorem edge34 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,535112,878824) :=
  holds_pair r34 hn hn14 numeric34 common34 535112 878824 (by decide +kernel)

theorem common35 : r35.seed.common :=
  common_from r35.seed Factors.f3_4_4 (by decide +kernel)

def j35 : Joint := ⟨r35.seed, .one r35.left, .one r35.right⟩

theorem ready35 : j35.numeric 1000000 100000000 ∧ j35.seed.common :=
  ⟨⟨rfl, numeric35⟩, common35⟩

theorem edge35 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,7,645112,891587) :=
  holds_swap (holds_pair r35 hn hn14 numeric35 common35 891587 645112 (by decide +kernel))

theorem common36 : r36.seed.common :=
  common_from r36.seed Factors.f6_12_7 (by decide +kernel)

def j36 : Joint := ⟨r36.seed, .one r36.left, .one r36.right⟩

theorem ready36 : j36.numeric 1000000 100000000 ∧ j36.seed.common :=
  ⟨⟨rfl, numeric36⟩, common36⟩

theorem edge36 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,862612,520884) :=
  holds_swap (holds_pair r36 hn hn14 numeric36 common36 520884 862612 (by decide +kernel))

theorem common37 : r37.seed.common :=
  common_from r37.seed Factors.f7_18_9 (by decide +kernel)

def j37 : Joint := ⟨r37.seed, .one r37.left, .one r37.right⟩

theorem ready37 : j37.numeric 1000000 100000000 ∧ j37.seed.common :=
  ⟨⟨rfl, numeric37⟩, common37⟩

theorem edge37 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,490112,908023) :=
  holds_pair r37 hn hn14 numeric37 common37 490112 908023 (by decide +kernel)

theorem common38 : r38.seed.common :=
  common_from r38.seed Factors.f7_10_15 (by decide +kernel)

def j38 : Joint := ⟨r38.seed, .one r38.left, .one r38.right⟩

theorem ready38 : j38.numeric 1000000 100000000 ∧ j38.seed.common :=
  ⟨⟨rfl, numeric38⟩, common38⟩

theorem edge38 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,645112,886034) :=
  holds_swap (holds_pair r38 hn hn14 numeric38 common38 886034 645112 (by decide +kernel))

theorem common39 : r39.seed.common :=
  common_from r39.seed Factors.f7_14_10 (by decide +kernel)

def j39 : Joint := ⟨r39.seed, .one r39.left, .one r39.right⟩

theorem ready39 : j39.numeric 1000000 100000000 ∧ j39.seed.common :=
  ⟨⟨rfl, numeric39⟩, common39⟩

theorem edge39 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,572612,853330) :=
  holds_pair r39 hn hn14 numeric39 common39 572612 853330 (by decide +kernel)

theorem common40 : r40.seed.common :=
  common_from r40.seed Factors.f5_11_7 (by decide +kernel)

def j40 : Joint := ⟨r40.seed, .one r40.left, .one r40.right⟩

theorem ready40 : j40.numeric 1000000 100000000 ∧ j40.seed.common :=
  ⟨⟨rfl, numeric40⟩, common40⟩

theorem edge40 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,875112,682904) :=
  holds_swap (holds_pair r40 hn hn14 numeric40 common40 682904 875112 (by decide +kernel))

theorem common41 : r41.seed.common :=
  common_from r41.seed Factors.f6_9_8 (by decide +kernel)

def j41 : Joint := ⟨r41.seed, .one r41.left, .one r41.right⟩

theorem ready41 : j41.numeric 1000000 100000000 ∧ j41.seed.common :=
  ⟨⟨rfl, numeric41⟩, common41⟩

theorem edge41 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,812612,614113) :=
  holds_swap (holds_pair r41 hn hn14 numeric41 common41 614113 812612 (by decide +kernel))

theorem common42 : r42.seed.common :=
  common_from r42.seed Factors.f5_11_7 (by decide +kernel)

def j42 : Joint := ⟨r42.seed, .one r42.left, .one r42.right⟩

theorem ready42 : j42.numeric 1000000 100000000 ∧ j42.seed.common :=
  ⟨⟨rfl, numeric42⟩, common42⟩

theorem edge42 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (2,3,867612,685087) :=
  holds_swap (holds_pair r42 hn hn14 numeric42 common42 685087 867612 (by decide +kernel))

theorem common43 : r43.seed.common :=
  common_from r43.seed Factors.f6_9_8 (by decide +kernel)

def j43 : Joint := ⟨r43.seed, .one r43.left, .one r43.right⟩

theorem ready43 : j43.numeric 1000000 100000000 ∧ j43.seed.common :=
  ⟨⟨rfl, numeric43⟩, common43⟩

theorem edge43 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,805112,617676) :=
  holds_swap (holds_pair r43 hn hn14 numeric43 common43 617676 805112 (by decide +kernel))

theorem common44 : r44.seed.common :=
  common_from r44.seed Factors.f6_9_8 (by decide +kernel)

def j44 : Joint := ⟨r44.seed, .one r44.left, .one r44.right⟩

theorem ready44 : j44.numeric 1000000 100000000 ∧ j44.seed.common :=
  ⟨⟨rfl, numeric44⟩, common44⟩

theorem edge44 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,800112,620052) :=
  holds_swap (holds_pair r44 hn hn14 numeric44 common44 620052 800112 (by decide +kernel))

theorem common45 : r45.seed.common :=
  common_from r45.seed Factors.f6_8_11 (by decide +kernel)

def j45 : Joint := ⟨r45.seed, .one r45.left, .one r45.right⟩

theorem ready45 : j45.numeric 1000000 100000000 ∧ j45.seed.common :=
  ⟨⟨rfl, numeric45⟩, common45⟩

theorem edge45 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,732612,738965) :=
  holds_pair r45 hn hn14 numeric45 common45 732612 738965 (by decide +kernel)

theorem common46 : r46.seed.common :=
  common_from r46.seed Factors.f7_14_10 (by decide +kernel)

def j46 : Joint := ⟨r46.seed, .one r46.left, .one r46.right⟩

theorem ready46 : j46.numeric 1000000 100000000 ∧ j46.seed.common :=
  ⟨⟨rfl, numeric46⟩, common46⟩

theorem edge46 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,570112,856485) :=
  holds_pair r46 hn hn14 numeric46 common46 570112 856485 (by decide +kernel)

theorem common47 : r47.seed.common :=
  common_from r47.seed Factors.f7_14_10 (by decide +kernel)

def j47 : Joint := ⟨r47.seed, .one r47.left, .one r47.right⟩

theorem ready47 : j47.numeric 1000000 100000000 ∧ j47.seed.common :=
  ⟨⟨rfl, numeric47⟩, common47⟩

theorem edge47 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (5,7,580112,851407) :=
  holds_pair r47 hn hn14 numeric47 common47 580112 851407 (by decide +kernel)

theorem common48 : r48.seed.common :=
  common_from r48.seed Factors.f3_3_5 (by decide +kernel)

def j48 : Joint := ⟨r48.seed, .one r48.left, .one r48.right⟩

theorem ready48 : j48.numeric 1000000 100000000 ∧ j48.seed.common :=
  ⟨⟨rfl, numeric48⟩, common48⟩

theorem edge48 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : holds n (3,5,682612,762769) :=
  holds_swap (holds_pair r48 hn hn14 numeric48 common48 762769 682612 (by decide +kernel))

theorem block2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (2,3,832612,709368),
  (2,3,845112,704508),
  (2,5,820112,704908),
  (2,3,847612,693147),
  (3,5,710112,723123),
  (3,5,705112,725017),
  (2,5,805112,713065),
  (5,7,555112,864966),
  (2,3,835112,708495),
  (5,7,535112,878824),
  (2,7,645112,891587),
  (3,5,862612,520884),
  (5,7,490112,908023),
  (2,3,645112,886034),
  (5,7,572612,853330),
  (2,3,875112,682904),
  (3,5,812612,614113),
  (2,3,867612,685087),
  (3,5,805112,617676),
  (3,5,800112,620052),
  (5,7,732612,738965),
  (5,7,570112,856485),
  (5,7,580112,851407),
  (3,5,682612,762769)] :=
  (holds_cons (edge25 hn hn14)
    (holds_cons (edge26 hn hn14)
    (holds_cons (edge27 hn hn14)
    (holds_cons (edge28 hn hn14)
    (holds_cons (edge29 hn hn14)
    (holds_cons (edge30 hn hn14)
    (holds_cons (edge31 hn hn14)
    (holds_cons (edge32 hn hn14)
    (holds_cons (edge33 hn hn14)
    (holds_cons (edge34 hn hn14)
    (holds_cons (edge35 hn hn14)
    (holds_cons (edge36 hn hn14)
    (holds_cons (edge37 hn hn14)
    (holds_cons (edge38 hn hn14)
    (holds_cons (edge39 hn hn14)
    (holds_cons (edge40 hn hn14)
    (holds_cons (edge41 hn hn14)
    (holds_cons (edge42 hn hn14)
    (holds_cons (edge43 hn hn14)
    (holds_cons (edge44 hn hn14)
    (holds_cons (edge45 hn hn14)
    (holds_cons (edge46 hn hn14)
    (holds_cons (edge47 hn hn14)
    (holds_cons (edge48 hn hn14)
    holds_nil))))))))))))))))))))))))

end Erdos699.Peaks.Nine.PairBounds
