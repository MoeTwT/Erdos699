module

public import Erdos699.FourteenEdgeLink
public import Erdos699.FourteenEdgeRows2
public import Erdos699.FourteenGcd10_14_25
public import Erdos699.FourteenGcd10_15_22
public import Erdos699.FourteenGcd16_16_19
public import Erdos699.FourteenGcd3_4_9
public import Erdos699.FourteenGcd3_7_7
public import Erdos699.FourteenGcd3_9_11
public import Erdos699.FourteenGcd5_6_15
public import Erdos699.FourteenGcd5_8_10
public import Erdos699.FourteenGcd6_18_23
public import Erdos699.FourteenGcd6_19_21
public import Erdos699.FourteenGcd7_10_16
public import Erdos699.FourteenGcd7_9_9
public import Erdos699.FourteenGcd9_10_30
public import Erdos699.FourteenGcd9_11_29
public import Erdos699.FourteenGcd9_14_27

/-!
# Edge bounds 31–60
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Rows

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

set_option exponentiation.threshold 1000000

private theorem edge31 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,486090,829149) :=
  holds_pair r31 hn hn14 numeric31 (common_from r31.seed Factors.f9_29_11 (by decide +kernel))
    486090 829149 (by decide +kernel)

private theorem edge32 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,821090,723593) :=
  holds_pair r32 hn hn14 numeric32 (common_from r32.seed Factors.f6_19_21 (by decide +kernel))
    821090 723593 (by decide +kernel)

private theorem edge33 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,516090,809535) :=
  holds_pair r33 hn hn14 numeric33 (common_from r33.seed Factors.f5_15_6 (by decide +kernel))
    516090 809535 (by decide +kernel)

private theorem edge34 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,608090,726994) :=
  holds_pair r34 hn hn14 numeric34 (common_one r34.seed rfl)
    608090 726994 (by decide +kernel)

private theorem edge35 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,583090,825897) :=
  holds_pair r35 hn hn14 numeric35 (common_from r35.seed Factors.f5_10_8 (by decide +kernel))
    583090 825897 (by decide +kernel)

private theorem edge36 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,718090,955194) :=
  holds_pair r36 hn hn14 numeric36 (common_from r36.seed Factors.f9_9_7 (by decide +kernel))
    718090 955194 (by decide +kernel)

private theorem edge37 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,539090,876330) :=
  holds_pair r37 hn hn14 numeric37 (common_from r37.seed Factors.f7_16_10 (by decide +kernel))
    539090 876330 (by decide +kernel)

private theorem edge38 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (11,13,881090,954873) :=
  holds_swap (holds_pair r38 hn hn14 numeric38 (common_from r38.seed Factors.f3_7_7 (by decide +kernel))
    954873 881090 (by decide +kernel))

private theorem edge39 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,628090,956605) :=
  holds_swap (holds_pair r39 hn hn14 numeric39 (common_one r39.seed rfl)
    956605 628090 (by decide +kernel))

private theorem edge40 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,853090,845122) :=
  holds_swap (holds_pair r40 hn hn14 numeric40 (common_from r40.seed Factors.f16_16_19 (by decide +kernel))
    845122 853090 (by decide +kernel))

private theorem edge41 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,865090,705529) :=
  holds_swap (holds_pair r41 hn hn14 numeric41 (common_from r41.seed Factors.f7_9_9 (by decide +kernel))
    705529 865090 (by decide +kernel))

private theorem edge42 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,821090,991287) :=
  holds_pair r42 hn hn14 numeric42 (common_from r42.seed Factors.f10_25_14 (by decide +kernel))
    821090 991287 (by decide +kernel)

private theorem edge43 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,820090,723930) :=
  holds_pair r43 hn hn14 numeric43 (common_from r43.seed Factors.f6_19_21 (by decide +kernel))
    820090 723930 (by decide +kernel)

private theorem edge44 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,770090,938073) :=
  holds_swap (holds_pair r44 hn hn14 numeric44 (common_from r44.seed Factors.f10_7_16 (by decide +kernel))
    938073 770090 (by decide +kernel))

private theorem edge45 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,847090,696948) :=
  holds_pair r45 hn hn14 numeric45 (common_from r45.seed Factors.f6_18_23 (by decide +kernel))
    847090 696948 (by decide +kernel)

private theorem edge46 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,842090,703041) :=
  holds_pair r46 hn hn14 numeric46 (common_from r46.seed Factors.f3_9_11 (by decide +kernel))
    842090 703041 (by decide +kernel)

private theorem edge47 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,880090,930954) :=
  holds_pair r47 hn hn14 numeric47 (common_from r47.seed Factors.f10_22_15 (by decide +kernel))
    880090 930954 (by decide +kernel)

private theorem edge48 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,860090,692349) :=
  holds_pair r48 hn hn14 numeric48 (common_from r48.seed Factors.f6_18_23 (by decide +kernel))
    860090 692349 (by decide +kernel)

private theorem edge49 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,885090,926529) :=
  holds_pair r49 hn hn14 numeric49 (common_from r49.seed Factors.f10_22_15 (by decide +kernel))
    885090 926529 (by decide +kernel)

private theorem edge50 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,526090,792479) :=
  holds_pair r50 hn hn14 numeric50 (common_from r50.seed Factors.f3_9_4 (by decide +kernel))
    526090 792479 (by decide +kernel)

private theorem edge51 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,500090,815300) :=
  holds_pair r51 hn hn14 numeric51 (common_from r51.seed Factors.f9_29_11 (by decide +kernel))
    500090 815300 (by decide +kernel)

private theorem edge52 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,395090,938921) :=
  holds_pair r52 hn hn14 numeric52 (common_one r52.seed rfl)
    395090 938921 (by decide +kernel)

private theorem edge53 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,721090,945033) :=
  holds_pair r53 hn hn14 numeric53 (common_from r53.seed Factors.f9_9_7 (by decide +kernel))
    721090 945033 (by decide +kernel)

private theorem edge54 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,683090,968144) :=
  holds_swap (holds_pair r54 hn hn14 numeric54 (common_from r54.seed Factors.f14_9_27 (by decide +kernel))
    968144 683090 (by decide +kernel))

private theorem edge55 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,472090,839131) :=
  holds_pair r55 hn hn14 numeric55 (common_from r55.seed Factors.f9_30_10 (by decide +kernel))
    472090 839131 (by decide +kernel)

private theorem edge56 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,827090,717299) :=
  holds_pair r56 hn hn14 numeric56 (common_from r56.seed Factors.f3_9_11 (by decide +kernel))
    827090 717299 (by decide +kernel)

private theorem edge57 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,680090,972932) :=
  holds_swap (holds_pair r57 hn hn14 numeric57 (common_from r57.seed Factors.f14_9_27 (by decide +kernel))
    972932 680090 (by decide +kernel))

private theorem edge58 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,7,844090,681674) :=
  holds_pair r58 hn hn14 numeric58 (common_from r58.seed Factors.f5_8_10 (by decide +kernel))
    844090 681674 (by decide +kernel)

private theorem edge59 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,603090,973890) :=
  holds_swap (holds_pair r59 hn hn14 numeric59 (common_one r59.seed rfl)
    973890 603090 (by decide +kernel))

private theorem edge60 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (7,13,893090,882581) :=
  holds_pair r60 hn hn14 numeric60 (common_one r60.seed rfl)
    893090 882581 (by decide +kernel)

theorem block2 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (3,11,486090,829149),
  (2,5,821090,723593),
  (3,11,516090,809535),
  (3,11,608090,726994),
  (5,7,583090,825897),
  (2,11,718090,955194),
  (5,7,539090,876330),
  (11,13,881090,954873),
  (3,13,628090,956605),
  (5,13,853090,845122),
  (5,13,865090,705529),
  (2,13,821090,991287),
  (2,5,820090,723930),
  (5,13,770090,938073),
  (2,5,847090,696948),
  (2,5,842090,703041),
  (2,13,880090,930954),
  (2,5,860090,692349),
  (2,13,885090,926529),
  (3,11,526090,792479),
  (3,11,500090,815300),
  (3,11,395090,938921),
  (2,11,721090,945033),
  (5,13,683090,968144),
  (3,11,472090,839131),
  (2,5,827090,717299),
  (5,13,680090,972932),
  (2,7,844090,681674),
  (3,13,603090,973890),
  (7,13,893090,882581)] :=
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
    holds_nil))))))))))))))))))))))))))))))

end Erdos699.Peaks.Fourteen.Rows
