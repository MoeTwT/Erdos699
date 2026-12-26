module

public import Erdos699.FourteenEdgeLink
public import Erdos699.FourteenEdgeRows4
public import Erdos699.FourteenGcd10_15_22
public import Erdos699.FourteenGcd11_14_21
public import Erdos699.FourteenGcd16_16_19
public import Erdos699.FourteenGcd1_2_2
public import Erdos699.FourteenGcd3_7_7
public import Erdos699.FourteenGcd3_9_11
public import Erdos699.FourteenGcd5_8_10
public import Erdos699.FourteenGcd6_18_23
public import Erdos699.FourteenGcd6_19_21
public import Erdos699.FourteenGcd7_10_16
public import Erdos699.FourteenGcd7_7_24
public import Erdos699.FourteenGcd7_9_9
public import Erdos699.FourteenGcd8_15_21
public import Erdos699.FourteenGcd9_10_30
public import Erdos699.FourteenGcd9_14_27

/-!
# Edge bounds 91–120
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Rows

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

set_option exponentiation.threshold 1000000

private theorem edge91 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,767090,894067) :=
  holds_pair r91 hn hn14 numeric91 (common_from r91.seed Factors.f3_11_9 (by decide +kernel))
    767090 894067 (by decide +kernel)

private theorem edge92 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,764090,905577) :=
  holds_pair r92 hn hn14 numeric92 (common_from r92.seed Factors.f3_11_9 (by decide +kernel))
    764090 905577 (by decide +kernel)

private theorem edge93 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,730090,809761) :=
  holds_pair r93 hn hn14 numeric93 (common_from r93.seed Factors.f6_21_19 (by decide +kernel))
    730090 809761 (by decide +kernel)

private theorem edge94 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,825090,845543) :=
  holds_pair r94 hn hn14 numeric94 (common_from r94.seed Factors.f9_7_9 (by decide +kernel))
    825090 845543 (by decide +kernel)

private theorem edge95 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,784090,903979) :=
  holds_pair r95 hn hn14 numeric95 (common_from r95.seed Factors.f19_16_16 (by decide +kernel))
    784090 903979 (by decide +kernel)

private theorem edge96 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,789090,753109) :=
  holds_pair r96 hn hn14 numeric96 (common_from r96.seed Factors.f6_19_21 (by decide +kernel))
    789090 753109 (by decide +kernel)

private theorem edge97 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,451090,860797) :=
  holds_pair r97 hn hn14 numeric97 (common_from r97.seed Factors.f7_24_7 (by decide +kernel))
    451090 860797 (by decide +kernel)

private theorem edge98 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,470090,839813) :=
  holds_pair r98 hn hn14 numeric98 (common_from r98.seed Factors.f9_30_10 (by decide +kernel))
    470090 839813 (by decide +kernel)

private theorem edge99 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,903090,667451) :=
  holds_pair r99 hn hn14 numeric99 (common_one r99.seed rfl)
    903090 667451 (by decide +kernel)

private theorem edge100 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,682090,968191) :=
  holds_swap (holds_pair r100 hn hn14 numeric100 (common_from r100.seed Factors.f14_9_27 (by decide +kernel))
    968191 682090 (by decide +kernel))

private theorem edge101 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,878090,946468) :=
  holds_pair r101 hn hn14 numeric101 (common_from r101.seed Factors.f10_22_15 (by decide +kernel))
    878090 946468 (by decide +kernel)

private theorem edge102 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,854090,694443) :=
  holds_pair r102 hn hn14 numeric102 (common_from r102.seed Factors.f6_18_23 (by decide +kernel))
    854090 694443 (by decide +kernel)

private theorem edge103 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,555090,747170) :=
  holds_pair r103 hn hn14 numeric103 (common_from r103.seed Factors.f9_27_14 (by decide +kernel))
    555090 747170 (by decide +kernel)

private theorem edge104 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,660090,925262) :=
  holds_swap (holds_pair r104 hn hn14 numeric104 (common_one r104.seed rfl)
    925262 660090 (by decide +kernel))

private theorem edge105 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,7,732090,701876) :=
  holds_pair r105 hn hn14 numeric105 (common_from r105.seed Factors.f1_2_2 (by decide +kernel))
    732090 701876 (by decide +kernel)

private theorem edge106 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (7,13,847090,927605) :=
  holds_pair r106 hn hn14 numeric106 (common_from r106.seed Factors.f8_21_15 (by decide +kernel))
    847090 927605 (by decide +kernel)

private theorem edge107 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,594090,816520) :=
  holds_pair r107 hn hn14 numeric107 (common_from r107.seed Factors.f5_10_8 (by decide +kernel))
    594090 816520 (by decide +kernel)

private theorem edge108 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,845090,842744) :=
  holds_pair r108 hn hn14 numeric108 (common_from r108.seed Factors.f3_7_7 (by decide +kernel))
    845090 842744 (by decide +kernel)

private theorem edge109 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,782090,937107) :=
  holds_swap (holds_pair r109 hn hn14 numeric109 (common_from r109.seed Factors.f10_7_16 (by decide +kernel))
    937107 782090 (by decide +kernel))

private theorem edge110 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (11,13,887090,943631) :=
  holds_swap (holds_pair r110 hn hn14 numeric110 (common_from r110.seed Factors.f3_7_7 (by decide +kernel))
    943631 887090 (by decide +kernel))

private theorem edge111 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,793090,857696) :=
  holds_pair r111 hn hn14 numeric111 (common_from r111.seed Factors.f6_21_19 (by decide +kernel))
    793090 857696 (by decide +kernel)

private theorem edge112 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,759090,709107) :=
  holds_pair r112 hn hn14 numeric112 (common_from r112.seed Factors.f11_14_21 (by decide +kernel))
    759090 709107 (by decide +kernel)

private theorem edge113 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,771090,889671) :=
  holds_pair r113 hn hn14 numeric113 (common_from r113.seed Factors.f3_11_9 (by decide +kernel))
    771090 889671 (by decide +kernel)

private theorem edge114 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,794090,885273) :=
  holds_swap (holds_pair r114 hn hn14 numeric114 (common_from r114.seed Factors.f14_11_21 (by decide +kernel))
    885273 794090 (by decide +kernel))

private theorem edge115 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,784090,780663) :=
  holds_pair r115 hn hn14 numeric115 (common_one r115.seed rfl)
    784090 780663 (by decide +kernel)

private theorem edge116 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (11,13,883090,943886) :=
  holds_swap (holds_pair r116 hn hn14 numeric116 (common_from r116.seed Factors.f3_7_7 (by decide +kernel))
    943886 883090 (by decide +kernel))

private theorem edge117 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,780090,920146) :=
  holds_pair r117 hn hn14 numeric117 (common_from r117.seed Factors.f19_16_16 (by decide +kernel))
    780090 920146 (by decide +kernel)

private theorem edge118 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,754090,922735) :=
  holds_pair r118 hn hn14 numeric118 (common_from r118.seed Factors.f6_23_18 (by decide +kernel))
    754090 922735 (by decide +kernel)

private theorem edge119 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,781090,915964) :=
  holds_pair r119 hn hn14 numeric119 (common_from r119.seed Factors.f19_16_16 (by decide +kernel))
    781090 915964 (by decide +kernel)

private theorem edge120 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,761090,908917) :=
  holds_pair r120 hn hn14 numeric120 (common_from r120.seed Factors.f6_23_18 (by decide +kernel))
    761090 908917 (by decide +kernel)

theorem block4 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (5,11,767090,894067),
  (5,11,764090,905577),
  (2,5,730090,809761),
  (2,11,825090,845543),
  (2,11,784090,903979),
  (2,5,789090,753109),
  (3,11,451090,860797),
  (3,11,470090,839813),
  (2,5,903090,667451),
  (5,13,682090,968191),
  (2,13,878090,946468),
  (2,5,854090,694443),
  (3,11,555090,747170),
  (3,13,660090,925262),
  (2,7,732090,701876),
  (7,13,847090,927605),
  (5,7,594090,816520),
  (5,11,845090,842744),
  (5,13,782090,937107),
  (11,13,887090,943631),
  (5,11,793090,857696),
  (5,7,759090,709107),
  (5,11,771090,889671),
  (5,13,794090,885273),
  (2,5,784090,780663),
  (11,13,883090,943886),
  (2,11,780090,920146),
  (5,11,754090,922735),
  (2,11,781090,915964),
  (5,11,761090,908917)] :=
  (holds_cons (edge91 hn hn14)
    (holds_cons (edge92 hn hn14)
    (holds_cons (edge93 hn hn14)
    (holds_cons (edge94 hn hn14)
    (holds_cons (edge95 hn hn14)
    (holds_cons (edge96 hn hn14)
    (holds_cons (edge97 hn hn14)
    (holds_cons (edge98 hn hn14)
    (holds_cons (edge99 hn hn14)
    (holds_cons (edge100 hn hn14)
    (holds_cons (edge101 hn hn14)
    (holds_cons (edge102 hn hn14)
    (holds_cons (edge103 hn hn14)
    (holds_cons (edge104 hn hn14)
    (holds_cons (edge105 hn hn14)
    (holds_cons (edge106 hn hn14)
    (holds_cons (edge107 hn hn14)
    (holds_cons (edge108 hn hn14)
    (holds_cons (edge109 hn hn14)
    (holds_cons (edge110 hn hn14)
    (holds_cons (edge111 hn hn14)
    (holds_cons (edge112 hn hn14)
    (holds_cons (edge113 hn hn14)
    (holds_cons (edge114 hn hn14)
    (holds_cons (edge115 hn hn14)
    (holds_cons (edge116 hn hn14)
    (holds_cons (edge117 hn hn14)
    (holds_cons (edge118 hn hn14)
    (holds_cons (edge119 hn hn14)
    (holds_cons (edge120 hn hn14)
    holds_nil))))))))))))))))))))))))))))))

end Erdos699.Peaks.Fourteen.Rows
