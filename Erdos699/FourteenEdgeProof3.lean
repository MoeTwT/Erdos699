module

public import Erdos699.FourteenEdgeLink
public import Erdos699.FourteenEdgeRows3
public import Erdos699.FourteenGcd10_14_25
public import Erdos699.FourteenGcd10_15_22
public import Erdos699.FourteenGcd11_14_21
public import Erdos699.FourteenGcd11_16_20
public import Erdos699.FourteenGcd16_16_19
public import Erdos699.FourteenGcd1_2_2
public import Erdos699.FourteenGcd3_4_9
public import Erdos699.FourteenGcd3_7_7
public import Erdos699.FourteenGcd3_9_11
public import Erdos699.FourteenGcd5_8_10
public import Erdos699.FourteenGcd6_18_23
public import Erdos699.FourteenGcd6_19_21
public import Erdos699.FourteenGcd7_10_16
public import Erdos699.FourteenGcd7_9_9
public import Erdos699.FourteenGcd8_15_21
public import Erdos699.FourteenGcd9_10_30
public import Erdos699.FourteenGcd9_11_29
public import Erdos699.FourteenGcd9_16_16

/-!
# Edge bounds 61–90
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Rows

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

set_option exponentiation.threshold 1000000

private theorem edge61 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (7,13,836090,938836) :=
  holds_pair r61 hn hn14 numeric61 (common_from r61.seed Factors.f8_21_15 (by decide +kernel))
    836090 938836 (by decide +kernel)

private theorem edge62 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (7,13,790090,951993) :=
  holds_pair r62 hn hn14 numeric62 (common_from r62.seed Factors.f16_16_19 (by decide +kernel))
    790090 951993 (by decide +kernel)

private theorem edge63 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,344090,975427) :=
  holds_pair r63 hn hn14 numeric63 (common_one r63.seed rfl)
    344090 975427 (by decide +kernel)

private theorem edge64 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (7,13,859090,926578) :=
  holds_pair r64 hn hn14 numeric64 (common_from r64.seed Factors.f8_21_15 (by decide +kernel))
    859090 926578 (by decide +kernel)

private theorem edge65 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (7,13,788090,960491) :=
  holds_pair r65 hn hn14 numeric65 (common_from r65.seed Factors.f16_16_19 (by decide +kernel))
    788090 960491 (by decide +kernel)

private theorem edge66 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,629090,773792) :=
  holds_pair r66 hn hn14 numeric66 (common_from r66.seed Factors.f9_16_16 (by decide +kernel))
    629090 773792 (by decide +kernel)

private theorem edge67 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,733090,947936) :=
  holds_swap (holds_pair r67 hn hn14 numeric67 (common_from r67.seed Factors.f14_10_25 (by decide +kernel))
    947936 733090 (by decide +kernel))

private theorem edge68 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,753090,711498) :=
  holds_pair r68 hn hn14 numeric68 (common_from r68.seed Factors.f11_14_21 (by decide +kernel))
    753090 711498 (by decide +kernel)

private theorem edge69 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,857090,954030) :=
  holds_pair r69 hn hn14 numeric69 (common_from r69.seed Factors.f7_16_10 (by decide +kernel))
    857090 954030 (by decide +kernel)

private theorem edge70 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,490090,822697) :=
  holds_pair r70 hn hn14 numeric70 (common_from r70.seed Factors.f9_29_11 (by decide +kernel))
    490090 822697 (by decide +kernel)

private theorem edge71 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (7,13,872090,917897) :=
  holds_pair r71 hn hn14 numeric71 (common_one r71.seed rfl)
    872090 917897 (by decide +kernel)

private theorem edge72 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,400090,928668) :=
  holds_pair r72 hn hn14 numeric72 (common_one r72.seed rfl)
    400090 928668 (by decide +kernel)

private theorem edge73 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,433090,919093) :=
  holds_pair r73 hn hn14 numeric73 (common_one r73.seed rfl)
    433090 919093 (by decide +kernel)

private theorem edge74 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,7,738090,688968) :=
  holds_pair r74 hn hn14 numeric74 (common_from r74.seed Factors.f1_2_2 (by decide +kernel))
    738090 688968 (by decide +kernel)

private theorem edge75 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,467090,843073) :=
  holds_pair r75 hn hn14 numeric75 (common_from r75.seed Factors.f9_30_10 (by decide +kernel))
    467090 843073 (by decide +kernel)

private theorem edge76 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,733090,800764) :=
  holds_pair r76 hn hn14 numeric76 (common_from r76.seed Factors.f6_21_19 (by decide +kernel))
    733090 800764 (by decide +kernel)

private theorem edge77 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,830090,707275) :=
  holds_pair r77 hn hn14 numeric77 (common_from r77.seed Factors.f3_9_11 (by decide +kernel))
    830090 707275 (by decide +kernel)

private theorem edge78 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,849090,696233) :=
  holds_pair r78 hn hn14 numeric78 (common_from r78.seed Factors.f6_18_23 (by decide +kernel))
    849090 696233 (by decide +kernel)

private theorem edge79 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,897090,925532) :=
  holds_pair r79 hn hn14 numeric79 (common_from r79.seed Factors.f10_22_15 (by decide +kernel))
    897090 925532 (by decide +kernel)

private theorem edge80 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,912090,912047) :=
  holds_pair r80 hn hn14 numeric80 (common_from r80.seed Factors.f5_10_8 (by decide +kernel))
    912090 912047 (by decide +kernel)

private theorem edge81 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,865090,953185) :=
  holds_pair r81 hn hn14 numeric81 (common_from r81.seed Factors.f7_16_10 (by decide +kernel))
    865090 953185 (by decide +kernel)

private theorem edge82 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,929090,763918) :=
  holds_pair r82 hn hn14 numeric82 (common_from r82.seed Factors.f3_7_7 (by decide +kernel))
    929090 763918 (by decide +kernel)

private theorem edge83 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,494090,817500) :=
  holds_pair r83 hn hn14 numeric83 (common_from r83.seed Factors.f9_29_11 (by decide +kernel))
    494090 817500 (by decide +kernel)

private theorem edge84 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,532090,788024) :=
  holds_pair r84 hn hn14 numeric84 (common_from r84.seed Factors.f3_9_4 (by decide +kernel))
    532090 788024 (by decide +kernel)

private theorem edge85 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,618090,690395) :=
  holds_pair r85 hn hn14 numeric85 (common_from r85.seed Factors.f8_21_15 (by decide +kernel))
    618090 690395 (by decide +kernel)

private theorem edge86 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,715090,742323) :=
  holds_pair r86 hn hn14 numeric86 (common_from r86.seed Factors.f11_16_20 (by decide +kernel))
    715090 742323 (by decide +kernel)

private theorem edge87 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,7,641090,909413) :=
  holds_swap (holds_pair r87 hn hn14 numeric87 (common_from r87.seed Factors.f7_9_9 (by decide +kernel))
    909413 641090 (by decide +kernel))

private theorem edge88 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (7,13,913090,795801) :=
  holds_pair r88 hn hn14 numeric88 (common_from r88.seed Factors.f3_7_7 (by decide +kernel))
    913090 795801 (by decide +kernel)

private theorem edge89 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,757090,911483) :=
  holds_pair r89 hn hn14 numeric89 (common_from r89.seed Factors.f6_23_18 (by decide +kernel))
    757090 911483 (by decide +kernel)

private theorem edge90 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,430090,920810) :=
  holds_pair r90 hn hn14 numeric90 (common_one r90.seed rfl)
    430090 920810 (by decide +kernel)

theorem block3 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (7,13,836090,938836),
  (7,13,790090,951993),
  (3,11,344090,975427),
  (7,13,859090,926578),
  (7,13,788090,960491),
  (5,7,629090,773792),
  (5,13,733090,947936),
  (5,7,753090,711498),
  (2,13,857090,954030),
  (3,11,490090,822697),
  (7,13,872090,917897),
  (3,11,400090,928668),
  (3,11,433090,919093),
  (2,7,738090,688968),
  (3,11,467090,843073),
  (2,5,733090,800764),
  (2,5,830090,707275),
  (2,5,849090,696233),
  (2,13,897090,925532),
  (2,13,912090,912047),
  (2,13,865090,953185),
  (2,13,929090,763918),
  (3,11,494090,817500),
  (3,11,532090,788024),
  (3,11,618090,690395),
  (5,7,715090,742323),
  (2,7,641090,909413),
  (7,13,913090,795801),
  (5,11,757090,911483),
  (3,11,430090,920810)] :=
  (holds_cons (edge61 hn hn14)
    (holds_cons (edge62 hn hn14)
    (holds_cons (edge63 hn hn14)
    (holds_cons (edge64 hn hn14)
    (holds_cons (edge65 hn hn14)
    (holds_cons (edge66 hn hn14)
    (holds_cons (edge67 hn hn14)
    (holds_cons (edge68 hn hn14)
    (holds_cons (edge69 hn hn14)
    (holds_cons (edge70 hn hn14)
    (holds_cons (edge71 hn hn14)
    (holds_cons (edge72 hn hn14)
    (holds_cons (edge73 hn hn14)
    (holds_cons (edge74 hn hn14)
    (holds_cons (edge75 hn hn14)
    (holds_cons (edge76 hn hn14)
    (holds_cons (edge77 hn hn14)
    (holds_cons (edge78 hn hn14)
    (holds_cons (edge79 hn hn14)
    (holds_cons (edge80 hn hn14)
    (holds_cons (edge81 hn hn14)
    (holds_cons (edge82 hn hn14)
    (holds_cons (edge83 hn hn14)
    (holds_cons (edge84 hn hn14)
    (holds_cons (edge85 hn hn14)
    (holds_cons (edge86 hn hn14)
    (holds_cons (edge87 hn hn14)
    (holds_cons (edge88 hn hn14)
    (holds_cons (edge89 hn hn14)
    (holds_cons (edge90 hn hn14)
    holds_nil))))))))))))))))))))))))))))))

end Erdos699.Peaks.Fourteen.Rows
