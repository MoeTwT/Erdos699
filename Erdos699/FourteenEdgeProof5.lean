module

public import Erdos699.FourteenEdgeLink
public import Erdos699.FourteenEdgeRows5
public import Erdos699.FourteenGcd11_14_21
public import Erdos699.FourteenGcd16_16_19
public import Erdos699.FourteenGcd3_4_9
public import Erdos699.FourteenGcd3_7_7
public import Erdos699.FourteenGcd3_9_11
public import Erdos699.FourteenGcd5_6_15
public import Erdos699.FourteenGcd6_19_21
public import Erdos699.FourteenGcd7_10_16
public import Erdos699.FourteenGcd7_9_9
public import Erdos699.FourteenGcd9_10_30

/-!
# Edge bounds 121–150
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Rows

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

set_option exponentiation.threshold 1000000

private theorem edge121 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,771090,937993) :=
  holds_swap (holds_pair r121 hn hn14 numeric121 (common_from r121.seed Factors.f10_7_16 (by decide +kernel))
    937993 771090 (by decide +kernel))

private theorem edge122 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,765090,901740) :=
  holds_pair r122 hn hn14 numeric122 (common_from r122.seed Factors.f3_11_9 (by decide +kernel))
    765090 901740 (by decide +kernel)

private theorem edge123 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,784090,926204) :=
  holds_swap (holds_pair r123 hn hn14 numeric123 (common_from r123.seed Factors.f14_11_21 (by decide +kernel))
    926204 784090 (by decide +kernel))

private theorem edge124 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,805090,901404) :=
  holds_pair r124 hn hn14 numeric124 (common_from r124.seed Factors.f19_16_16 (by decide +kernel))
    805090 901404 (by decide +kernel)

private theorem edge125 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,513090,810642) :=
  holds_pair r125 hn hn14 numeric125 (common_from r125.seed Factors.f5_15_6 (by decide +kernel))
    513090 810642 (by decide +kernel)

private theorem edge126 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,654090,944527) :=
  holds_swap (holds_pair r126 hn hn14 numeric126 (common_one r126.seed rfl)
    944527 654090 (by decide +kernel))

private theorem edge127 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,810090,882959) :=
  holds_swap (holds_pair r127 hn hn14 numeric127 (common_from r127.seed Factors.f14_11_21 (by decide +kernel))
    882959 810090 (by decide +kernel))

private theorem edge128 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,691090,901390) :=
  holds_swap (holds_pair r128 hn hn14 numeric128 (common_one r128.seed rfl)
    901390 691090 (by decide +kernel))

private theorem edge129 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,699090,578432) :=
  holds_pair r129 hn hn14 numeric129 (common_from r129.seed Factors.f3_7_7 (by decide +kernel))
    699090 578432 (by decide +kernel)

private theorem edge130 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,610090,968552) :=
  holds_swap (holds_pair r130 hn hn14 numeric130 (common_one r130.seed rfl)
    968552 610090 (by decide +kernel))

private theorem edge131 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,669090,907920) :=
  holds_swap (holds_pair r131 hn hn14 numeric131 (common_one r131.seed rfl)
    907920 669090 (by decide +kernel))

private theorem edge132 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,666090,662069) :=
  holds_pair r132 hn hn14 numeric132 (common_one r132.seed rfl)
    666090 662069 (by decide +kernel)

private theorem edge133 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,390090,953831) :=
  holds_pair r133 hn hn14 numeric133 (common_one r133.seed rfl)
    390090 953831 (by decide +kernel)

private theorem edge134 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,330090,996482) :=
  holds_pair r134 hn hn14 numeric134 (common_one r134.seed rfl)
    330090 996482 (by decide +kernel)

private theorem edge135 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,728090,972231) :=
  holds_pair r135 hn hn14 numeric135 (common_one r135.seed rfl)
    728090 972231 (by decide +kernel)

private theorem edge136 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,749090,951574) :=
  holds_pair r136 hn hn14 numeric136 (common_one r136.seed rfl)
    749090 951574 (by decide +kernel)

private theorem edge137 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,750090,720138) :=
  holds_pair r137 hn hn14 numeric137 (common_from r137.seed Factors.f11_14_21 (by decide +kernel))
    750090 720138 (by decide +kernel)

private theorem edge138 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,760090,708723) :=
  holds_pair r138 hn hn14 numeric138 (common_from r138.seed Factors.f11_14_21 (by decide +kernel))
    760090 708723 (by decide +kernel)

private theorem edge139 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,917090,606223) :=
  holds_pair r139 hn hn14 numeric139 (common_from r139.seed Factors.f4_3_9 (by decide +kernel))
    917090 606223 (by decide +kernel)

private theorem edge140 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,583090,915091) :=
  holds_swap (holds_pair r140 hn hn14 numeric140 (common_one r140.seed rfl)
    915091 583090 (by decide +kernel))

private theorem edge141 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,723090,938260) :=
  holds_pair r141 hn hn14 numeric141 (common_from r141.seed Factors.f9_9_7 (by decide +kernel))
    723090 938260 (by decide +kernel)

private theorem edge142 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,471090,839472) :=
  holds_pair r142 hn hn14 numeric142 (common_from r142.seed Factors.f9_30_10 (by decide +kernel))
    471090 839472 (by decide +kernel)

private theorem edge143 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,735090,794767) :=
  holds_pair r143 hn hn14 numeric143 (common_from r143.seed Factors.f6_21_19 (by decide +kernel))
    735090 794767 (by decide +kernel)

private theorem edge144 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,772090,937912) :=
  holds_swap (holds_pair r144 hn hn14 numeric144 (common_from r144.seed Factors.f10_7_16 (by decide +kernel))
    937912 772090 (by decide +kernel))

private theorem edge145 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,761090,784354) :=
  holds_pair r145 hn hn14 numeric145 (common_from r145.seed Factors.f6_21_19 (by decide +kernel))
    761090 784354 (by decide +kernel)

private theorem edge146 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,673090,899662) :=
  holds_pair r146 hn hn14 numeric146 (common_one r146.seed rfl)
    673090 899662 (by decide +kernel)

private theorem edge147 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,829090,844827) :=
  holds_pair r147 hn hn14 numeric147 (common_from r147.seed Factors.f9_7_9 (by decide +kernel))
    829090 844827 (by decide +kernel)

private theorem edge148 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,737090,936919) :=
  holds_pair r148 hn hn14 numeric148 (common_from r148.seed Factors.f9_9_7 (by decide +kernel))
    737090 936919 (by decide +kernel)

private theorem edge149 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,747090,959156) :=
  holds_pair r149 hn hn14 numeric149 (common_one r149.seed rfl)
    747090 959156 (by decide +kernel)

private theorem edge150 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,751090,930878) :=
  holds_pair r150 hn hn14 numeric150 (common_one r150.seed rfl)
    751090 930878 (by decide +kernel)

theorem block5 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (5,13,771090,937993),
  (5,11,765090,901740),
  (5,13,784090,926204),
  (2,11,805090,901404),
  (3,11,513090,810642),
  (3,13,654090,944527),
  (5,13,810090,882959),
  (3,13,691090,901390),
  (3,11,699090,578432),
  (3,13,610090,968552),
  (3,13,669090,907920),
  (3,11,666090,662069),
  (3,11,390090,953831),
  (3,11,330090,996482),
  (5,11,728090,972231),
  (5,11,749090,951574),
  (5,7,750090,720138),
  (5,7,760090,708723),
  (5,7,917090,606223),
  (3,5,583090,915091),
  (2,11,723090,938260),
  (3,11,471090,839472),
  (2,5,735090,794767),
  (5,13,772090,937912),
  (2,5,761090,784354),
  (2,5,673090,899662),
  (2,11,829090,844827),
  (2,11,737090,936919),
  (5,11,747090,959156),
  (5,11,751090,930878)] :=
  (holds_cons (edge121 hn hn14)
    (holds_cons (edge122 hn hn14)
    (holds_cons (edge123 hn hn14)
    (holds_cons (edge124 hn hn14)
    (holds_cons (edge125 hn hn14)
    (holds_cons (edge126 hn hn14)
    (holds_cons (edge127 hn hn14)
    (holds_cons (edge128 hn hn14)
    (holds_cons (edge129 hn hn14)
    (holds_cons (edge130 hn hn14)
    (holds_cons (edge131 hn hn14)
    (holds_cons (edge132 hn hn14)
    (holds_cons (edge133 hn hn14)
    (holds_cons (edge134 hn hn14)
    (holds_cons (edge135 hn hn14)
    (holds_cons (edge136 hn hn14)
    (holds_cons (edge137 hn hn14)
    (holds_cons (edge138 hn hn14)
    (holds_cons (edge139 hn hn14)
    (holds_cons (edge140 hn hn14)
    (holds_cons (edge141 hn hn14)
    (holds_cons (edge142 hn hn14)
    (holds_cons (edge143 hn hn14)
    (holds_cons (edge144 hn hn14)
    (holds_cons (edge145 hn hn14)
    (holds_cons (edge146 hn hn14)
    (holds_cons (edge147 hn hn14)
    (holds_cons (edge148 hn hn14)
    (holds_cons (edge149 hn hn14)
    (holds_cons (edge150 hn hn14)
    holds_nil))))))))))))))))))))))))))))))

end Erdos699.Peaks.Fourteen.Rows
