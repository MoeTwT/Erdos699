module

public import Erdos699.FourteenEdgeLink
public import Erdos699.FourteenEdgeRows1
public import Erdos699.FourteenGcd10_14_25
public import Erdos699.FourteenGcd11_14_21
public import Erdos699.FourteenGcd1_2_2
public import Erdos699.FourteenGcd3_4_9
public import Erdos699.FourteenGcd3_7_7
public import Erdos699.FourteenGcd5_6_15
public import Erdos699.FourteenGcd5_8_10
public import Erdos699.FourteenGcd6_19_21
public import Erdos699.FourteenGcd7_10_16
public import Erdos699.FourteenGcd7_7_24
public import Erdos699.FourteenGcd8_15_21
public import Erdos699.FourteenGcd9_10_30
public import Erdos699.FourteenGcd9_14_27
public import Erdos699.FourteenGcd9_15_26
public import Erdos699.FourteenGcd9_16_16

/-!
# Edge bounds 1–30
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Rows

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

set_option exponentiation.threshold 1000000

private theorem edge1 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,7,751090,683831) :=
  holds_pair r1 hn hn14 numeric1 (common_from r1.seed Factors.f1_2_2 (by decide +kernel))
    751090 683831 (by decide +kernel)

private theorem edge2 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,7,850090,679710) :=
  holds_pair r2 hn hn14 numeric2 (common_from r2.seed Factors.f5_8_10 (by decide +kernel))
    850090 679710 (by decide +kernel)

private theorem edge3 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,687090,967969) :=
  holds_swap (holds_pair r3 hn hn14 numeric3 (common_from r3.seed Factors.f14_9_27 (by decide +kernel))
    967969 687090 (by decide +kernel))

private theorem edge4 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,537090,786230) :=
  holds_pair r4 hn hn14 numeric4 (common_from r4.seed Factors.f3_9_4 (by decide +kernel))
    537090 786230 (by decide +kernel)

private theorem edge5 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,520090,802509) :=
  holds_pair r5 hn hn14 numeric5 (common_from r5.seed Factors.f3_9_4 (by decide +kernel))
    520090 802509 (by decide +kernel)

private theorem edge6 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (11,13,895090,943123) :=
  holds_swap (holds_pair r6 hn hn14 numeric6 (common_from r6.seed Factors.f3_7_7 (by decide +kernel))
    943123 895090 (by decide +kernel))

private theorem edge7 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,620090,686781) :=
  holds_pair r7 hn hn14 numeric7 (common_from r7.seed Factors.f8_21_15 (by decide +kernel))
    620090 686781 (by decide +kernel)

private theorem edge8 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,732090,948001) :=
  holds_swap (holds_pair r8 hn hn14 numeric8 (common_from r8.seed Factors.f14_10_25 (by decide +kernel))
    948001 732090 (by decide +kernel))

private theorem edge9 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,434090,881039) :=
  holds_pair r9 hn hn14 numeric9 (common_from r9.seed Factors.f7_24_7 (by decide +kernel))
    434090 881039 (by decide +kernel)

private theorem edge10 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,478090,837354) :=
  holds_pair r10 hn hn14 numeric10 (common_from r10.seed Factors.f9_30_10 (by decide +kernel))
    478090 837354 (by decide +kernel)

private theorem edge11 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,828090,985733) :=
  holds_pair r11 hn hn14 numeric11 (common_from r11.seed Factors.f10_25_14 (by decide +kernel))
    828090 985733 (by decide +kernel)

private theorem edge12 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,868090,688454) :=
  holds_pair r12 hn hn14 numeric12 (common_one r12.seed rfl)
    868090 688454 (by decide +kernel)

private theorem edge13 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,577090,734078) :=
  holds_pair r13 hn hn14 numeric13 (common_from r13.seed Factors.f9_26_15 (by decide +kernel))
    577090 734078 (by decide +kernel)

private theorem edge14 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,546090,754242) :=
  holds_pair r14 hn hn14 numeric14 (common_from r14.seed Factors.f9_27_14 (by decide +kernel))
    546090 754242 (by decide +kernel)

private theorem edge15 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,464090,847818) :=
  holds_pair r15 hn hn14 numeric15 (common_from r15.seed Factors.f9_30_10 (by decide +kernel))
    464090 847818 (by decide +kernel)

private theorem edge16 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,510090,813129) :=
  holds_pair r16 hn hn14 numeric16 (common_from r16.seed Factors.f5_15_6 (by decide +kernel))
    510090 813129 (by decide +kernel)

private theorem edge17 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,764090,707431) :=
  holds_pair r17 hn hn14 numeric17 (common_from r17.seed Factors.f11_14_21 (by decide +kernel))
    764090 707431 (by decide +kernel)

private theorem edge18 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,792090,742403) :=
  holds_pair r18 hn hn14 numeric18 (common_from r18.seed Factors.f6_19_21 (by decide +kernel))
    792090 742403 (by decide +kernel)

private theorem edge19 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,655090,938867) :=
  holds_swap (holds_pair r19 hn hn14 numeric19 (common_one r19.seed rfl)
    938867 655090 (by decide +kernel))

private theorem edge20 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,783090,930491) :=
  holds_swap (holds_pair r20 hn hn14 numeric20 (common_from r20.seed Factors.f14_11_21 (by decide +kernel))
    930491 783090 (by decide +kernel))

private theorem edge21 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,13,806090,883538) :=
  holds_swap (holds_pair r21 hn hn14 numeric21 (common_from r21.seed Factors.f14_11_21 (by decide +kernel))
    883538 806090 (by decide +kernel))

private theorem edge22 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,854090,974043) :=
  holds_pair r22 hn hn14 numeric22 (common_from r22.seed Factors.f7_16_10 (by decide +kernel))
    854090 974043 (by decide +kernel)

private theorem edge23 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,667090,609789) :=
  holds_pair r23 hn hn14 numeric23 (common_from r23.seed Factors.f3_7_7 (by decide +kernel))
    667090 609789 (by decide +kernel)

private theorem edge24 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,414090,924752) :=
  holds_pair r24 hn hn14 numeric24 (common_one r24.seed rfl)
    414090 924752 (by decide +kernel)

private theorem edge25 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,368090,959028) :=
  holds_pair r25 hn hn14 numeric25 (common_one r25.seed rfl)
    368090 959028 (by decide +kernel)

private theorem edge26 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,439090,873257) :=
  holds_pair r26 hn hn14 numeric26 (common_from r26.seed Factors.f7_24_7 (by decide +kernel))
    439090 873257 (by decide +kernel)

private theorem edge27 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,7,642090,762324) :=
  holds_pair r27 hn hn14 numeric27 (common_from r27.seed Factors.f9_16_16 (by decide +kernel))
    642090 762324 (by decide +kernel)

private theorem edge28 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,444090,865475) :=
  holds_pair r28 hn hn14 numeric28 (common_from r28.seed Factors.f7_24_7 (by decide +kernel))
    444090 865475 (by decide +kernel)

private theorem edge29 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,814090,725950) :=
  holds_pair r29 hn hn14 numeric29 (common_from r29.seed Factors.f6_19_21 (by decide +kernel))
    814090 725950 (by decide +kernel)

private theorem edge30 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,813090,726287) :=
  holds_pair r30 hn hn14 numeric30 (common_from r30.seed Factors.f6_19_21 (by decide +kernel))
    813090 726287 (by decide +kernel)

theorem block1 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (2,7,751090,683831),
  (2,7,850090,679710),
  (5,13,687090,967969),
  (3,11,537090,786230),
  (3,11,520090,802509),
  (11,13,895090,943123),
  (3,11,620090,686781),
  (5,13,732090,948001),
  (3,11,434090,881039),
  (3,11,478090,837354),
  (2,13,828090,985733),
  (2,5,868090,688454),
  (3,11,577090,734078),
  (3,11,546090,754242),
  (3,11,464090,847818),
  (3,11,510090,813129),
  (5,7,764090,707431),
  (2,5,792090,742403),
  (3,13,655090,938867),
  (5,13,783090,930491),
  (5,13,806090,883538),
  (2,13,854090,974043),
  (3,11,667090,609789),
  (3,11,414090,924752),
  (3,11,368090,959028),
  (3,11,439090,873257),
  (5,7,642090,762324),
  (3,11,444090,865475),
  (2,5,814090,725950),
  (2,5,813090,726287)] :=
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
    (holds_cons (edge25 hn hn14)
    (holds_cons (edge26 hn hn14)
    (holds_cons (edge27 hn hn14)
    (holds_cons (edge28 hn hn14)
    (holds_cons (edge29 hn hn14)
    (holds_cons (edge30 hn hn14)
    holds_nil))))))))))))))))))))))))))))))

end Erdos699.Peaks.Fourteen.Rows
