module

public import Erdos699.SevenJoint120Rows
public import Erdos699.SevenLargeCRT
public import Erdos699.SevenGcd1_2_2
public import Erdos699.SevenGcd1_4_4
public import Erdos699.SevenGcd2_3_3
public import Erdos699.SevenRGcd2_3_6
public import Erdos699.SevenRGcd2_4_5
public import Erdos699.SevenRGcd3_5_5
public import Erdos699.SevenGcd3_7_7
public import Erdos699.SevenRGcd4_7_7
public import Erdos699.SevenRGcd4_7_12
public import Erdos699.SevenRGcd5_5_9
public import Erdos699.SevenRGcd5_6_11
public import Erdos699.SevenRGcd5_9_9
public import Erdos699.SevenGcd6_7_10
public import Erdos699.SevenRGcd7_12_12
public import Erdos699.SevenRGcd9_15_19
public import Erdos699.SevenRGcd13_22_22
public import Erdos699.SevenRGcd15_24_32
public import Erdos699.SevenRGcd20_33_33

import all Erdos699.SevenGcd6_7_10

/-!
# Exclusion of the order (1,2,0)

The peak at two lies on the middle term. The 31 truncated bounds
combine with the interpolation products of degrees 236 and 302.
-/

@[expose] public section
namespace Erdos699.Seven
open JointPade.Rows120

private theorem proof_t4 : t4.seed.common := by
  intro k s hk hs
  exact Analytic.D1_2_2.factor_c4 ((show 1450456 ≤ t4.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31228 : t31228.seed.common := by
  intro k s hk hs
  exact Analytic.D1_2_2.factor_c4 ((show 1450456 ≤ t31228.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t10140 : t10140.seed.common := by
  intro k s hk hs
  exact Analytic.D1_4_4.factor_c1176 ((show 712051 ≤ t10140.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t24542 : t24542.seed.common := by
  intro k s hk hs
  exact Analytic.D2_3_3.factor_c2596 ((show 384068 ≤ t24542.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31246 : t31246.seed.common := by
  intro k s hk hs
  exact Analytic.R2_3_6.factor_t31246 ((show 392872 ≤ t31246.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t24557 : t24557.seed.common := by
  intro k s hk hs
  exact Analytic.R2_3_6.factor_t24557 ((show 392872 ≤ t24557.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31248 : t31248.seed.common := by
  intro k s hk hs
  exact Analytic.R2_4_5.factor_t31248 ((show 2000308 ≤ t31248.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31266 : t31266.seed.common := by
  intro k s hk hs
  exact Analytic.R3_5_5.factor_t31266 ((show 2409172 ≤ t31266.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31317 : t31317.seed.common := by
  intro k s hk hs
  exact Analytic.D3_7_7.factor_c4990 ((show 1648539 ≤ t31317.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31339 : t31339.seed.common := by
  intro k s hk hs
  exact Analytic.R4_7_7.factor_t31339 ((show 2390579 ≤ t31339.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31445 : t31445.seed.common := by
  intro k s hk hs
  exact Analytic.R4_7_12.factor_t31445 ((show 1700368 ≤ t31445.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t24670 : t24670.seed.common := by
  intro k s hk hs
  exact Analytic.R5_5_9.factor_t24670 ((show 398570 ≤ t24670.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t24744 : t24744.seed.common := by
  intro k s hk hs
  exact Analytic.R5_6_11.factor_t24744 ((show 351053 ≤ t24744.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31455 : t31455.seed.common := by
  intro k s hk hs
  exact Analytic.R5_9_9.factor_t31455 ((show 2314053 ≤ t31455.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t24769 : t24769.seed.common := by
  intro k s hk hs
  exact Analytic.common (x := 24) (y := 28) (z := 40)
    Analytic.D6_7_10.upper Analytic.D6_7_10.lower ((show 408744 ≤ t24769.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31785 : t31785.seed.common := by
  intro k s hk hs
  exact Analytic.R7_12_12.factor_t31785 ((show 2331728 ≤ t31785.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t874 : t874.seed.common := by
  intro k s hk hs
  exact Analytic.R9_15_19.factor_t874 ((show 1043210 ≤ t874.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t34681 : t34681.seed.common := by
  intro k s hk hs
  exact Analytic.R13_22_22.factor_t34681 ((show 1911697 ≤ t34681.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t3277 : t3277.seed.common := by
  intro k s hk hs
  exact Analytic.R15_24_32.factor_t3277 ((show 954719 ≤ t3277.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t37181 : t37181.seed.common := by
  intro k s hk hs
  exact Analytic.R20_33_33.factor_t37181 ((show 1279670 ≤ t37181.seed.t by decide +kernel).trans hk) hs _ _ _

theorem no120 {n : ℕ} (hb : Bad n) (hs : AtSlots n 1 2 0) : False :=
  exclude_of_common (floor_large hb) hb hs
    proof_t4 proof_t31228 proof_t10140 proof_t31317 proof_t24542
    proof_t874 proof_t31455 proof_t31246 proof_t31266 proof_t31339
    proof_t31785 proof_t31445 proof_t34681 proof_t3277 proof_t37181
    proof_t24769 proof_t24557 proof_t24670 proof_t31248 proof_t24744

end Erdos699.Seven
