module

public import Erdos699.SevenJoint102Rows
public import Erdos699.SevenJointExclude102
public import Erdos699.SevenLargeCRT
public import Erdos699.SevenGcd1_2_2
public import Erdos699.SevenGcd2_3_3
public import Erdos699.SevenRGcd2_3_6
public import Erdos699.SevenTGcd3_5_5
public import Erdos699.SevenGcd4_4_7
public import Erdos699.SevenGcd4_5_10
public import Erdos699.SevenGcd5_7_10
public import Erdos699.SevenTGcd6_9_13
public import Erdos699.SevenTGcd9_16_27
public import Erdos699.SevenTGcd11_20_20
public import Erdos699.SevenTGcd13_21_28
public import Erdos699.SevenTGcd16_27_34
public import Erdos699.SevenTGcd21_35_45
public import Erdos699.SevenTGcd31_52_52
public import Erdos699.SevenTGcd31_53_53

import all Erdos699.SevenGcd4_5_10

/-!
# Exclusion of the order (1,0,2)

The peak at two lies on the middle term and the peak at three lies at n.
The 25 truncated bounds are combined with two interpolation estimates.
-/

@[expose] public section
namespace Erdos699.Seven
open JointPade.Rows102

private theorem proof_t4 : t4.seed.common := by
  intro k s hk hs
  exact Analytic.D1_2_2.factor_c4 ((show 1450456 ≤ t4.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31442 : t31442.seed.common := by
  intro k s hk hs
  exact Analytic.D1_2_2.factor_c4 ((show 1450456 ≤ t31442.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t24703 : t24703.seed.common := by
  intro k s hk hs
  exact Analytic.D2_3_3.factor_c2596 ((show 384068 ≤ t24703.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31461 : t31461.seed.common := by
  intro k s hk hs
  exact Analytic.R2_3_6.factor_t31246 ((show 392872 ≤ t31461.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t31482 : t31482.seed.common := by
  intro k s hk hs
  exact Analytic.T3_5_5.factor_t31482 ((show 2409172 ≤ t31482.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t24759 : t24759.seed.common := by
  intro k s hk hs
  exact Analytic.D4_4_7.factor_c2650 ((show 422977 ≤ t24759.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t78 : t78.seed.common := by
  intro k s hk hs
  exact Analytic.D4_5_10.factor_c69 ((show 401176 ≤ t78.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t73 : t73.seed.common := by
  intro k s hk hs
  exact Analytic.common (x := 20) (y := 25) (z := 50)
    Analytic.D4_5_10.upper Analytic.D4_5_10.lower ((show 401176 ≤ t73.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t118 : t118.seed.common := by
  intro k s hk hs
  exact Analytic.D5_7_10.factor_c101 ((show 1267390 ≤ t118.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t246 : t246.seed.common := by
  intro k s hk hs
  exact Analytic.T6_9_13.factor_t246 ((show 1225083 ≤ t246.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t34070 : t34070.seed.common := by
  intro k s hk hs
  exact Analytic.T9_16_27.factor_t34070 ((show 1875855 ≤ t34070.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t33954 : t33954.seed.common := by
  intro k s hk hs
  exact Analytic.T11_20_20.factor_t33954 ((show 2079448 ≤ t33954.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t2726 : t2726.seed.common := by
  intro k s hk hs
  exact Analytic.T13_21_28.factor_t2726 ((show 1089069 ≤ t2726.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t3476 : t3476.seed.common := by
  intro k s hk hs
  exact Analytic.T16_27_34.factor_t3476 ((show 870413 ≤ t3476.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t4181 : t4181.seed.common := by
  intro k s hk hs
  exact Analytic.T21_35_45.factor_t4181 ((show 1328899 ≤ t4181.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t40807 : t40807.seed.common := by
  intro k s hk hs
  exact Analytic.T31_52_52.factor_t40807 ((show 1619880 ≤ t40807.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_t41016 : t41016.seed.common := by
  intro k s hk hs
  exact Analytic.T31_53_53.factor_t41016 ((show 1584491 ≤ t41016.seed.t by decide +kernel).trans hk) hs _ _ _

theorem no102 {n : ℕ} (hb : Bad n) (hs : AtSlots n 1 0 2) : False := by
  have hn := floor_large hb
  have hn7 : 7 ≤ n := by
    obtain ⟨_,hj,hjn,_⟩ := hb
    clear hn
    omega
  exact JointPade.exclude102 hn hb hs (all_of_common hn hn7 hs
    proof_t24703 proof_t4 proof_t78 proof_t31461 proof_t4181
    proof_t246 proof_t41016 proof_t2726 proof_t40807 proof_t31482
    proof_t34070 proof_t31442 proof_t33954 proof_t3476 proof_t24759
    proof_t73 proof_t118)

end Erdos699.Seven
