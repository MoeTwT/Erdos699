module

public import Erdos699.SevenJoint201Rows
public import Erdos699.SevenLargeCRT
public import Erdos699.SevenGcd1_2_2
public import Erdos699.SevenGcd1_4_4
public import Erdos699.SevenGcd2_3_3
public import Erdos699.SevenGcd2_5_5
public import Erdos699.SevenGcd3_4_12
public import Erdos699.SevenGcd3_7_7
public import Erdos699.SevenGcd4_4_7
public import Erdos699.SevenGcd4_5_10
public import Erdos699.SevenGcd4_7_14
public import Erdos699.SevenGcd5_7_10
public import Erdos699.SevenGcd6_7_10
public import Erdos699.SevenGcd6_11_18
public import Erdos699.SevenGcd7_15_15
public import Erdos699.SevenGcd9_11_15
public import Erdos699.SevenGcd9_19_19
public import Erdos699.SevenGcd9_20_20
public import Erdos699.SevenGcd10_11_17
public import Erdos699.SevenGcd10_12_17
public import Erdos699.SevenGcd11_24_24
public import Erdos699.SevenGcd12_15_20

/-!
# Exclusion of the order (2,0,1)

Two of the three peak powers lie on the ends of the progression.
The peak at five is on the middle term. All analytic bounds are
certified independently of the row number.
-/

@[expose] public section
namespace Erdos699.Seven
open JointPade.Rows201

private theorem proof_c4 : c4.seed.common := by
  intro k s hk hs
  exact Analytic.D1_2_2.factor_c4 ((show 1450456 ≤ c4.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c4900 : c4900.seed.common := by
  intro k s hk hs
  exact Analytic.D1_2_2.factor_c4 ((show 1450456 ≤ c4900.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c1176 : c1176.seed.common := by
  intro k s hk hs
  exact Analytic.D1_4_4.factor_c1176 ((show 712051 ≤ c1176.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c2596 : c2596.seed.common := by
  intro k s hk hs
  exact Analytic.D2_3_3.factor_c2596 ((show 384068 ≤ c2596.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c4934 : c4934.seed.common := by
  intro k s hk hs
  exact Analytic.D2_5_5.factor_c4934 ((show 1717954 ≤ c4934.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c5025 : c5025.seed.common := by
  intro k s hk hs
  exact Analytic.D3_4_12.factor_c5025 ((show 1472957 ≤ c5025.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c4990 : c4990.seed.common := by
  intro k s hk hs
  exact Analytic.D3_7_7.factor_c4990 ((show 1648539 ≤ c4990.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c2650 : c2650.seed.common := by
  intro k s hk hs
  exact Analytic.D4_4_7.factor_c2650 ((show 422977 ≤ c2650.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c2653 : c2653.seed.common := by
  intro k s hk hs
  exact Analytic.D4_4_7.factor_c2653 ((show 422977 ≤ c2653.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c2725 : c2725.seed.common := by
  intro k s hk hs
  exact Analytic.D4_5_10.factor_c2725 ((show 401176 ≤ c2725.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c69 : c69.seed.common := by
  intro k s hk hs
  exact Analytic.D4_5_10.factor_c69 ((show 401176 ≤ c69.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c5189 : c5189.seed.common := by
  intro k s hk hs
  exact Analytic.D4_7_14.factor_c5189 ((show 1650909 ≤ c5189.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c101 : c101.seed.common := by
  intro k s hk hs
  exact Analytic.D5_7_10.factor_c101 ((show 1267390 ≤ c101.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c104 : c104.seed.common := by
  intro k s hk hs
  exact Analytic.D5_7_10.factor_c104 ((show 1267390 ≤ c104.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c2820 : c2820.seed.common := by
  intro k s hk hs
  exact Analytic.D6_7_10.factor_c2820 ((show 408744 ≤ c2820.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c5710 : c5710.seed.common := by
  intro k s hk hs
  exact Analytic.D6_11_18.factor_c5710 ((show 1596264 ≤ c5710.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c5867 : c5867.seed.common := by
  intro k s hk hs
  exact Analytic.D7_15_15.factor_c5867 ((show 1553764 ≤ c5867.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c3427 : c3427.seed.common := by
  intro k s hk hs
  exact Analytic.D9_11_15.factor_c3427 ((show 355782 ≤ c3427.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c6900 : c6900.seed.common := by
  intro k s hk hs
  exact Analytic.D9_19_19.factor_c6900 ((show 1843243 ≤ c6900.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_a9 : a9.seed.common := by
  intro k s hk hs
  exact Analytic.D9_20_20.factor_a9 ((show 1740584 ≤ a9.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c3676 : c3676.seed.common := by
  intro k s hk hs
  exact Analytic.D10_11_17.factor_c3676 ((show 331409 ≤ c3676.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_c3750 : c3750.seed.common := by
  intro k s hk hs
  exact Analytic.D10_12_17.factor_c3750 ((show 319025 ≤ c3750.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_a11 : a11.seed.common := by
  intro k s hk hs
  exact Analytic.D11_24_24.factor_a11 ((show 1453577 ≤ a11.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_a12 : a12.seed.common := by
  intro k s hk hs
  exact Analytic.D12_15_20.factor_a12 ((show 396150 ≤ a12.seed.t by decide +kernel).trans hk) hs _ _ _

theorem no201 {n : ℕ} (hb : Bad n) (hs : AtSlots n 2 0 1) : False :=
  exclude_of_common (floor_large hb) hb hs
    proof_c3750 proof_c3676 proof_c3427 proof_c5710 proof_c5189
    proof_c2820 proof_c101 proof_c104 proof_c2725 proof_c5025
    proof_c69 proof_c6900 proof_c5867 proof_c4990 proof_c2650
    proof_c2653 proof_c4934 proof_c1176 proof_c2596 proof_c4
    proof_c4900 proof_a12 proof_a11 proof_a9

end Erdos699.Seven
