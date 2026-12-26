module

public import Erdos699.SevenJoint021Rows
public import Erdos699.SevenJointExclude021
public import Erdos699.SevenCRT021
public import Erdos699.SevenUGcd1_3_3
public import Erdos699.SevenUGcd1_4_4
public import Erdos699.SevenUGcd2_2_5
public import Erdos699.SevenRGcd2_3_6
public import Erdos699.SevenUGcd2_5_9
public import Erdos699.SevenUGcd2_7_8
public import Erdos699.SevenUGcd3_5_9
public import Erdos699.SevenUGcd3_7_7
public import Erdos699.SevenUGcd3_11_12
public import Erdos699.SevenUGcd4_4_7
public import Erdos699.SevenUGcd4_6_9
public import Erdos699.SevenUGcd4_9_9
public import Erdos699.SevenUGcd5_7_14
public import Erdos699.SevenUGcd5_10_11
public import Erdos699.SevenUGcd5_11_11
public import Erdos699.SevenUGcd5_13_15
public import Erdos699.SevenUGcd7_10_16
public import Erdos699.SevenUGcd7_19_21
public import Erdos699.SevenUGcd8_9_14
public import Erdos699.SevenUGcd8_21_24
public import Erdos699.SevenUGcd8_32_33
public import Erdos699.SevenUGcd11_24_24
public import Erdos699.SevenUGcd11_28_28
public import Erdos699.SevenUGcd12_17_28
public import Erdos699.SevenUGcd13_31_31
public import Erdos699.SevenUGcd14_17_24
public import Erdos699.SevenUGcd14_31_31
public import Erdos699.SevenUGcd15_34_34
public import Erdos699.SevenUGcd17_39_39
public import Erdos699.SevenUGcd20_25_34
public import Erdos699.SevenUGcd22_47_47
public import Erdos699.SevenUGcd25_54_54
public import Erdos699.SevenUGcd31_69_69
public import Erdos699.SevenUGcd39_47_67
public import Erdos699.SevenUGcd40_48_69
public import Erdos699.SevenUGcd47_98_98
public import Erdos699.SevenUGcd66_81_113
public import Erdos699.SevenUGcd105_130_179

/-!
# Exclusion of the order (0,2,1)

The peak at five lies on the middle term and the peak at two lies at n.
The 48 truncated bounds are combined with two interpolation estimates.
-/

@[expose] public section
namespace Erdos699.Seven
open JointPade.Rows021

private theorem proof_u95 : u95.seed.common := by
  intro k s hk hs
  exact Analytic.U1_3_3.factor_u95 ((show 4686612 ≤ u95.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u79 : u79.seed.common := by
  intro k s hk hs
  exact Analytic.U1_4_4.factor_u79 ((show 1925002 ≤ u79.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u131 : u131.seed.common := by
  intro k s hk hs
  exact Analytic.U2_2_5.factor_u131 ((show 4157232 ≤ u131.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u121 : u121.seed.common := by
  intro k s hk hs
  exact Analytic.R2_3_6.factor_t31246 ((show 392872 ≤ u121.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u123 : u123.seed.common := by
  intro k s hk hs
  exact Analytic.U2_5_9.factor_u123 ((show 1240610 ≤ u123.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u94 : u94.seed.common := by
  intro k s hk hs
  exact Analytic.U2_7_8.factor_u94 ((show 1477574 ≤ u94.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u98 : u98.seed.common := by
  intro k s hk hs
  exact Analytic.U3_5_9.factor_u98 ((show 3822814 ≤ u98.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z1 : z1.seed.common := by
  intro k s hk hs
  exact Analytic.U3_7_7.factor_z1 ((show 4466242 ≤ z1.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u91 : u91.seed.common := by
  intro k s hk hs
  exact Analytic.U3_11_12.factor_u91 ((show 1683071 ≤ u91.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u85 : u85.seed.common := by
  intro k s hk hs
  exact Analytic.U4_4_7.factor_u85 ((show 1141720 ≤ u85.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u96 : u96.seed.common := by
  intro k s hk hs
  exact Analytic.U4_6_9.factor_u96 ((show 3886296 ≤ u96.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z4 : z4.seed.common := by
  intro k s hk hs
  exact Analytic.U4_9_9.factor_z4 ((show 4185675 ≤ z4.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u112 : u112.seed.common := by
  intro k s hk hs
  exact Analytic.U5_7_14.factor_u112 ((show 3472200 ≤ u112.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u6 : u6.seed.common := by
  intro k s hk hs
  exact Analytic.U5_10_11.factor_u6 ((show 3346692 ≤ u6.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z12 : z12.seed.common := by
  intro k s hk hs
  exact Analytic.U5_11_11.factor_z12 ((show 4291905 ≤ z12.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u110 : u110.seed.common := by
  intro k s hk hs
  exact Analytic.U5_13_15.factor_u110 ((show 4387007 ≤ u110.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u103 : u103.seed.common := by
  intro k s hk hs
  exact Analytic.U7_10_16.factor_u103 ((show 2820489 ≤ u103.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u106 : u106.seed.common := by
  intro k s hk hs
  exact Analytic.U7_19_21.factor_u106 ((show 4594585 ≤ u106.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_b15658 : b15658.seed.common := by
  intro k s hk hs
  exact Analytic.U8_9_14.factor_b15658 ((show 1091481 ≤ b15658.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u107 : u107.seed.common := by
  intro k s hk hs
  exact Analytic.U8_21_24.factor_u107 ((show 4092168 ≤ u107.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u76 : u76.seed.common := by
  intro k s hk hs
  exact Analytic.U8_32_33.factor_u76 ((show 1185861 ≤ u76.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z14 : z14.seed.common := by
  intro k s hk hs
  exact Analytic.U11_24_24.factor_z14 ((show 3937956 ≤ z14.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u80 : u80.seed.common := by
  intro k s hk hs
  exact Analytic.U11_28_28.factor_u80 ((show 3318134 ≤ u80.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_u105 : u105.seed.common := by
  intro k s hk hs
  exact Analytic.U12_17_28.factor_u105 ((show 3259955 ≤ u105.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z0 : z0.seed.common := by
  intro k s hk hs
  exact Analytic.U13_31_31.factor_z0 ((show 3018225 ≤ z0.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_b14163 : b14163.seed.common := by
  intro k s hk hs
  exact Analytic.U14_17_24.factor_b14163 ((show 916469 ≤ b14163.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z8 : z8.seed.common := by
  intro k s hk hs
  exact Analytic.U14_31_31.factor_z8 ((show 3043586 ≤ z8.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z3 : z3.seed.common := by
  intro k s hk hs
  exact Analytic.U15_34_34.factor_z3 ((show 2767600 ≤ z3.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z2 : z2.seed.common := by
  intro k s hk hs
  exact Analytic.U17_39_39.factor_z2 ((show 4818971 ≤ z2.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_b1714 : b1714.seed.common := by
  intro k s hk hs
  exact Analytic.U20_25_34.factor_b1714 ((show 636381 ≤ b1714.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z16 : z16.seed.common := by
  intro k s hk hs
  exact Analytic.U22_47_47.factor_z16 ((show 4031795 ≤ z16.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z15 : z15.seed.common := by
  intro k s hk hs
  exact Analytic.U25_54_54.factor_z15 ((show 3504592 ≤ z15.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z6 : z6.seed.common := by
  intro k s hk hs
  exact Analytic.U31_69_69.factor_z6 ((show 2733180 ≤ z6.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_b13040 : b13040.seed.common := by
  intro k s hk hs
  exact Analytic.U39_47_67.factor_b13040 ((show 659350 ≤ b13040.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_b13075 : b13075.seed.common := by
  intro k s hk hs
  exact Analytic.U40_48_69.factor_b13075 ((show 642475 ≤ b13075.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_z17 : z17.seed.common := by
  intro k s hk hs
  exact Analytic.U47_98_98.factor_z17 ((show 1939218 ≤ z17.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_b10319 : b10319.seed.common := by
  intro k s hk hs
  exact Analytic.U66_81_113.factor_b10319 ((show 387247 ≤ b10319.seed.t by decide +kernel).trans hk) hs _ _ _

private theorem proof_b10792 : b10792.seed.common := by
  intro k s hk hs
  exact Analytic.U105_130_179.factor_b10792 ((show 243080 ≤ b10792.seed.t by decide +kernel).trans hk) hs _ _ _

theorem no021 {n : ℕ} (hb : Bad n) (hs : AtSlots n 0 2 1) : False := by
  have hn := floor021 hb hs
  have hn7 : 7 ≤ n := by
    obtain ⟨_,hj,hjn,_⟩ := hb
    clear hn
    omega
  exact JointPade.exclude021 hn hb hs (all_of_common hn hn7 hs
    proof_u6 proof_u76 proof_u79 proof_u80 proof_u85
    proof_u91 proof_u94 proof_u95 proof_u96 proof_u98
    proof_u103 proof_u105 proof_u106 proof_u107 proof_u110
    proof_u112 proof_u121 proof_u123 proof_u131 proof_z0
    proof_z1 proof_z2 proof_z3 proof_z4 proof_z6
    proof_z8 proof_z12 proof_z14 proof_z15 proof_z16
    proof_z17 proof_b1714 proof_b10319 proof_b10792 proof_b13040
    proof_b13075 proof_b14163 proof_b15658)

end Erdos699.Seven
