module

public import Erdos699.EightFreshCarry25_10_32_43i2600
public import Erdos699.EightFreshCarry25_11_36_46i2600
public import Erdos699.EightFreshCarry25_11_38_46i2600
public import Erdos699.EightFreshCarry25_12_38_53i2600
public import Erdos699.EightFreshCarry25_13_38_64i2600
public import Erdos699.EightFreshCarry25_13_40_61i2600
public import Erdos699.EightFreshCarry25_5_16_21i2600
public import Erdos699.EightFreshCarry25_5_17_21i2600
public import Erdos699.EightFreshCarry25_6_21_25i2600
public import Erdos699.EightFreshCarry25_6_22_25i2600
public import Erdos699.EightFreshCarry25_6_23_25i2600
public import Erdos699.EightFreshCarry25_7_22_31i2600
public import Erdos699.EightFreshCarry25_8_25_34i2600
public import Erdos699.EightFreshCarry25_8_25_36i2600
public import Erdos699.EightFreshCarry25_9_28_41i2600
public import Erdos699.EightFreshCarry25_9_28_42i2600
public import Erdos699.EightFreshWeights25

/-!
# Joint bounds for the powers of 2 and 5
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.Pairs
open Slots Nine Nine.Combine Fourteen ProductBound Erdos699.Seven.Analytic

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem bound0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut0.holds (levels n) :=
  fromCommon0 FreshCarry.f25_13_38_64i2600 hn hn14

theorem bound1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut1.holds (levels n) :=
  fromCommon1 FreshCarry.f25_11_38_46i2600 hn hn14

theorem bound2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut2.holds (levels n) :=
  fromCommon2 FreshCarry.f25_6_22_25i2600 hn hn14

theorem bound3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut3.holds (levels n) :=
  fromCommon3 FreshCarry.f25_11_36_46i2600 hn hn14

theorem bound4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut4.holds (levels n) :=
  fromCommon4 FreshCarry.f25_9_28_42i2600 hn hn14

theorem bound5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut5.holds (levels n) :=
  fromCommon5 FreshCarry.f25_10_32_43i2600 hn hn14

theorem bound6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut6.holds (levels n) :=
  fromCommon6 FreshCarry.f25_12_38_53i2600 hn hn14

theorem bound7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut7.holds (levels n) :=
  fromCommon7 FreshCarry.f25_8_25_36i2600 hn hn14

theorem bound8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut8.holds (levels n) :=
  fromCommon8 FreshCarry.f25_6_21_25i2600 hn hn14

theorem bound9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut9.holds (levels n) :=
  fromCommon9 FreshCarry.f25_5_16_21i2600 hn hn14

theorem bound10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut10.holds (levels n) :=
  fromCommon10 FreshCarry.f25_9_28_41i2600 hn hn14

theorem bound11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut11.holds (levels n) :=
  fromCommon11 FreshCarry.f25_6_23_25i2600 hn hn14

theorem bound12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut12.holds (levels n) :=
  fromCommon12 FreshCarry.f25_8_25_34i2600 hn hn14

theorem bound13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut13.holds (levels n) :=
  fromCommon13 FreshCarry.f25_13_40_61i2600 hn hn14

theorem bound14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut14.holds (levels n) :=
  fromCommon14 FreshCarry.f25_7_22_31i2600 hn hn14

theorem bound15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut15.holds (levels n) :=
  fromCommon15 FreshCarry.f25_5_17_21i2600 hn hn14

end Erdos699.Peaks.Eight.Ord0431.Pairs
