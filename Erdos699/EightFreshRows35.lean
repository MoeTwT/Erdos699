module

public import Erdos699.EightFreshCarry35_13_24_18i1900
public import Erdos699.EightFreshCarry35_21_39_29i2050
public import Erdos699.EightFreshCarry35_25_39_35
public import Erdos699.EightFreshCarry35_25_52_32
public import Erdos699.EightFreshCarry35_26_54_33i2450
public import Erdos699.EightFreshCarry35_31_57_42
public import Erdos699.EightFreshWeights35

/-!
# Joint bounds for the powers of 3 and 5
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OrdRows
open Slots Nine Nine.Combine Fourteen ProductBound Erdos699.Seven.Analytic

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem bound0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut0.holds (levels n) :=
  fromCommon0 FreshCarry.f35_13_24_18i1900 hn hn14

theorem bound1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut1.holds (levels n) :=
  fromCommon1 FreshCarry.f35_21_39_29i2050 hn hn14

theorem bound2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut2.holds (levels n) :=
  fromCommon2 FreshCarry.f35_21_39_29i2050 hn hn14

theorem bound3 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut3.holds (levels n) :=
  fromCommon3 FreshCarry.f35_26_54_33i2450 hn hn14

theorem bound4 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut4.holds (levels n) :=
  fromCommon4 FreshCarry.f35_26_54_33i2450 hn hn14

theorem bound5 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut5.holds (levels n) :=
  fromCommon5 FreshCarry.f35_25_52_32 hn hn14

theorem bound6 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut6.holds (levels n) :=
  fromCommon6 FreshCarry.f35_25_52_32 hn hn14

theorem bound7 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut7.holds (levels n) :=
  fromCommon7 FreshCarry.f35_31_57_42 hn hn14

theorem bound8 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut8.holds (levels n) :=
  fromCommon8 FreshCarry.f35_31_57_42 hn hn14

theorem bound9 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut9.holds (levels n) :=
  fromCommon9 FreshCarry.f35_31_57_42 hn hn14

theorem bound10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut10.holds (levels n) :=
  fromCommon10 FreshCarry.f35_31_57_42 hn hn14

theorem bound11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut11.holds (levels n) :=
  fromCommon11 FreshCarry.f35_25_39_35 hn hn14

end Erdos699.Peaks.Eight.OrdRows
