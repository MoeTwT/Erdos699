module

public import Erdos699.EightFreshCarry57_10_23_15i1700
public import Erdos699.EightFreshCarry57_20_42_31i1750
public import Erdos699.EightFreshCarry57_21_50_30i2850
public import Erdos699.EightFreshCarry57_25_72_36i3400
public import Erdos699.EightFreshCarry57_3_6_5i840
public import Erdos699.EightFreshWeights57

/-!
# Joint bounds for the powers of 5 and 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OrdRows
open Slots Nine Nine.Combine Fourteen ProductBound Erdos699.Seven.Analytic

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem bound12 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut12.holds (levels n) :=
  fromCommon12 FreshCarry.f57_10_23_15i1700 hn hn14

theorem bound13 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut13.holds (levels n) :=
  fromCommon13 FreshCarry.f57_10_23_15i1700 hn hn14

theorem bound14 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut14.holds (levels n) :=
  fromCommon14 FreshCarry.f57_20_42_31i1750 hn hn14

theorem bound15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut15.holds (levels n) :=
  fromCommon15 FreshCarry.f57_21_50_30i2850 hn hn14

theorem bound16 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut16.holds (levels n) :=
  fromCommon16 FreshCarry.f57_25_72_36i3400 hn hn14

theorem bound17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut17.holds (levels n) :=
  fromCommon17 FreshCarry.f57_25_72_36i3400 hn hn14

theorem bound18 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut18.holds (levels n) :=
  fromCommon18 FreshCarry.f57_3_6_5i840 hn hn14

end Erdos699.Peaks.Eight.OrdRows
