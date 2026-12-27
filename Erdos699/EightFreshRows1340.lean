module

public import Erdos699.EightFreshCarry57_15_35_22i3000
public import Erdos699.EightFreshCarry57_19_40_30i2300
public import Erdos699.EightFreshCarry57_23_49_36i2100
public import Erdos699.EightFreshCarry57_25_54_39i3050
public import Erdos699.EightFreshRows35
public import Erdos699.EightFreshRows57
public import Erdos699.EightFreshWeights1340

/-!
# Joint two-prime bounds for the 1340 position pattern
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.Pairs
open Slots Nine Nine.Combine Fourteen ProductBound Erdos699.Seven.Analytic

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem bound136 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut136.holds (levels n) :=
  fromCommon136 FreshCarry.f57_15_35_22i3000 hn hn14

theorem bound137 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut137.holds (levels n) :=
  fromCommon137 FreshCarry.f57_15_35_22i3000 hn hn14

theorem bound138 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut138.holds (levels n) :=
  fromCommon138 FreshCarry.f57_19_40_30i2300 hn hn14

theorem bound139 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut139.holds (levels n) :=
  fromCommon139 FreshCarry.f57_19_40_30i2300 hn hn14

theorem bound141 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut141.holds (levels n) :=
  fromCommon141 FreshCarry.f57_23_49_36i2100 hn hn14

theorem bound142 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut142.holds (levels n) :=
  fromCommon142 FreshCarry.f57_25_54_39i3050 hn hn14

theorem bound143 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut143.holds (levels n) :=
  fromCommon143 FreshCarry.f57_25_54_39i3050 hn hn14

theorem bound103 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut103.holds (levels n) :=
  OrdRows.bound11 hn hn14

theorem bound133 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut133.holds (levels n) :=
  OrdRows.bound2 hn hn14

theorem bound134 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut134.holds (levels n) :=
  OrdRows.bound13 hn hn14

theorem bound135 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut135.holds (levels n) :=
  OrdRows.bound12 hn hn14

theorem bound140 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut140.holds (levels n) :=
  OrdRows.bound15 hn hn14

theorem bound144 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut144.holds (levels n) :=
  OrdRows.bound17 hn hn14

theorem bound145 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut145.holds (levels n) :=
  OrdRows.bound16 hn hn14

theorem bound146 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut146.holds (levels n) :=
  OrdRows.bound18 hn hn14

end Erdos699.Peaks.Eight.Ord1340.Pairs
