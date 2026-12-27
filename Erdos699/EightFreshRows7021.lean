module

public import Erdos699.EightFreshCarry35_23_49_28
public import Erdos699.EightFreshCarry35_25_54_30
public import Erdos699.EightFreshCarry35_26_55_32
public import Erdos699.EightFreshCarry35_27_59_32
public import Erdos699.EightFreshFirst7021

/-!
# Joint two-prime bounds for the 7021 position pattern
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021Rows
open Slots Nine Nine.Combine Fourteen ProductBound Erdos699.Seven.Analytic

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem bound133 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut133.holds (levels n) :=
  fromCommon133 FreshCarry.f35_23_49_28 hn hn14

theorem bound134 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut134.holds (levels n) :=
  fromCommon134 FreshCarry.f35_23_49_28 hn hn14

theorem bound135 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut135.holds (levels n) :=
  fromCommon135 FreshCarry.f35_25_54_30 hn hn14

theorem bound136 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut136.holds (levels n) :=
  fromCommon136 FreshCarry.f35_25_54_30 hn hn14

theorem bound137 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut137.holds (levels n) :=
  fromCommon137 FreshCarry.f35_26_55_32 hn hn14

theorem bound138 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut138.holds (levels n) :=
  fromCommon138 FreshCarry.f35_27_59_32 hn hn14

end Erdos699.Peaks.Eight.Ord7021Rows
