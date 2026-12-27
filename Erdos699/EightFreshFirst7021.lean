module

public import Erdos699.EightFreshRows35
public import Erdos699.EightFreshRows57
public import Erdos699.EightFreshWeights7021

/-!
# Two-prime bounds shared by the position patterns 6210 and 7021
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021Rows
open Slots Nine Nine.Combine Fourteen ProductBound Erdos699.Seven.Analytic

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem bound90 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut90.holds (levels n) :=
  OrdRows.bound0 hn hn14

theorem bound91 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut91.holds (levels n) :=
  OrdRows.bound1 hn hn14

theorem bound92 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut92.holds (levels n) :=
  OrdRows.bound2 hn hn14

theorem bound93 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut93.holds (levels n) :=
  OrdRows.bound3 hn hn14

theorem bound94 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut94.holds (levels n) :=
  OrdRows.bound5 hn hn14

theorem bound95 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut95.holds (levels n) :=
  OrdRows.bound6 hn hn14

theorem bound96 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut96.holds (levels n) :=
  OrdRows.bound7 hn hn14

theorem bound97 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut97.holds (levels n) :=
  OrdRows.bound11 hn hn14

theorem bound98 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut98.holds (levels n) :=
  OrdRows.bound13 hn hn14

theorem bound99 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut99.holds (levels n) :=
  OrdRows.bound15 hn hn14

theorem bound100 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut100.holds (levels n) :=
  OrdRows.bound16 hn hn14

theorem bound101 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut101.holds (levels n) :=
  OrdRows.bound17 hn hn14

theorem bound102 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut102.holds (levels n) :=
  OrdRows.bound18 hn hn14

end Erdos699.Peaks.Eight.Ord7021Rows
