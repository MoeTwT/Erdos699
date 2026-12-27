module

public import Erdos699.EightEarlyFlatThreePoly87AR0
public import Erdos699.EightEarlyFlatThreePoly87AR1
public import Erdos699.EightEarlyFlatThreePoly87AR2

/-!
# Signed polynomial of degree 87 checked across all rows
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatThree.P87

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem goodA : Signed.Good L R 87 1585 m axis := by
  apply Signed.check (h:=1917) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)
  intro s hs
  interval_cases s
  · exact rowA0
  · exact rowA1
  · exact rowA2
  · exact rowA3
  · exact rowA4
  · exact rowA5
  · exact rowA6
  · exact rowA7

end Erdos699.Peaks.Eight.FlatThree.P87
