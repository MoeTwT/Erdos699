module

public import Erdos699.EightEarlySides1620Poly102AR0
public import Erdos699.EightEarlySides1620Poly102AR1
public import Erdos699.EightEarlySides1620Poly102AR2
public import Erdos699.EightEarlySides1620Poly102AR3
public import Erdos699.EightEarlySides1620Poly102AR4
public import Erdos699.EightEarlySides1620Poly102AR5

/-!
# Signed interpolation certificate for form A, degree 102
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1620.P102

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem goodA : Signed.Good L R 102 2021 m axis := by
  apply Signed.check (h:=2410) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end Erdos699.Peaks.Eight.Sides1620.P102
