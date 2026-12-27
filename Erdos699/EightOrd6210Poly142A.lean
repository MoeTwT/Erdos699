module

public import Erdos699.EightOrd6210Poly142AR0
public import Erdos699.EightOrd6210Poly142AR1
public import Erdos699.EightOrd6210Poly142AR2
public import Erdos699.EightOrd6210Poly142AR3
public import Erdos699.EightOrd6210Poly142AR4
public import Erdos699.EightOrd6210Poly142AR5

/-!
# Signed interpolation certificate for form A, degree 142
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.P142

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem goodA : Signed.Good L R 142 3878 m axis := by
  apply Signed.check (h:=4419) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end Erdos699.Peaks.Eight.Ord6210.P142
