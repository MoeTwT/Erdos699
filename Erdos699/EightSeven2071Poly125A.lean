module

public import Erdos699.EightSeven2071Poly125AR0
public import Erdos699.EightSeven2071Poly125AR1
public import Erdos699.EightSeven2071Poly125AR2
public import Erdos699.EightSeven2071Poly125AR3
public import Erdos699.EightSeven2071Poly125AR4
public import Erdos699.EightSeven2071Poly125AR5

/-!
# Signed interpolation certificate for form A, degree 125
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071.P125

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem goodA : Signed.Good L R 125 1640 m axis := by
  apply Signed.check (h:=2116) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end Erdos699.Peaks.Eight.Seven2071.P125
