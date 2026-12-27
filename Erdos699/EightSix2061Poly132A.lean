module

public import Erdos699.EightSix2061Poly132AR0
public import Erdos699.EightSix2061Poly132AR1
public import Erdos699.EightSix2061Poly132AR2
public import Erdos699.EightSix2061Poly132AR3
public import Erdos699.EightSix2061Poly132AR4
public import Erdos699.EightSix2061Poly132AR5

/-!
# Signed interpolation certificate for form A, degree 132
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P132

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem goodA : Signed.Good L R 132 1727 m axis := by
  apply Signed.check (h:=2230) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end Erdos699.Peaks.Eight.Six2061.P132
