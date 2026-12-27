module

public import Erdos699.EightOrd0431Poly178AR0
public import Erdos699.EightOrd0431Poly178AR1
public import Erdos699.EightOrd0431Poly178AR2
public import Erdos699.EightOrd0431Poly178AR3
public import Erdos699.EightOrd0431Poly178AR4
public import Erdos699.EightOrd0431Poly178AR5

/-!
# Signed interpolation certificate for form A, degree 178
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.P178

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem goodA : Signed.Good L R 178 9353 m axis := by
  apply Signed.check (h:=10031) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end Erdos699.Peaks.Eight.Ord0431.P178
