module

public import Erdos699.EightEarlyFlatSevenPoly96AR0
public import Erdos699.EightEarlyFlatSevenPoly96AR1
public import Erdos699.EightEarlyFlatSevenPoly96AR2
public import Erdos699.EightEarlyFlatSevenPoly96AR3
public import Erdos699.EightEarlyFlatSevenPoly96AR4
public import Erdos699.EightEarlyFlatSevenPoly96AR5

/-!
# Signed interpolation certificate for form A, degree 96
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatSeven.P96

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem goodA : Signed.Good L R 96 2869 m axis := by
  apply Signed.check (h:=3235) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end Erdos699.Peaks.Eight.FlatSeven.P96
