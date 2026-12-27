module

public import Erdos699.EightSix2061Poly74AR0
public import Erdos699.EightSix2061Poly74AR1
public import Erdos699.EightSix2061Poly74AR2
public import Erdos699.EightSix2061Poly74AR3
public import Erdos699.EightSix2061Poly74AR4
public import Erdos699.EightSix2061Poly74AR5

/-!
# Signed interpolation certificate for form A, degree 74
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem goodA : Signed.Good L R 74 512 m axis := by
  apply Signed.check (h:=794) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end Erdos699.Peaks.Eight.Six2061.P74
