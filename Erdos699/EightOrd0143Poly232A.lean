module

public import Erdos699.EightOrd0143Poly232ASymL
public import Erdos699.EightOrd0143Poly232ASymR
public import Erdos699.EightOrd0143Poly232AR0
public import Erdos699.EightOrd0143Poly232AR1
public import Erdos699.EightOrd0143Poly232AR2
public import Erdos699.EightOrd0143Poly232AR3

/-!
# Symmetric interpolation certificate for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem goodA : Symmetric.Good L R 232 22616 m axis := by
  apply Symmetric.check (h:=23500) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) symL symR
  intro s hs
  interval_cases s
  · exact rowA0
  · exact rowA1
  · exact rowA2
  · exact rowA3

end Erdos699.Peaks.Eight.Ord0143.P232
