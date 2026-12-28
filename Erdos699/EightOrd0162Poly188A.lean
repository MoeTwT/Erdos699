module

public import Erdos699.EightOrd0162Poly188ASymL
public import Erdos699.EightOrd0162Poly188ASymR
public import Erdos699.EightOrd0162Poly188AR0
public import Erdos699.EightOrd0162Poly188AR1
public import Erdos699.EightOrd0162Poly188AR2
public import Erdos699.EightOrd0162Poly188AR3

/-!
# Symmetric interpolation certificate for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem goodA : Symmetric.Good L R 188 11230 m axis := by
  apply Symmetric.check (h:=11946) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) symL symR
  intro s hs
  interval_cases s
  · exact rowA0
  · exact rowA1
  · exact rowA2
  · exact rowA3

end Erdos699.Peaks.Eight.Ord0162.P188
