module

public import Erdos699.EightEq7021Poly127BR0
public import Erdos699.EightEq7021Poly127BR1
public import Erdos699.EightEq7021Poly127BR2
public import Erdos699.EightEq7021Poly127BR3
public import Erdos699.EightEq7021Poly127BR4
public import Erdos699.EightEq7021Poly127BR5

/-!
# Signed interpolation certificate for form B, degree 127
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021.P127

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem goodB : Signed.Good P Q 127 2249 m axis := by
  apply Signed.check (h:=2733) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)
  intro s hs
  interval_cases s
  · exact rowB0
  · exact rowB1
  · exact rowB2
  · exact rowB3
  · exact rowB4
  · exact rowB5
  · exact rowB6
  · exact rowB7

end Erdos699.Peaks.Eight.Ord7021.P127
