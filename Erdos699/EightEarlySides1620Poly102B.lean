module

public import Erdos699.EightEarlySides1620Poly102BR0
public import Erdos699.EightEarlySides1620Poly102BR1
public import Erdos699.EightEarlySides1620Poly102BR2
public import Erdos699.EightEarlySides1620Poly102BR3
public import Erdos699.EightEarlySides1620Poly102BR4
public import Erdos699.EightEarlySides1620Poly102BR5

/-!
# Signed interpolation certificate for form B, degree 102
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1620.P102

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem goodB : Signed.Good P Q 102 2021 m axis := by
  apply Signed.check (h:=2410) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end Erdos699.Peaks.Eight.Sides1620.P102
