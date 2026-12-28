module

public import Erdos699.EightOrd0162Poly188BSymP
public import Erdos699.EightOrd0162Poly188BSymQ
public import Erdos699.EightOrd0162Poly188BR0
public import Erdos699.EightOrd0162Poly188BR1
public import Erdos699.EightOrd0162Poly188BR2
public import Erdos699.EightOrd0162Poly188BR3

/-!
# Symmetric interpolation certificate for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem goodB : Symmetric.Good P Q 188 11230 m axis := by
  apply Symmetric.check (h:=11946) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) symP symQ
  intro s hs
  interval_cases s
  · exact rowB0
  · exact rowB1
  · exact rowB2
  · exact rowB3

end Erdos699.Peaks.Eight.Ord0162.P188
