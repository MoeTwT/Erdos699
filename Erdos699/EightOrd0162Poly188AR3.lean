module

public import Erdos699.EightOrd0162Poly188AData
public import Erdos699.EightOrd0162Poly188AR3T4
public import Erdos699.EightOrd0162Poly188AR3S

/-!
# Taylor checks for first coordinate 3, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem rowA3 : Symmetric.Row L R 11946 m axis 3 := by
  intro t ht hu
  have h : t < 5 := by omega
  interval_cases t
  · exact Or.inr verifyA33
  · exact Or.inr verifyA34

end Erdos699.Peaks.Eight.Ord0162.P188
