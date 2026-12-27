module

public import Erdos699.EightOrd0143Poly232AData
public import Erdos699.EightOrd0143Poly232AR3T3
public import Erdos699.EightOrd0143Poly232AR3T4

/-!
# Taylor checks for first coordinate 3, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem rowA3 : Symmetric.Row L R 23500 m axis 3 := by
  intro t ht hu
  have h : t < 5 := by omega
  interval_cases t
  · exact Or.inr verifyA33
  · exact Or.inr verifyA34

end Erdos699.Peaks.Eight.Ord0143.P232
