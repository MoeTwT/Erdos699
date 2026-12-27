module

public import Erdos699.EightOrd0143Poly232AData
public import Erdos699.EightOrd0143Poly232AR0T0
public import Erdos699.EightOrd0143Poly232AR0T1
public import Erdos699.EightOrd0143Poly232AR0T2
public import Erdos699.EightOrd0143Poly232AR0S

/-!
# Taylor checks for first coordinate 0, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem rowA0 : Symmetric.Row L R 23500 m axis 0 := by
  intro t ht hu
  have h : t < 8 := by omega
  interval_cases t
  · exact Or.inr verifyA00
  · exact Or.inr verifyA01
  · exact Or.inr verifyA02
  · exact Or.inr verifyA03
  · exact Or.inr verifyA04
  · exact Or.inr verifyA05
  · exact Or.inr verifyA06
  · exact Or.inr verifyA07

end Erdos699.Peaks.Eight.Ord0143.P232
