module

public import Erdos699.EightOrd0162Poly188AData
public import Erdos699.EightOrd0162Poly188AR0T0
public import Erdos699.EightOrd0162Poly188AR0T1
public import Erdos699.EightOrd0162Poly188AR0T3
public import Erdos699.EightOrd0162Poly188AR0T4
public import Erdos699.EightOrd0162Poly188AR0S

/-!
# Taylor checks for first coordinate 0, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem rowA0 : Symmetric.Row L R 11946 m axis 0 := by
  intro t ht hu
  have h : t < 8 := by omega
  interval_cases t
  · exact Or.inr verifyA00
  · exact Or.inr verifyA01
  · exact Or.inr verifyA02
  · exact Or.inr verifyA03
  · exact Or.inr verifyA04
  · exact Or.inr verifyA05
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

end Erdos699.Peaks.Eight.Ord0162.P188
