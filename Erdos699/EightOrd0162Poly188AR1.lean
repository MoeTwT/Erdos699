module

public import Erdos699.EightOrd0162Poly188AData
public import Erdos699.EightOrd0162Poly188AR1T1
public import Erdos699.EightOrd0162Poly188AR1T2
public import Erdos699.EightOrd0162Poly188AR1T3
public import Erdos699.EightOrd0162Poly188AR1T4
public import Erdos699.EightOrd0162Poly188AR1S

/-!
# Taylor checks for first coordinate 1, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem rowA1 : Symmetric.Row L R 11946 m axis 1 := by
  intro t ht hu
  have h : t < 7 := by omega
  interval_cases t
  · exact Or.inr verifyA11
  · exact Or.inr verifyA12
  · exact Or.inr verifyA13
  · exact Or.inr verifyA14
  · exact Or.inl (by decide +kernel)
  · exact Or.inr verifyA16

end Erdos699.Peaks.Eight.Ord0162.P188
