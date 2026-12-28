module

public import Erdos699.EightOrd0162Poly188AData
public import Erdos699.EightOrd0162Poly188AR2T2
public import Erdos699.EightOrd0162Poly188AR2T3
public import Erdos699.EightOrd0162Poly188AR2T5
public import Erdos699.EightOrd0162Poly188AR2S

/-!
# Taylor checks for first coordinate 2, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem rowA2 : Symmetric.Row L R 11946 m axis 2 := by
  intro t ht hu
  have h : t < 6 := by omega
  interval_cases t
  · exact Or.inr verifyA22
  · exact Or.inr verifyA23
  · exact Or.inr verifyA24
  · exact Or.inr verifyA25

end Erdos699.Peaks.Eight.Ord0162.P188
