module

public import Erdos699.EightOrd0143Poly232BData
public import Erdos699.EightOrd0143Poly232BR3T3
public import Erdos699.EightOrd0143Poly232BR3T4

/-!
# Taylor checks for first coordinate 3, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem rowB3 : Symmetric.Row P Q 23500 m axis 3 := by
  intro t ht hu
  have h : t < 5 := by omega
  interval_cases t
  · exact Or.inr verifyB33
  · exact Or.inr verifyB34

end Erdos699.Peaks.Eight.Ord0143.P232
