module

public import Erdos699.EightOrd0143Poly232BData
public import Erdos699.EightOrd0143Poly232BR1T1
public import Erdos699.EightOrd0143Poly232BR1S

/-!
# Taylor checks for first coordinate 1, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem rowB1 : Symmetric.Row P Q 23500 m axis 1 := by
  intro t ht hu
  have h : t < 7 := by omega
  interval_cases t
  · exact Or.inr verifyB11
  · exact Or.inr verifyB12
  · exact Or.inr verifyB13
  · exact Or.inr verifyB14
  · exact Or.inr verifyB15
  · exact Or.inr verifyB16

end Erdos699.Peaks.Eight.Ord0143.P232
