module

public import Erdos699.EightOrd0143Poly232BData
public import Erdos699.EightOrd0143Poly232BR2T3
public import Erdos699.EightOrd0143Poly232BR2T4
public import Erdos699.EightOrd0143Poly232BR2S

/-!
# Taylor checks for first coordinate 2, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem rowB2 : Symmetric.Row P Q 23500 m axis 2 := by
  intro t ht hu
  have h : t < 6 := by omega
  interval_cases t
  · exact Or.inr verifyB22
  · exact Or.inr verifyB23
  · exact Or.inr verifyB24
  · exact Or.inr verifyB25

end Erdos699.Peaks.Eight.Ord0143.P232
