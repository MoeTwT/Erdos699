module

public import Erdos699.EightOrd0143Poly232BData
public import Erdos699.EightOrd0143Poly232BR0T0
public import Erdos699.EightOrd0143Poly232BR0T1
public import Erdos699.EightOrd0143Poly232BR0T2
public import Erdos699.EightOrd0143Poly232BR0S

/-!
# Taylor checks for first coordinate 0, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem rowB0 : Symmetric.Row P Q 23500 m axis 0 := by
  intro t ht hu
  have h : t < 8 := by omega
  interval_cases t
  · exact Or.inr verifyB00
  · exact Or.inr verifyB01
  · exact Or.inr verifyB02
  · exact Or.inr verifyB03
  · exact Or.inr verifyB04
  · exact Or.inr verifyB05
  · exact Or.inr verifyB06
  · exact Or.inr verifyB07

end Erdos699.Peaks.Eight.Ord0143.P232
