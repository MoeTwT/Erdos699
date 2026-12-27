module

public import Erdos699.EightOrd1340Poly181BData
public import Erdos699.EightOrd1340Poly181BR4T3
public import Erdos699.EightOrd1340Poly181BR4S
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.P181
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem rowB4 : Signed.testRow P Q 11443 m axis 4 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 4 := ht
  interval_cases t
  · exact Or.inr lightB40
  · exact Or.inr lightB41
  · exact Or.inr lightB42
  · exact Or.inr verifyB43

end Erdos699.Peaks.Eight.Ord1340.P181
