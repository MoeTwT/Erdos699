module

public import Erdos699.EightOrd0431Poly178AData
public import Erdos699.EightOrd0431Poly178AR1T1
public import Erdos699.EightOrd0431Poly178AR1S
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.P178
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem rowA1 : Signed.testRow L R 10031 m axis 1 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 7 := ht
  interval_cases t
  · exact Or.inr lightA10
  · exact Or.inr verifyA11
  · exact Or.inr lightA12
  · exact Or.inr lightA13
  · exact Or.inr lightA14
  · exact Or.inr lightA15
  · exact Or.inr lightA16

end Erdos699.Peaks.Eight.Ord0431.P178
