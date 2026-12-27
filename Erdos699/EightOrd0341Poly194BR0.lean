module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.EightOrd0341Poly194BR0T2
public import Erdos699.EightOrd0341Poly194BR0S
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 0 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem rowB0 : Signed.testRow P Q 10765 m axis 0 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 8 := ht
  interval_cases t
  · exact Or.inr lightB00
  · exact Or.inr lightB01
  · exact Or.inr verifyB02
  · exact Or.inr lightB03
  · exact Or.inr lightB04
  · exact Or.inr lightB05
  · exact Or.inr lightB06
  · exact Or.inr lightB07

end Erdos699.Peaks.Eight.Ord0341.P194
