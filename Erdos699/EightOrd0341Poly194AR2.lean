module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.EightOrd0341Poly194AR2T0
public import Erdos699.EightOrd0341Poly194AR2T3
public import Erdos699.EightOrd0341Poly194AR2S
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem rowA2 : Signed.testRow L R 10765 m axis 2 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 6 := ht
  interval_cases t
  · exact Or.inr verifyA20
  · exact Or.inr lightA21
  · exact Or.inr lightA22
  · exact Or.inr verifyA23
  · exact Or.inr lightA24
  · exact Or.inr lightA25

end Erdos699.Peaks.Eight.Ord0341.P194
