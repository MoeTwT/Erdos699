module

public import Erdos699.EightOrd1340Poly181AData
public import Erdos699.EightOrd1340Poly181AR3T2
public import Erdos699.EightOrd1340Poly181AR3T3
public import Erdos699.EightOrd1340Poly181AR3T4
public import Erdos699.EightOrd1340Poly181AR3S
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 3 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.P181
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem rowA3 : Signed.testRow L R 11443 m axis 3 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 5 := ht
  interval_cases t
  · exact Or.inr lightA30
  · exact Or.inr lightA31
  · exact Or.inr verifyA32
  · exact Or.inr verifyA33
  · exact Or.inr verifyA34

end Erdos699.Peaks.Eight.Ord1340.P181
