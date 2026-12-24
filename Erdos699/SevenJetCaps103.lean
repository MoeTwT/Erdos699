module

public import Erdos699.SevenPairSums

/-!
# A weighted upper bound for offsets (1,0,3)

This tree uses the same ordinary and factorial-ratio bounds as the pair sums.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.CapTree

set_option exponentiation.threshold 7000000
set_option maxRecDepth 100000
set_option maxHeartbeats 35000000

private def w103 : ℕ → ℕ
  | 2 => 15
  | 3 => 22
  | _ => 11

private def tree103 : Tree :=
  (.split 21 (.split 14 (.split 13 (.split 29 .leaf .leaf) (.split 26 (.split 38 .leaf .leaf) .leaf)) (.split 41 (.split 19 (.split 18 (.split 16 .leaf .leaf) (.split 44 .leaf .leaf)) (.split 45 (.split 46 .leaf .leaf) .leaf)) (.split 40 .leaf (.split 38 (.split 39 .leaf .leaf) (.split 37 .leaf .leaf))))) (.split 23 (.split 22 (.split 42 .leaf .leaf) (.split 43 .leaf .leaf)) (.split 25 (.split 24 .leaf .leaf) (.split 28 .leaf .leaf))))

private theorem check103 :
    check ((jetRows58.map Ten.edge ++ ratioEdges).map (scaleEdge w103))
      88775 (starting w103) tree103 = true := by decide +kernel

theorem cap103 {n : ℕ} (hn : 2^524288 ≤ n) :
    15 * Ten.level n 7 2 + 22 * Ten.level n 7 3 + 11 * Ten.level n 7 5 ≤ 88775 :=
  checked_weight hn w103 jet_rows58_ok (ratio_edges_ok hn) tree103 check103

end Erdos699.Seven
