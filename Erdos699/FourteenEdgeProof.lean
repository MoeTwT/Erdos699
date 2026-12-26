module

public import Erdos699.FourteenEdges
public import Erdos699.FourteenEdgeProof1
public import Erdos699.FourteenEdgeProof2
public import Erdos699.FourteenEdgeProof3
public import Erdos699.FourteenEdgeProof4
public import Erdos699.FourteenEdgeProof5
public import Erdos699.FourteenEdgeProof6
public import Erdos699.FourteenEdgeProof7

/-!
# Validity of every split in the edge table
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem edges_hold {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) : Holds n edges :=
  (holds_append (Rows.block1 hn hn14)
    (holds_append (Rows.block2 hn hn14)
    (holds_append (Rows.block3 hn hn14)
    (holds_append (Rows.block4 hn hn14)
    (holds_append (Rows.block5 hn hn14)
    (holds_append (Rows.block6 hn hn14)
    (Rows.block7 hn hn14)))))))

end Erdos699.Peaks.Fourteen
