module

public import Erdos699.EightHkInput1340
public import Erdos699.EightP23bRank
public import Erdos699.EightP27aRank
public import Erdos699.EightP27bRank
public import Erdos699.EightP27cRank

/-!
# Unconditional upper bounds for the order 1340
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340
open Nine FourPoint

theorem ranks : Ranks :=
  ⟨P23bFloor.uniform_rank, P27aFloor.uniform_rank,
   P27bFloor.uniform_rank, P27cFloor.uniform_rank⟩

theorem valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    ProductTree.Valid table (levels n) :=
  valid_given ranks hin

theorem upper_at {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Quad.dot ⟨102,58,53,107⟩ (levels n) < 232998500 ∨
    Quad.dot ⟨52,34,26,75⟩ (levels n) < 136998500 :=
  upper_given ranks hin

end Erdos699.Peaks.Eight.Ord1340
