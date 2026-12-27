module

public import Erdos699.EightHkCorners1340
public import Erdos699.EightHkPrices1340
public import Erdos699.EightOrd1340First

/-!
# Using the four numerator bounds in the order 1340

The 147 initial estimates and the four groups of determinant estimates
certify every row of the decision tree. The resulting strict inequality
is incompatible with one of the two interpolation estimates.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340
open Nine Nine.Combine Hk
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1000000000

structure Ranks : Prop where
  h23b : PairRank 1997 0 3955 4048 171 3918 149160
  h27a : PairRank 2345 4676 2979 0 288 4597 81400
  h27b : PairRank 2250 4108 3642 0 564 4680 97620
  h27c : PairRank 2277 4565 3158 0 177 4493 91650

theorem valid_given (hr : Ranks) {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    ProductTree.Valid table (levels n) := by
  intro v hv
  rw [← List.take_append_drop 147 table] at hv
  rcases List.mem_append.mp hv with h|h
  · exact first_bounds hin.large hin.hn14 v h
  exact last_bounds
    (price23b hr.h23b (by decide) hin)
    (price27a hr.h27a (by decide) hin)
    (price27b hr.h27b (by decide) hin)
    (price27c hr.h27c (by decide) hin)
    v h

theorem upper_given (hr : Ranks) {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Quad.dot ⟨102,58,53,107⟩ (levels n) < 232998500 ∨
    Quad.dot ⟨52,34,26,75⟩ (levels n) < 136998500 :=
  upper (valid_given hr hin) (levels_max (le_trans (by decide) hin.hn14))

end Erdos699.Peaks.Eight.Ord1340
