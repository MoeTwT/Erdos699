module

public import Erdos699.EightFreshWeights25

/-!
# The sixteen joint estimates for the powers of 2 and 5

The same estimates enter three different decision trees.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.Pairs
open Nine

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 1000000000

structure Bounds (n : ℕ) : Prop where
  h0 : cut0.holds (levels n)
  h1 : cut1.holds (levels n)
  h2 : cut2.holds (levels n)
  h3 : cut3.holds (levels n)
  h4 : cut4.holds (levels n)
  h5 : cut5.holds (levels n)
  h6 : cut6.holds (levels n)
  h7 : cut7.holds (levels n)
  h8 : cut8.holds (levels n)
  h9 : cut9.holds (levels n)
  h10 : cut10.holds (levels n)
  h11 : cut11.holds (levels n)
  h12 : cut12.holds (levels n)
  h13 : cut13.holds (levels n)
  h14 : cut14.holds (levels n)
  h15 : cut15.holds (levels n)

end Erdos699.Peaks.Eight.Ord0431.Pairs
