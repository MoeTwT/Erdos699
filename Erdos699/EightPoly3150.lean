module

public import Erdos699.EightLead3150
public import Erdos699.EightPoly3150A
public import Erdos699.EightPoly3150B

/-!
# A nonzero interpolation witness for positions 3, 1, 5, 0
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172

set_option exponentiation.threshold 100000000

theorem witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^3657 * n^(108+108+172) ∧ Covers j (n-j) F m :=
  witnessOfGood goodA goodB hij hj hn

end Erdos699.Peaks.Eight.P3150Case172
