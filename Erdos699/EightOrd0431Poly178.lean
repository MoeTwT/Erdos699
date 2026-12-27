module

public import Erdos699.EightOrd0431Poly178Identity
public import Erdos699.EightOrd0431Poly178A
public import Erdos699.EightOrd0431Poly178B

/-!
# Nonvanishing of the degree-178 pair
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.P178

set_option exponentiation.threshold 1000000000

theorem witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^9353 * n^(90+90+178) ∧ Covers j (n-j) F m :=
  witness_of_good goodA goodB hij hj hn

end Erdos699.Peaks.Eight.Ord0431.P178
