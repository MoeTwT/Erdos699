module

public import Erdos699.EightOrd0162Poly188Identity
public import Erdos699.EightOrd0162Poly188A
public import Erdos699.EightOrd0162Poly188B

/-!
# Nonvanishing of the degree-188 pair
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188

set_option exponentiation.threshold 1000000000

theorem witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^11230 * n^(252+252+188) ∧ Covers j (n-j) F m :=
  witness_of_good goodA goodB hij hj hn

end Erdos699.Peaks.Eight.Ord0162.P188
