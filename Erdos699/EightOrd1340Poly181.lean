module

public import Erdos699.EightOrd1340Poly181Identity
public import Erdos699.EightOrd1340Poly181A
public import Erdos699.EightOrd1340Poly181B

/-!
# Nonvanishing of the degree-181 pair
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.P181

set_option exponentiation.threshold 1000000000

theorem witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^10753 * n^(93+93+181) ∧ Covers j (n-j) F m :=
  witness_of_good goodA goodB hij hj hn

end Erdos699.Peaks.Eight.Ord1340.P181
