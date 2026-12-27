module

public import Erdos699.EightOrd0341Poly194Identity
public import Erdos699.EightOrd0341Poly194A
public import Erdos699.EightOrd0341Poly194B

/-!
# Nonvanishing of the degree-194 pair
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194

set_option exponentiation.threshold 1000000000

theorem witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^10026 * n^(100+100+194) ∧ Covers j (n-j) F m :=
  witness_of_good goodA goodB hij hj hn

end Erdos699.Peaks.Eight.Ord0341.P194
