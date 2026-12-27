module

public import Erdos699.EightOrd0143Poly232Identity
public import Erdos699.EightOrd0143Poly232A
public import Erdos699.EightOrd0143Poly232B

/-!
# Nonvanishing of the degree-232 pair
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232

set_option exponentiation.threshold 1000000000

theorem witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^22616 * n^(118+118+232) ∧ Covers j (n-j) F m :=
  witness_of_good goodA goodB hij hj hn

end Erdos699.Peaks.Eight.Ord0143.P232
