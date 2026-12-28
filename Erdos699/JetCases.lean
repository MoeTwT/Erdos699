module

public import Erdos699.JetPeel
public import Erdos699.JetWeights

/-!
# The degree-185 interpolation tests for 2015, 5102 and 1025

These are implications. The independent modular computations are not
imported into Lean. Both conclusions concern one specific exponent profile,
not the existence of an exceptional row.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid

variable {K : Type} [Field K] [CharZero K]

theorem test_2015_1025 (h : Interpolates (points K) residualA 186)
    (f : Plane K) (hf : f ≠ 0) (m : Fin 8 → ℕ)
    (hm : ∀ i, f ∈ pointIdeal (points K i) ^ m (row i)) :
    (∑ t, rowsA t * m t) ≤ 200 * f.totalDegree :=
  row_bound row weightsA (fun i => m (row i)) rowsA m totalsA (fun _ => le_rfl)
    (peel_bound (points K) (points_injective K) 200 186 weightsA residualA lineWeights
      hit line_total coverA safeA (line K) (by decide) h f hf _ hm)

theorem test_5102 (h : Interpolates (points K) residualB 186)
    (f : Plane K) (hf : f ≠ 0) (m : Fin 8 → ℕ)
    (hm : ∀ i, f ∈ pointIdeal (points K i) ^ m (row i)) :
    (∑ t, rowsB t * m t) ≤ 200 * f.totalDegree :=
  row_bound row weightsB (fun i => m (row i)) rowsB m totalsB (fun _ => le_rfl)
    (peel_bound (points K) (points_injective K) 200 186 weightsB residualB lineWeights
      hit line_total coverB safeB (line K) (by decide) h f hf _ hm)

end Erdos699.JetCover.Grid
