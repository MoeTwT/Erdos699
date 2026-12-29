module

public import Erdos699.EightJetTransfer
public import Erdos699.EightJetSeven46

/-!
# A characteristic-zero obstruction on the triangular grid

The finite-field test has no genus or irreducibility assumption. It works
directly with multiplicity lower bounds, before selecting any factor.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open Forced

set_option Elab.async false
set_option maxHeartbeats 1000000

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {K : Type} [Field K] [CharZero K]

/-- Lift any successful line certificate on the reduced grid to a
statement about all degree-bounded curves in characteristic zero. -/
theorem vanishing {ls : List Direction} {d : ℕ} {m : Fin 36 → ℕ}
    (hc : passes hit7 ls d (fun i => m (src i)) = true)
    {F : Plane K} (hd : F.totalDegree ≤ d)
    (hm : ∀ i, F ∈ pointIdeal (points K i) ^ m i) : F = 0 := by
  let q (i : Fin 34) : Fin 2 → ℕ := ![x (src i),y (src i)]
  have hp (L : Type) [Field L] (i : Fin 34) : (fun z => (q i z : L)) = pts L i := by
    funext z
    rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;> rfl
  refine transfer (L:=ZMod 7) q (fun i => m (src i)) d ?_ hd ?_
  · intro G hG hg
    exact zero_of_passes distinct incidence hc hG (by simpa only [hp] using hg)
  · intro i
    rw [hp]
    exact hm (src i)

/-- The symmetric numerical obstruction at degree 46 cannot occur, even
for a reducible polynomial or an overestimate of its degree. -/
theorem zero46 {F : Plane K} (hd : F.totalDegree ≤ 46)
    (hm : ∀ i, F ∈ pointIdeal (points K i) ^ orders46 i) : F = 0 :=
  vanishing (m:=orders46) checked46 hd hm

end Erdos699.JetCover.Grid.Seven
