module

public import Erdos699.NineJet

/-!
# Assemble separate point proofs into the original column-nine checker

The order at a point is recomputed from the original profiles.
Only the proof of the packed equality is split into blocks.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Interpolation.Compact
open Erdos699.Seven.Jet

noncomputable def point (L : List (List ℕ)) (h : ℕ) (m axis : ℕ → ℕ) (s t : ℕ) : Bool :=
  let r := m (s+t) - (axis s + axis t)
  decide (r = 0) || decide (Dense.widePack L h r s t 0 = 0)

theorem of_zero {L : List (List ℕ)} {h s t : ℕ} {m axis : ℕ → ℕ}
    (hz : m (s+t) - (axis s + axis t) = 0) : point L h m axis s t = true := by
  simp only [point, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inl hz

theorem of_pack {L : List (List ℕ)} {h r s t : ℕ} {m axis : ℕ → ℕ}
    (hr : m (s+t) - (axis s + axis t) = r)
    (hp : Dense.widePack L h r s t 0 = 0) : point L h m axis s t = true := by
  simp only [point, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr (hr.symm ▸ hp)

theorem row_of_points {L : List (List ℕ)} {h s : ℕ} {m axis : ℕ → ℕ}
    (hs : ∀ t, t < 9 - s → point L h m axis s t = true) : row L h m axis s = true := by
  change (List.range (9-s)).all (point L h m axis s) = true
  exact List.all_eq_true.mpr fun t ht => hs t (List.mem_range.mp ht)

end Erdos699.Peaks.Nine.Interpolation.Compact
