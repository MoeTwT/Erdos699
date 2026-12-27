module

public import Erdos699.EightSigned
public import Erdos699.SevenJetDenseWide

/-!
# Assemble separate checks of Taylor equality for two triangular tables
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Signed.Compact
open Erdos699.Seven.Jet

noncomputable def point (L R : Table) (h : ℕ) (m axis : ℕ → ℕ) (s t : ℕ) : Bool :=
  let r := m (s+t) - (axis s + axis t)
  decide (r = 0) || decide (Dense.widePack L h r s t 0 = Dense.widePack R h r s t 0)

theorem of_zero {L R : Table} {h s t : ℕ} {m axis : ℕ → ℕ}
    (hz : m (s+t) - (axis s + axis t) = 0) : point L R h m axis s t = true := by
  simp only [point, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inl hz

theorem of_pack {L R : Table} {h r s t : ℕ} {m axis : ℕ → ℕ}
    (hr : m (s+t) - (axis s + axis t) = r)
    (hp : Dense.widePack L h r s t 0 = Dense.widePack R h r s t 0) :
    point L R h m axis s t = true := by
  simp only [point, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr (hr.symm ▸ hp)

theorem row_of_points {L R : Table} {h s : ℕ} {m axis : ℕ → ℕ}
    (hs : ∀ t, t < 8 - s → point L R h m axis s t = true) : testRow L R h m axis s = true := by
  change (List.range (8-s)).all (point L R h m axis s) = true
  exact List.all_eq_true.mpr fun t ht => hs t (List.mem_range.mp ht)

end Erdos699.Peaks.Eight.Signed.Compact
