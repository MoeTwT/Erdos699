module

public import Erdos699.EightDoubleSound
public import Erdos699.EightMoreFast

/-!
# Possible free sections of a nonic

Write loss = 4 + number of simple points - number of distinct points.
The four losses are nonnegative and their sum is at most one.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false

def loss (r : Row) := 4+r.singles-r.count

def rowList (t : ℕ) := (rows t 9).filter (fun r => decide (r.singles ≤ 2 ∧ loss r ≤ 1))

def Valid (t : ℕ) (r : Row) : Prop :=
  r.total = 9 ∧ (∀ i, t < i → i < 8 → r.get i = 0) ∧ r.singles ≤ 2 ∧ loss r ≤ 1

theorem mem_list {t : ℕ} (ht : t < 8) {r : Row} (h : Valid t r) : r ∈ rowList t :=
  List.mem_filter.mpr ⟨mem_rows ht h.1 h.2.1,decide_eq_true h.2.2⟩

end Erdos699.Peaks.Eight.Quint.Nonic
