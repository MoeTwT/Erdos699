module

public import Erdos699.EightOuterBox

/-! # Full vanishing on a chosen set of cells -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Adapt
open Finset

def cost (S : Finset (ℕ × ℕ)) (t s : ℕ) : ℕ :=
  if (t,s) ∈ S then 0 else Focus.jet t s / 3

end Erdos699.Peaks.Eight.Quint.Pencil.Adapt
