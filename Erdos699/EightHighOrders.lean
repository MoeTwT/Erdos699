module

public import Erdos699.NineWeight

/-! # Occupied row bounds for the twenty-four mark argument

The coordinates refer, in order, to rows 5, 1, 0 and 2 of placement 5102.
Each alternative records a componentwise lower bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Nine

set_option Elab.async false

def HighOrders (d : ℕ) (v : Quad) : Prop :=
  match d with
  | 11 => Quad.LE ⟨3,4,2,4⟩ v
  | 12 => Quad.LE ⟨3,4,3,4⟩ v ∨
      Quad.LE ⟨4,3,4,3⟩ v
  | 14 => Quad.LE ⟨3,4,4,5⟩ v ∨
      Quad.LE ⟨4,4,4,4⟩ v ∨
      Quad.LE ⟨5,3,6,2⟩ v
  | 15 => Quad.LE ⟨3,5,4,5⟩ v ∨
      Quad.LE ⟨4,5,4,4⟩ v ∨
      Quad.LE ⟨5,3,6,3⟩ v
  | 16 => Quad.LE ⟨4,5,4,5⟩ v ∨
      Quad.LE ⟨4,5,5,4⟩ v ∨
      Quad.LE ⟨5,3,7,3⟩ v ∨
      Quad.LE ⟨5,4,5,4⟩ v ∨
      Quad.LE ⟨5,6,3,5⟩ v
  | 17 => Quad.LE ⟨3,5,5,6⟩ v ∨
      Quad.LE ⟨4,5,4,6⟩ v ∨
      Quad.LE ⟨5,5,4,5⟩ v ∨
      Quad.LE ⟨5,6,3,6⟩ v ∨
      Quad.LE ⟨6,3,7,3⟩ v
  | 18 => Quad.LE ⟨4,5,5,6⟩ v ∨
      Quad.LE ⟨5,5,5,5⟩ v ∨
      Quad.LE ⟨5,6,4,6⟩ v ∨
      Quad.LE ⟨5,7,3,6⟩ v ∨
      Quad.LE ⟨7,3,8,3⟩ v
  | 19 => Quad.LE ⟨4,6,5,6⟩ v ∨
      Quad.LE ⟨5,6,5,5⟩ v ∨
      Quad.LE ⟨5,7,4,6⟩ v ∨
      Quad.LE ⟨6,4,8,3⟩ v ∨
      Quad.LE ⟨6,5,6,5⟩ v ∨
      Quad.LE ⟨6,7,3,7⟩ v
  | 20 => Quad.LE ⟨5,6,5,6⟩ v ∨
      Quad.LE ⟨5,6,6,5⟩ v ∨
      Quad.LE ⟨5,7,4,6⟩ v ∨
      Quad.LE ⟨6,5,6,5⟩ v ∨
      Quad.LE ⟨7,4,8,4⟩ v
  | _ => False

end Erdos699.Peaks.Eight.Quint.Geo
