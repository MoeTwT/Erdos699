module

public import Erdos699.NineWeight

/-! # Lower bounds on the orders on rows 5, 1, 0 and 2 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Nine
set_option Elab.async false

def Orders (d : ℕ) (m : Quad) : Prop :=
  match d with
  | 21 => Quad.LE ⟨5,6,6,7⟩ m ∨
      Quad.LE ⟨5,7,5,7⟩ m ∨
      Quad.LE ⟨6,6,6,6⟩ m ∨
      Quad.LE ⟨6,7,5,6⟩ m ∨
      Quad.LE ⟨6,8,4,7⟩ m ∨
      Quad.LE ⟨7,4,9,4⟩ m ∨
      Quad.LE ⟨8,4,9,3⟩ m
  | 22 => Quad.LE ⟨5,7,6,7⟩ m ∨
      Quad.LE ⟨6,7,5,7⟩ m ∨
      Quad.LE ⟨6,7,6,6⟩ m ∨
      Quad.LE ⟨6,8,4,7⟩ m ∨
      Quad.LE ⟨7,5,9,4⟩ m ∨
      Quad.LE ⟨8,4,9,4⟩ m
  | 23 => Quad.LE ⟨5,7,6,8⟩ m ∨
      Quad.LE ⟨6,7,6,7⟩ m ∨
      Quad.LE ⟨6,7,7,6⟩ m ∨
      Quad.LE ⟨6,8,5,7⟩ m ∨
      Quad.LE ⟨7,8,4,8⟩ m ∨
      Quad.LE ⟨8,4,10,4⟩ m ∨
      Quad.LE ⟨8,6,7,6⟩ m
  | 24 => Quad.LE ⟨5,7,7,8⟩ m ∨
      Quad.LE ⟨6,7,7,7⟩ m ∨
      Quad.LE ⟨6,8,6,7⟩ m ∨
      Quad.LE ⟨7,9,4,9⟩ m ∨
      Quad.LE ⟨8,5,9,6⟩ m ∨
      Quad.LE ⟨8,5,10,4⟩ m ∨
      Quad.LE ⟨8,6,8,6⟩ m
  | 25 => Quad.LE ⟨5,8,7,8⟩ m ∨
      Quad.LE ⟨6,7,7,8⟩ m ∨
      Quad.LE ⟨6,8,6,8⟩ m ∨
      Quad.LE ⟨7,7,7,7⟩ m ∨
      Quad.LE ⟨7,9,5,8⟩ m ∨
      Quad.LE ⟨8,5,10,5⟩ m ∨
      Quad.LE ⟨8,5,11,4⟩ m ∨
      Quad.LE ⟨8,6,8,7⟩ m ∨
      Quad.LE ⟨8,9,4,9⟩ m
  | 26 => Quad.LE ⟨6,8,7,8⟩ m ∨
      Quad.LE ⟨7,8,7,7⟩ m ∨
      Quad.LE ⟨7,9,6,8⟩ m ∨
      Quad.LE ⟨8,7,8,7⟩ m ∨
      Quad.LE ⟨9,5,10,6⟩ m ∨
      Quad.LE ⟨9,5,11,5⟩ m ∨
      Quad.LE ⟨10,5,11,4⟩ m
  | 27 => Quad.LE ⟨5,8,8,9⟩ m ∨
      Quad.LE ⟨6,8,7,9⟩ m ∨
      Quad.LE ⟨7,8,7,8⟩ m ∨
      Quad.LE ⟨7,8,8,7⟩ m ∨
      Quad.LE ⟨7,9,6,8⟩ m ∨
      Quad.LE ⟨8,10,5,9⟩ m ∨
      Quad.LE ⟨9,5,11,5⟩ m ∨
      Quad.LE ⟨9,7,8,7⟩ m ∨
      Quad.LE ⟨10,5,12,4⟩ m
  | _ => False

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
