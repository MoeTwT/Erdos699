module

public import Erdos699.EightTripleProfile

/-! # The two families of placements and their four-prime profiles -/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine

def Duo (x : Quad) : Prop := x = ⟨0,6,1,2⟩ ∨ x = ⟨0,2,1,6⟩

def Cross (x y : Quad) : Prop :=
  (Duo x ∧ placement y) ∨ (placement x ∧ Duo y)

def sums0612 : List ℕ :=
  [0,700000,555000,1330000,610000,1475000,1180000,2030000,
   637000,1350000,1192000,1967000,1265000,2112000,1820000,2720000]

def sums0216 : List ℕ :=
  [0,700000,630000,1330000,650000,1475000,1280000,2105000,
   610000,1350000,1240000,1980000,1265000,2100000,1895000,2730000]

def crossTable (x : Quad) : List ℕ :=
  if x = ⟨0,6,1,2⟩ then sums0612 else if x = ⟨0,2,1,6⟩ then sums0216 else table x

end Erdos699.Peaks.Eight.ShortSpan.Three
