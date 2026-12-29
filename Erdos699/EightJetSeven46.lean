module

public import Erdos699.EightJetSeven

/-!
# Removing the symmetric degree-46 obstruction in characteristic seven

The first diagonal has assigned mass 59. After its removal the same line
is forced again. The remaining steps use only the two axes and diagonals
of slope −1. The two omitted corners have prescribed multiplicity zero.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open Forced

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def orders46 : Fin 36 → ℕ :=
  ![15,8,8,3,5,3,11,12,12,11,9,9,8,9,9,0,4,2,2,4,0,
    0,6,11,10,11,6,0,0,2,7,13,13,7,2,0]

def schedule46 : List Direction :=
  [(1,0),(1,0),(1,3),(1,0),(1,4),(1,6),(1,3),(0,0),
   (0,1),(1,0),(1,6),(1,4),(1,3),(2,0),(2,1),(1,0),
   (1,6),(0,3),(0,0),(0,1),(0,2),(1,3),(1,4),(1,0),
   (1,6),(0,4),(1,3),(0,0),(0,3),(0,1),(0,4),(0,2),
   (1,0),(1,4),(1,6),(1,3),(0,0),(0,1),(0,3),(0,4),
   (0,2),(1,0),(1,6),(0,0),(0,1),(0,2),(0,3)]

theorem checked46 : passes hit7 schedule46 46 (fun i => orders46 (src i)) = true := by
  decide +kernel

theorem zero46_mod {F : Plane (ZMod 7)} (hd : F.totalDegree ≤ 46)
    (hm : ∀ i, F ∈ pointIdeal (pts (ZMod 7) i) ^ orders46 (src i)) : F = 0 :=
  zero_of_passes distinct incidence checked46 hd hm

end Erdos699.JetCover.Grid.Seven
