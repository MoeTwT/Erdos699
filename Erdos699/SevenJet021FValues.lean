module

public import Erdos699.SevenJet021FRows0
public import Erdos699.SevenJet021FRows1
public import Erdos699.SevenJet021FRows2
public import Erdos699.SevenJet021FRows3
public import Erdos699.SevenJet021FRows4
public import Erdos699.SevenJet021FRows5
public import Erdos699.SevenJet021FRows6
public import Erdos699.SevenJet021FRows7
public import Erdos699.SevenJet021FRows8

/-!
# Coefficient bounds for the residual interpolation polynomial
-/

@[expose] public section
namespace Erdos699.Seven
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 150000000

noncomputable def grid021F : List (List Nat) :=
  grid021FPart0 ++
  grid021FPart1 ++
  grid021FPart2 ++
  grid021FPart3 ++
  grid021FPart4 ++
  grid021FPart5 ++
  grid021FPart6 ++
  grid021FPart7 ++
  grid021FPart8

def fits021F (L : List (List Nat)) : Bool :=
  L.zipIdx.all fun row => decide (row.1.length + row.2 ≤ 247)

def total021F (L : List (List Nat)) : Nat := (L.map List.sum).sum

theorem size021F : fits021F grid021F = true := by decide +kernel

theorem sum021F : total021F grid021F ≤ 2^5471 := by decide +kernel

theorem const021F : 0 < ((grid021F.headD []).headD 0) := by decide +kernel

end Erdos699.Seven
