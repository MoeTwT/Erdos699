module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 37 through 38 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair36 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,0,1,4,0,0,0,0⟩

private theorem row36_0 : band 6 pair36 0 52 = true := by decide +kernel
private theorem row36_52 : band 6 pair36 52 52 = true := by decide +kernel
private theorem row36_104 : band 6 pair36 104 52 = true := by decide +kernel
private theorem row36_156 : suffix 6 pair36 156 = true := by decide +kernel

private theorem row36 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,0,1,4,0,0,0,0⟩ = true :=
  checked_row (stitch row36_0 (stitch row36_52 (stitch row36_104 (row36_156))))

private def pair37 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,1,4,0,0,0,0⟩

private theorem row37_0 : band 6 pair37 0 52 = true := by decide +kernel
private theorem row37_52 : band 6 pair37 52 52 = true := by decide +kernel
private theorem row37_104 : band 6 pair37 104 52 = true := by decide +kernel
private theorem row37_156 : suffix 6 pair37 156 = true := by decide +kernel

private theorem row37 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,1,4,0,0,0,0⟩ = true :=
  checked_row (stitch row37_0 (stitch row37_52 (stitch row37_104 (row37_156))))

theorem batch6_18 :
    [⟨1,0,1,4,0,0,0,0⟩, ⟨0,1,1,4,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row36, row37, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
