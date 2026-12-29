module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 25 through 26 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair24 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨2,1,0,3,0,0,0,0⟩

private theorem row24_0 : band 6 pair24 0 52 = true := by decide +kernel
private theorem row24_52 : band 6 pair24 52 52 = true := by decide +kernel
private theorem row24_104 : band 6 pair24 104 52 = true := by decide +kernel
private theorem row24_156 : suffix 6 pair24 156 = true := by decide +kernel

private theorem row24 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨2,1,0,3,0,0,0,0⟩ = true :=
  checked_row (stitch row24_0 (stitch row24_52 (stitch row24_104 (row24_156))))

private def pair25 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,2,0,3,0,0,0,0⟩

private theorem row25_0 : band 6 pair25 0 52 = true := by decide +kernel
private theorem row25_52 : band 6 pair25 52 52 = true := by decide +kernel
private theorem row25_104 : band 6 pair25 104 52 = true := by decide +kernel
private theorem row25_156 : suffix 6 pair25 156 = true := by decide +kernel

private theorem row25 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,2,0,3,0,0,0,0⟩ = true :=
  checked_row (stitch row25_0 (stitch row25_52 (stitch row25_104 (row25_156))))

theorem batch6_12 :
    [⟨2,1,0,3,0,0,0,0⟩, ⟨1,2,0,3,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row24, row25, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
