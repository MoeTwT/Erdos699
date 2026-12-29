module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 19 through 20 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair18 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨1,1,2,2,0,0,0,0⟩

private theorem row18_0 : band 6 pair18 0 52 = true := by decide +kernel
private theorem row18_52 : band 6 pair18 52 52 = true := by decide +kernel
private theorem row18_104 : band 6 pair18 104 52 = true := by decide +kernel
private theorem row18_156 : suffix 6 pair18 156 = true := by decide +kernel

private theorem row18 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨1,1,2,2,0,0,0,0⟩ = true :=
  checked_row (stitch row18_0 (stitch row18_52 (stitch row18_104 (row18_156))))

private def pair19 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,2,2,2,0,0,0,0⟩

private theorem row19_0 : band 6 pair19 0 52 = true := by decide +kernel
private theorem row19_52 : band 6 pair19 52 52 = true := by decide +kernel
private theorem row19_104 : band 6 pair19 104 52 = true := by decide +kernel
private theorem row19_156 : suffix 6 pair19 156 = true := by decide +kernel

private theorem row19 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,2,2,2,0,0,0,0⟩ = true :=
  checked_row (stitch row19_0 (stitch row19_52 (stitch row19_104 (row19_156))))

theorem batch6_09 :
    [⟨1,1,2,2,0,0,0,0⟩, ⟨0,2,2,2,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row18, row19, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
