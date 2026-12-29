module

public import Erdos699.EightGeoSignedWide21R6756P0
public import Erdos699.EightGeoSignedWide21R6756P1
public import Erdos699.EightGeoSignedWide21R6756P2
public import Erdos699.EightGeoSignedWide21R6756P3
public import Erdos699.EightGeoSignedWide21R6756P4
public import Erdos699.EightGeoSignedWide21R6756P5
public import Erdos699.EightGeoSignedWide21R6756P6
public import Erdos699.EightGeoSignedWide21R6756P7
public import Erdos699.EightGeoSignedWide21R6756P8
public import Erdos699.EightGeoSignedWide21R6756P9
public import Erdos699.EightGeoSignedWide21R6756P10
public import Erdos699.EightGeoSignedWide21R6756P11
public import Erdos699.EightGeoSignedWide21R6756P12
public import Erdos699.EightGeoSignedWide21R6756P13
public import Erdos699.EightGeoSignedWide21R6756P14
public import Erdos699.EightGeoSigned21Orbit00010002
public import Erdos699.EightGeoSigned21Orbit00010003
public import Erdos699.EightGeoSigned21Orbit00010011
public import Erdos699.EightGeoSigned21Orbit00010012
public import Erdos699.EightGeoSigned21Orbit00010101
public import Erdos699.EightGeoSigned21Orbit00020011
public import Erdos699.EightGeoSigned21Orbit00020100
public import Erdos699.EightGeoSigned21Orbit00020101
public import Erdos699.EightGeoSigned21Orbit00030010
public import Erdos699.EightGeoSigned21Orbit00030011
public import Erdos699.EightGeoSigned21Orbit00100011
public import Erdos699.EightGeoSigned21Last
public import Erdos699.EightGeoSigned21Orbit00110100

/-! # Complete axis deficits for the degree 21 profile (6,7,5,6) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full21
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 40000

private def masks6756 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,5⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,6⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,4⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,3,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,1,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,2,0,0⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨1,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,5⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,3⟩),
   (⟨0,0,0,1⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,2,1⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,1,1,0⟩),
   (⟨0,0,0,1⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,1⟩,⟨1,0,0,1⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,2⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,2⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,2⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,2⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,3⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,3⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,3⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,3⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,4⟩,⟨0,0,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,2⟩),
   (⟨0,0,1,0⟩,⟨0,0,2,0⟩),
   (⟨0,0,1,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,1,0⟩,⟨0,1,0,1⟩),
   (⟨0,0,1,0⟩,⟨1,0,0,0⟩),
   (⟨0,0,1,1⟩,⟨0,0,1,1⟩),
   (⟨0,0,1,1⟩,⟨0,1,0,0⟩),
   (⟨0,1,0,0⟩,⟨0,1,0,0⟩)]

theorem complete6756 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨21,6,7,5,6⟩ u v)
    (hv : Full18.Possible 21 μ) : False := by
  have hb := hc.cap
  have hp : (⟨21,6,7,5,6⟩ : CutGrid.Pattern).w ≤ 56 := by decide
  have hm : (u,v) ∈ pairs ⟨21,6,7,5,6⟩ := by
    rw [pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨mem_losses (by omega),mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show pairs ⟨21,6,7,5,6⟩ = masks6756 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks6756, Conditions 36 μ ⟨21,6,7,5,6⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks6756,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun h => blocked6756_00000000 h
  · exact fun h => blocked6756_00000001 h
  · exact fun h => blocked6756_00000002 h
  · exact fun h => blocked6756_00000003 h
  · exact fun h => blocked6756_00000004 h
  · exact fun h => blocked6756_00000005 h
  · exact fun h => blocked6756_00000006 h
  · exact fun h => blocked6756_00000010 h
  · exact fun h => blocked6756_00000011 h
  · exact fun h => blocked6756_00000012 h
  · exact fun h => blocked6756_00000013 h
  · exact fun h => blocked6756_00000014 h
  · exact fun h => blocked6756_00000020 h
  · exact fun h => blocked6756_00000021 h
  · exact fun h => blocked6756_00000022 h
  · exact fun h => blocked6756_00000030 h
  · exact fun h => blocked6756_00000100 h
  · exact fun h => blocked6756_00000101 h
  · exact fun h => blocked6756_00000102 h
  · exact fun h => blocked6756_00000103 h
  · exact fun h => blocked6756_00000110 h
  · exact fun h => blocked6756_00000111 h
  · exact fun h => blocked6756_00000200 h
  · exact fun h => blocked6756_00001000 h
  · exact fun h => blocked6756_00001001 h
  · exact fun h => blocked6756_00001002 h
  · exact fun h => blocked6756_00001010 h
  · exact fun h => blocked6756_00010001 h
  · exact fun h => closed6756_00010002 h hv
  · exact fun h => closed6756_00010003 h hv
  · exact fun h => blocked6756_00010004 h
  · exact fun h => blocked6756_00010005 h
  · exact fun h => blocked6756_00010010 h
  · exact fun h => closed6756_00010011 h hv
  · exact fun h => closed6756_00010012 h hv
  · exact fun h => blocked6756_00010013 h
  · exact fun h => blocked6756_00010020 h
  · exact fun h => blocked6756_00010021 h
  · exact fun h => blocked6756_00010100 h
  · exact fun h => closed6756_00010101 h hv
  · exact fun h => blocked6756_00010102 h
  · exact fun h => blocked6756_00010110 h
  · exact fun h => blocked6756_00011000 h
  · exact fun h => blocked6756_00011001 h
  · exact fun h => blocked6756_00020002 h
  · exact fun h => blocked6756_00020003 h
  · exact fun h => blocked6756_00020004 h
  · exact fun h => blocked6756_00020010 h
  · exact fun h => closed6756_00020011 h hv
  · exact fun h => blocked6756_00020012 h
  · exact fun h => blocked6756_00020020 h
  · exact fun h => closed6756_00020100 h hv
  · exact fun h => closed6756_00020101 h hv
  · exact fun h => blocked6756_00021000 h
  · exact fun h => blocked6756_00030003 h
  · exact fun h => closed6756_00030010 h hv
  · exact fun h => closed6756_00030011 h hv
  · exact fun h => blocked6756_00030100 h
  · exact fun h => blocked6756_00040010 h
  · exact fun h => blocked6756_00100010 h
  · exact fun h => closed6756_00100011 h hv
  · exact fun h => blocked6756_00100012 h
  · exact fun h => blocked6756_00100020 h
  · exact fun h => blocked6756_00100100 h
  · exact fun h => blocked6756_00100101 h
  · exact fun h => blocked6756_00101000 h
  · exact fun h => closed6756_00110011 h hv
  · exact fun h => closed6756_00110100 h hv
  · exact fun h => blocked6756_01000100 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full21
