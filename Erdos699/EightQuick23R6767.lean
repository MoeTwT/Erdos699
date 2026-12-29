module

public import Erdos699.EightQuick23R6767P0
public import Erdos699.EightQuick23R6767P1
public import Erdos699.EightQuick23R6767P2
public import Erdos699.EightQuick23R6767P3
public import Erdos699.EightQuick23R6767P4
public import Erdos699.EightQuick23R6767P5
public import Erdos699.EightQuick23R6767P6
public import Erdos699.EightQuick23R6767P7
public import Erdos699.EightQuick23R6767P8
public import Erdos699.EightQuick23R6767P9
public import Erdos699.EightQuick23R6767P10
public import Erdos699.EightQuick23R6767P11
public import Erdos699.EightQuick23R6767P12
public import Erdos699.EightQuick23R6767P13
public import Erdos699.EightQuick23R6767P14
public import Erdos699.EightQuick23R6767P15
public import Erdos699.EightQuick23R6767P16
public import Erdos699.EightQuick23R6767P17
public import Erdos699.EightQuick23R6767P18
public import Erdos699.EightQuick23R6767P19
public import Erdos699.EightQuick23R6767P20
public import Erdos699.EightQuick23R6767P21
public import Erdos699.EightQuick23R6767P22
public import Erdos699.EightQuick23R6767P23
public import Erdos699.EightQuick23R6767P24
public import Erdos699.EightQuick23R6767P25
public import Erdos699.EightQuick23R6767P26
public import Erdos699.EightQuick23R6767P27
public import Erdos699.EightQuick23R6767P28
public import Erdos699.EightQuick23R6767P29
public import Erdos699.EightQuick23R6767P30
public import Erdos699.EightQuick23R6767P31
public import Erdos699.EightQuick23R6767P32
public import Erdos699.EightQuick23R6767P33
public import Erdos699.EightGenusVariableLoss

/-! # Degree 23 and row orders (6, 7, 6, 7) -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
open Cut.Sphere CrossLines Full18
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 56000000

private def masks6767 : List (Loss × Loss) := [
    (⟨0,0,0,0⟩,⟨0,0,0,0⟩),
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

theorem complete6767 {μ : GridPt → ℕ} {u v : Loss}
    (ho : u.code ≤ v.code) (hc : Conditions 36 μ ⟨23,6,7,6,7⟩ u v)
    (hv : Full18.Possible 23 μ) (hr' : ResidualCheck.Necessary 23 μ) : False := by
  have hb := hc.cap
  have hm : (u,v) ∈ VariableLoss.pairs ⟨23,6,7,6,7⟩ := by
    rw [VariableLoss.pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨VariableLoss.mem_losses (by omega),VariableLoss.mem_losses (by omega)⟩,
      decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [show VariableLoss.pairs ⟨23,6,7,6,7⟩ = masks6767 by decide +kernel] at hm
  suffices he : ∀ x ∈ masks6767, Conditions 36 μ ⟨23,6,7,6,7⟩ x.1 x.2 → False from he _ hm hc
  intro x hx
  simp only [masks6767,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun h => blocked6767_00000000 h
  · exact fun h => blocked6767_00000001 h
  · exact fun h => blocked6767_00000002 h
  · exact fun h => blocked6767_00000003 h
  · exact fun h => blocked6767_00000004 h
  · exact fun h => blocked6767_00000005 h
  · exact fun h => blocked6767_00000006 h
  · exact fun h => blocked6767_00000010 h
  · exact fun h => blocked6767_00000011 h
  · exact fun h => blocked6767_00000012 h
  · exact fun h => blocked6767_00000013 h
  · exact fun h => blocked6767_00000014 h
  · exact fun h => blocked6767_00000020 h
  · exact fun h => blocked6767_00000021 h
  · exact fun h => blocked6767_00000022 h
  · exact fun h => blocked6767_00000030 h
  · exact fun h => blocked6767_00000100 h
  · exact fun h => blocked6767_00000101 h
  · exact fun h => blocked6767_00000102 h
  · exact fun h => blocked6767_00000103 h
  · exact fun h => blocked6767_00000110 h
  · exact fun h => blocked6767_00000111 h
  · exact fun h => blocked6767_00000200 h
  · exact fun h => blocked6767_00001000 h
  · exact fun h => blocked6767_00001001 h
  · exact fun h => blocked6767_00001002 h
  · exact fun h => blocked6767_00001010 h
  · exact fun h => blocked6767_00010001 h
  · exact fun h => closed6767_00010002 h hv hr'
  · exact fun h => closed6767_00010003 h hv hr'
  · exact fun h => blocked6767_00010004 h
  · exact fun h => blocked6767_00010005 h
  · exact fun h => blocked6767_00010010 h
  · exact fun h => closed6767_00010011 h hv hr'
  · exact fun h => closed6767_00010012 h hv hr'
  · exact fun h => closed6767_00010013 h hv hr'
  · exact fun h => blocked6767_00010020 h
  · exact fun h => closed6767_00010021 h hv hr'
  · exact fun h => blocked6767_00010100 h
  · exact fun h => closed6767_00010101 h hv hr'
  · exact fun h => closed6767_00010102 h hv hr'
  · exact fun h => closed6767_00010110 h hv hr'
  · exact fun h => blocked6767_00011000 h
  · exact fun h => closed6767_00011001 h hv hr'
  · exact fun h => blocked6767_00020002 h
  · exact fun h => blocked6767_00020003 h
  · exact fun h => blocked6767_00020004 h
  · exact fun h => blocked6767_00020010 h
  · exact fun h => closed6767_00020011 h hv hr'
  · exact fun h => closed6767_00020012 h hv hr'
  · exact fun h => blocked6767_00020020 h
  · exact fun h => blocked6767_00020100 h
  · exact fun h => closed6767_00020101 h hv hr'
  · exact fun h => blocked6767_00021000 h
  · exact fun h => blocked6767_00030003 h
  · exact fun h => blocked6767_00030010 h
  · exact fun h => closed6767_00030011 h hv hr'
  · exact fun h => blocked6767_00030100 h
  · exact fun h => blocked6767_00040010 h
  · exact fun h => blocked6767_00100010 h
  · exact fun h => closed6767_00100011 h hv hr'
  · exact fun h => blocked6767_00100012 h
  · exact fun h => blocked6767_00100020 h
  · exact fun h => blocked6767_00100100 h
  · exact fun h => closed6767_00100101 h hv hr'
  · exact fun h => blocked6767_00101000 h
  · exact fun h => closed6767_00110011 h hv hr'
  · exact fun h => closed6767_00110100 h hv hr'
  · exact fun h => blocked6767_01000100 h

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full23
