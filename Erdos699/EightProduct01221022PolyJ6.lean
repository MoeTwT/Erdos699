module

public import Erdos699.EightProduct01221022PolyData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 6
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product01221022.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v60_56 : Nat :=
  sevenBlock! data 642 3 6 0 56 6 0

private theorem q60_56 : Dense.pack (data.drop 56) 642 3 6 0 0 = v60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v60_48 : Nat :=
  sevenBlock! data 642 3 6 0 48 8 v60_56

private theorem p60_48 :
    Dense.pack ((data.drop 48).take 8) 642 3 6 0 v60_56 = v60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_48 : Dense.pack (data.drop 48) 642 3 6 0 0 = v60_48 :=
  Dense.suffix (start := 48) (count := 8) q60_56 p60_48

private noncomputable def v60_40 : Nat :=
  sevenBlock! data 642 3 6 0 40 8 v60_48

private theorem p60_40 :
    Dense.pack ((data.drop 40).take 8) 642 3 6 0 v60_48 = v60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_40 : Dense.pack (data.drop 40) 642 3 6 0 0 = v60_40 :=
  Dense.suffix (start := 40) (count := 8) q60_48 p60_40

private noncomputable def v60_32 : Nat :=
  sevenBlock! data 642 3 6 0 32 8 v60_40

private theorem p60_32 :
    Dense.pack ((data.drop 32).take 8) 642 3 6 0 v60_40 = v60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_32 : Dense.pack (data.drop 32) 642 3 6 0 0 = v60_32 :=
  Dense.suffix (start := 32) (count := 8) q60_40 p60_32

private noncomputable def v60_24 : Nat :=
  sevenBlock! data 642 3 6 0 24 8 v60_32

private theorem p60_24 :
    Dense.pack ((data.drop 24).take 8) 642 3 6 0 v60_32 = v60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_24 : Dense.pack (data.drop 24) 642 3 6 0 0 = v60_24 :=
  Dense.suffix (start := 24) (count := 8) q60_32 p60_24

private noncomputable def v60_16 : Nat :=
  sevenBlock! data 642 3 6 0 16 8 v60_24

private theorem p60_16 :
    Dense.pack ((data.drop 16).take 8) 642 3 6 0 v60_24 = v60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_16 : Dense.pack (data.drop 16) 642 3 6 0 0 = v60_16 :=
  Dense.suffix (start := 16) (count := 8) q60_24 p60_16

private noncomputable def v60_8 : Nat :=
  sevenBlock! data 642 3 6 0 8 8 v60_16

private theorem p60_8 :
    Dense.pack ((data.drop 8).take 8) 642 3 6 0 v60_16 = v60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_8 : Dense.pack (data.drop 8) 642 3 6 0 0 = v60_8 :=
  Dense.suffix (start := 8) (count := 8) q60_16 p60_8

private theorem p60_0 : Dense.pack (data.take 8) 642 3 6 0 v60_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed60 : Dense.widePack data 642 3 6 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q60_8 p60_0

private noncomputable def v61_56 : Nat :=
  sevenBlock! data 642 5 6 1 56 6 0

private theorem q61_56 : Dense.pack (data.drop 56) 642 5 6 1 0 = v61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v61_48 : Nat :=
  sevenBlock! data 642 5 6 1 48 8 v61_56

private theorem p61_48 :
    Dense.pack ((data.drop 48).take 8) 642 5 6 1 v61_56 = v61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_48 : Dense.pack (data.drop 48) 642 5 6 1 0 = v61_48 :=
  Dense.suffix (start := 48) (count := 8) q61_56 p61_48

private noncomputable def v61_40 : Nat :=
  sevenBlock! data 642 5 6 1 40 8 v61_48

private theorem p61_40 :
    Dense.pack ((data.drop 40).take 8) 642 5 6 1 v61_48 = v61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_40 : Dense.pack (data.drop 40) 642 5 6 1 0 = v61_40 :=
  Dense.suffix (start := 40) (count := 8) q61_48 p61_40

private noncomputable def v61_32 : Nat :=
  sevenBlock! data 642 5 6 1 32 8 v61_40

private theorem p61_32 :
    Dense.pack ((data.drop 32).take 8) 642 5 6 1 v61_40 = v61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_32 : Dense.pack (data.drop 32) 642 5 6 1 0 = v61_32 :=
  Dense.suffix (start := 32) (count := 8) q61_40 p61_32

private noncomputable def v61_24 : Nat :=
  sevenBlock! data 642 5 6 1 24 8 v61_32

private theorem p61_24 :
    Dense.pack ((data.drop 24).take 8) 642 5 6 1 v61_32 = v61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_24 : Dense.pack (data.drop 24) 642 5 6 1 0 = v61_24 :=
  Dense.suffix (start := 24) (count := 8) q61_32 p61_24

private noncomputable def v61_16 : Nat :=
  sevenBlock! data 642 5 6 1 16 8 v61_24

private theorem p61_16 :
    Dense.pack ((data.drop 16).take 8) 642 5 6 1 v61_24 = v61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_16 : Dense.pack (data.drop 16) 642 5 6 1 0 = v61_16 :=
  Dense.suffix (start := 16) (count := 8) q61_24 p61_16

private noncomputable def v61_8 : Nat :=
  sevenBlock! data 642 5 6 1 8 8 v61_16

private theorem p61_8 :
    Dense.pack ((data.drop 8).take 8) 642 5 6 1 v61_16 = v61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_8 : Dense.pack (data.drop 8) 642 5 6 1 0 = v61_8 :=
  Dense.suffix (start := 8) (count := 8) q61_16 p61_8

private theorem p61_0 : Dense.pack (data.take 8) 642 5 6 1 v61_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed61 : Dense.widePack data 642 5 6 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q61_8 p61_0

end Erdos699.Peaks.Eight.Product01221022.Poly
