module

public import Erdos699.EightProduct01221022PolyData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product01221022.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v70_56 : Nat :=
  sevenBlock! data 642 1 7 0 56 6 0

private theorem q70_56 : Dense.pack (data.drop 56) 642 1 7 0 0 = v70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v70_48 : Nat :=
  sevenBlock! data 642 1 7 0 48 8 v70_56

private theorem p70_48 :
    Dense.pack ((data.drop 48).take 8) 642 1 7 0 v70_56 = v70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_48 : Dense.pack (data.drop 48) 642 1 7 0 0 = v70_48 :=
  Dense.suffix (start := 48) (count := 8) q70_56 p70_48

private noncomputable def v70_40 : Nat :=
  sevenBlock! data 642 1 7 0 40 8 v70_48

private theorem p70_40 :
    Dense.pack ((data.drop 40).take 8) 642 1 7 0 v70_48 = v70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_40 : Dense.pack (data.drop 40) 642 1 7 0 0 = v70_40 :=
  Dense.suffix (start := 40) (count := 8) q70_48 p70_40

private noncomputable def v70_32 : Nat :=
  sevenBlock! data 642 1 7 0 32 8 v70_40

private theorem p70_32 :
    Dense.pack ((data.drop 32).take 8) 642 1 7 0 v70_40 = v70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_32 : Dense.pack (data.drop 32) 642 1 7 0 0 = v70_32 :=
  Dense.suffix (start := 32) (count := 8) q70_40 p70_32

private noncomputable def v70_24 : Nat :=
  sevenBlock! data 642 1 7 0 24 8 v70_32

private theorem p70_24 :
    Dense.pack ((data.drop 24).take 8) 642 1 7 0 v70_32 = v70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_24 : Dense.pack (data.drop 24) 642 1 7 0 0 = v70_24 :=
  Dense.suffix (start := 24) (count := 8) q70_32 p70_24

private noncomputable def v70_16 : Nat :=
  sevenBlock! data 642 1 7 0 16 8 v70_24

private theorem p70_16 :
    Dense.pack ((data.drop 16).take 8) 642 1 7 0 v70_24 = v70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_16 : Dense.pack (data.drop 16) 642 1 7 0 0 = v70_16 :=
  Dense.suffix (start := 16) (count := 8) q70_24 p70_16

private noncomputable def v70_8 : Nat :=
  sevenBlock! data 642 1 7 0 8 8 v70_16

private theorem p70_8 :
    Dense.pack ((data.drop 8).take 8) 642 1 7 0 v70_16 = v70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_8 : Dense.pack (data.drop 8) 642 1 7 0 0 = v70_8 :=
  Dense.suffix (start := 8) (count := 8) q70_16 p70_8

private theorem p70_0 : Dense.pack (data.take 8) 642 1 7 0 v70_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed70 : Dense.widePack data 642 1 7 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q70_8 p70_0

end Erdos699.Peaks.Eight.Product01221022.Poly
