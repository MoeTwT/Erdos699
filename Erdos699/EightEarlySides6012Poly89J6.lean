module

public import Erdos699.EightEarlySides6012Poly89Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 6
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides6012.P89
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v61_88 : Nat :=
  sevenBlock! data 1399 4 6 1 88 2 0

private theorem q61_88 : Dense.pack (data.drop 88) 1399 4 6 1 0 = v61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v61_80 : Nat :=
  sevenBlock! data 1399 4 6 1 80 8 v61_88

private theorem p61_80 :
    Dense.pack ((data.drop 80).take 8) 1399 4 6 1 v61_88 = v61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_80 : Dense.pack (data.drop 80) 1399 4 6 1 0 = v61_80 :=
  Dense.suffix (start := 80) (count := 8) q61_88 p61_80

private noncomputable def v61_72 : Nat :=
  sevenBlock! data 1399 4 6 1 72 8 v61_80

private theorem p61_72 :
    Dense.pack ((data.drop 72).take 8) 1399 4 6 1 v61_80 = v61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_72 : Dense.pack (data.drop 72) 1399 4 6 1 0 = v61_72 :=
  Dense.suffix (start := 72) (count := 8) q61_80 p61_72

private noncomputable def v61_64 : Nat :=
  sevenBlock! data 1399 4 6 1 64 8 v61_72

private theorem p61_64 :
    Dense.pack ((data.drop 64).take 8) 1399 4 6 1 v61_72 = v61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_64 : Dense.pack (data.drop 64) 1399 4 6 1 0 = v61_64 :=
  Dense.suffix (start := 64) (count := 8) q61_72 p61_64

private noncomputable def v61_56 : Nat :=
  sevenBlock! data 1399 4 6 1 56 8 v61_64

private theorem p61_56 :
    Dense.pack ((data.drop 56).take 8) 1399 4 6 1 v61_64 = v61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_56 : Dense.pack (data.drop 56) 1399 4 6 1 0 = v61_56 :=
  Dense.suffix (start := 56) (count := 8) q61_64 p61_56

private noncomputable def v61_48 : Nat :=
  sevenBlock! data 1399 4 6 1 48 8 v61_56

private theorem p61_48 :
    Dense.pack ((data.drop 48).take 8) 1399 4 6 1 v61_56 = v61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_48 : Dense.pack (data.drop 48) 1399 4 6 1 0 = v61_48 :=
  Dense.suffix (start := 48) (count := 8) q61_56 p61_48

private noncomputable def v61_40 : Nat :=
  sevenBlock! data 1399 4 6 1 40 8 v61_48

private theorem p61_40 :
    Dense.pack ((data.drop 40).take 8) 1399 4 6 1 v61_48 = v61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_40 : Dense.pack (data.drop 40) 1399 4 6 1 0 = v61_40 :=
  Dense.suffix (start := 40) (count := 8) q61_48 p61_40

private noncomputable def v61_32 : Nat :=
  sevenBlock! data 1399 4 6 1 32 8 v61_40

private theorem p61_32 :
    Dense.pack ((data.drop 32).take 8) 1399 4 6 1 v61_40 = v61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_32 : Dense.pack (data.drop 32) 1399 4 6 1 0 = v61_32 :=
  Dense.suffix (start := 32) (count := 8) q61_40 p61_32

private noncomputable def v61_24 : Nat :=
  sevenBlock! data 1399 4 6 1 24 8 v61_32

private theorem p61_24 :
    Dense.pack ((data.drop 24).take 8) 1399 4 6 1 v61_32 = v61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_24 : Dense.pack (data.drop 24) 1399 4 6 1 0 = v61_24 :=
  Dense.suffix (start := 24) (count := 8) q61_32 p61_24

private noncomputable def v61_16 : Nat :=
  sevenBlock! data 1399 4 6 1 16 8 v61_24

private theorem p61_16 :
    Dense.pack ((data.drop 16).take 8) 1399 4 6 1 v61_24 = v61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_16 : Dense.pack (data.drop 16) 1399 4 6 1 0 = v61_16 :=
  Dense.suffix (start := 16) (count := 8) q61_24 p61_16

private noncomputable def v61_8 : Nat :=
  sevenBlock! data 1399 4 6 1 8 8 v61_16

private theorem p61_8 :
    Dense.pack ((data.drop 8).take 8) 1399 4 6 1 v61_16 = v61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_8 : Dense.pack (data.drop 8) 1399 4 6 1 0 = v61_8 :=
  Dense.suffix (start := 8) (count := 8) q61_16 p61_8

private theorem p61_0 : Dense.pack (data.take 8) 1399 4 6 1 v61_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed61 : Dense.widePack data 1399 4 6 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q61_8 p61_0

end Erdos699.Peaks.Eight.Sides6012.P89
