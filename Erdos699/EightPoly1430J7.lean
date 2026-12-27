module

public import Erdos699.EightPoly1430Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P1430Case142
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v70_136 : Nat :=
  sevenBlock! data 3018 3 7 0 136 7 0

private theorem q70_136 : Dense.pack (data.drop 136) 3018 3 7 0 0 = v70_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v70_128 : Nat :=
  sevenBlock! data 3018 3 7 0 128 8 v70_136

private theorem p70_128 :
    Dense.pack ((data.drop 128).take 8) 3018 3 7 0 v70_136 = v70_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_128 : Dense.pack (data.drop 128) 3018 3 7 0 0 = v70_128 :=
  Dense.suffix (start := 128) (count := 8) q70_136 p70_128

private noncomputable def v70_120 : Nat :=
  sevenBlock! data 3018 3 7 0 120 8 v70_128

private theorem p70_120 :
    Dense.pack ((data.drop 120).take 8) 3018 3 7 0 v70_128 = v70_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_120 : Dense.pack (data.drop 120) 3018 3 7 0 0 = v70_120 :=
  Dense.suffix (start := 120) (count := 8) q70_128 p70_120

private noncomputable def v70_112 : Nat :=
  sevenBlock! data 3018 3 7 0 112 8 v70_120

private theorem p70_112 :
    Dense.pack ((data.drop 112).take 8) 3018 3 7 0 v70_120 = v70_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_112 : Dense.pack (data.drop 112) 3018 3 7 0 0 = v70_112 :=
  Dense.suffix (start := 112) (count := 8) q70_120 p70_112

private noncomputable def v70_104 : Nat :=
  sevenBlock! data 3018 3 7 0 104 8 v70_112

private theorem p70_104 :
    Dense.pack ((data.drop 104).take 8) 3018 3 7 0 v70_112 = v70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_104 : Dense.pack (data.drop 104) 3018 3 7 0 0 = v70_104 :=
  Dense.suffix (start := 104) (count := 8) q70_112 p70_104

private noncomputable def v70_96 : Nat :=
  sevenBlock! data 3018 3 7 0 96 8 v70_104

private theorem p70_96 :
    Dense.pack ((data.drop 96).take 8) 3018 3 7 0 v70_104 = v70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_96 : Dense.pack (data.drop 96) 3018 3 7 0 0 = v70_96 :=
  Dense.suffix (start := 96) (count := 8) q70_104 p70_96

private noncomputable def v70_88 : Nat :=
  sevenBlock! data 3018 3 7 0 88 8 v70_96

private theorem p70_88 :
    Dense.pack ((data.drop 88).take 8) 3018 3 7 0 v70_96 = v70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_88 : Dense.pack (data.drop 88) 3018 3 7 0 0 = v70_88 :=
  Dense.suffix (start := 88) (count := 8) q70_96 p70_88

private noncomputable def v70_80 : Nat :=
  sevenBlock! data 3018 3 7 0 80 8 v70_88

private theorem p70_80 :
    Dense.pack ((data.drop 80).take 8) 3018 3 7 0 v70_88 = v70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_80 : Dense.pack (data.drop 80) 3018 3 7 0 0 = v70_80 :=
  Dense.suffix (start := 80) (count := 8) q70_88 p70_80

private noncomputable def v70_72 : Nat :=
  sevenBlock! data 3018 3 7 0 72 8 v70_80

private theorem p70_72 :
    Dense.pack ((data.drop 72).take 8) 3018 3 7 0 v70_80 = v70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_72 : Dense.pack (data.drop 72) 3018 3 7 0 0 = v70_72 :=
  Dense.suffix (start := 72) (count := 8) q70_80 p70_72

private noncomputable def v70_64 : Nat :=
  sevenBlock! data 3018 3 7 0 64 8 v70_72

private theorem p70_64 :
    Dense.pack ((data.drop 64).take 8) 3018 3 7 0 v70_72 = v70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_64 : Dense.pack (data.drop 64) 3018 3 7 0 0 = v70_64 :=
  Dense.suffix (start := 64) (count := 8) q70_72 p70_64

private noncomputable def v70_56 : Nat :=
  sevenBlock! data 3018 3 7 0 56 8 v70_64

private theorem p70_56 :
    Dense.pack ((data.drop 56).take 8) 3018 3 7 0 v70_64 = v70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_56 : Dense.pack (data.drop 56) 3018 3 7 0 0 = v70_56 :=
  Dense.suffix (start := 56) (count := 8) q70_64 p70_56

private noncomputable def v70_48 : Nat :=
  sevenBlock! data 3018 3 7 0 48 8 v70_56

private theorem p70_48 :
    Dense.pack ((data.drop 48).take 8) 3018 3 7 0 v70_56 = v70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_48 : Dense.pack (data.drop 48) 3018 3 7 0 0 = v70_48 :=
  Dense.suffix (start := 48) (count := 8) q70_56 p70_48

private noncomputable def v70_40 : Nat :=
  sevenBlock! data 3018 3 7 0 40 8 v70_48

private theorem p70_40 :
    Dense.pack ((data.drop 40).take 8) 3018 3 7 0 v70_48 = v70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_40 : Dense.pack (data.drop 40) 3018 3 7 0 0 = v70_40 :=
  Dense.suffix (start := 40) (count := 8) q70_48 p70_40

private noncomputable def v70_32 : Nat :=
  sevenBlock! data 3018 3 7 0 32 8 v70_40

private theorem p70_32 :
    Dense.pack ((data.drop 32).take 8) 3018 3 7 0 v70_40 = v70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_32 : Dense.pack (data.drop 32) 3018 3 7 0 0 = v70_32 :=
  Dense.suffix (start := 32) (count := 8) q70_40 p70_32

private noncomputable def v70_24 : Nat :=
  sevenBlock! data 3018 3 7 0 24 8 v70_32

private theorem p70_24 :
    Dense.pack ((data.drop 24).take 8) 3018 3 7 0 v70_32 = v70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_24 : Dense.pack (data.drop 24) 3018 3 7 0 0 = v70_24 :=
  Dense.suffix (start := 24) (count := 8) q70_32 p70_24

private noncomputable def v70_16 : Nat :=
  sevenBlock! data 3018 3 7 0 16 8 v70_24

private theorem p70_16 :
    Dense.pack ((data.drop 16).take 8) 3018 3 7 0 v70_24 = v70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_16 : Dense.pack (data.drop 16) 3018 3 7 0 0 = v70_16 :=
  Dense.suffix (start := 16) (count := 8) q70_24 p70_16

private noncomputable def v70_8 : Nat :=
  sevenBlock! data 3018 3 7 0 8 8 v70_16

private theorem p70_8 :
    Dense.pack ((data.drop 8).take 8) 3018 3 7 0 v70_16 = v70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_8 : Dense.pack (data.drop 8) 3018 3 7 0 0 = v70_8 :=
  Dense.suffix (start := 8) (count := 8) q70_16 p70_8

private theorem p70_0 : Dense.pack (data.take 8) 3018 3 7 0 v70_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed70 : Dense.widePack data 3018 3 7 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q70_8 p70_0

end Erdos699.Peaks.Eight.P1430Case142
