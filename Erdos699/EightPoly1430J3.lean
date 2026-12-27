module

public import Erdos699.EightPoly1430Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 3
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P1430Case142
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v30_136 : Nat :=
  sevenBlock! data 3018 19 3 0 136 7 0

private theorem q30_136 : Dense.pack (data.drop 136) 3018 19 3 0 0 = v30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v30_128 : Nat :=
  sevenBlock! data 3018 19 3 0 128 8 v30_136

private theorem p30_128 :
    Dense.pack ((data.drop 128).take 8) 3018 19 3 0 v30_136 = v30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_128 : Dense.pack (data.drop 128) 3018 19 3 0 0 = v30_128 :=
  Dense.suffix (start := 128) (count := 8) q30_136 p30_128

private noncomputable def v30_120 : Nat :=
  sevenBlock! data 3018 19 3 0 120 8 v30_128

private theorem p30_120 :
    Dense.pack ((data.drop 120).take 8) 3018 19 3 0 v30_128 = v30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_120 : Dense.pack (data.drop 120) 3018 19 3 0 0 = v30_120 :=
  Dense.suffix (start := 120) (count := 8) q30_128 p30_120

private noncomputable def v30_112 : Nat :=
  sevenBlock! data 3018 19 3 0 112 8 v30_120

private theorem p30_112 :
    Dense.pack ((data.drop 112).take 8) 3018 19 3 0 v30_120 = v30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_112 : Dense.pack (data.drop 112) 3018 19 3 0 0 = v30_112 :=
  Dense.suffix (start := 112) (count := 8) q30_120 p30_112

private noncomputable def v30_104 : Nat :=
  sevenBlock! data 3018 19 3 0 104 8 v30_112

private theorem p30_104 :
    Dense.pack ((data.drop 104).take 8) 3018 19 3 0 v30_112 = v30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_104 : Dense.pack (data.drop 104) 3018 19 3 0 0 = v30_104 :=
  Dense.suffix (start := 104) (count := 8) q30_112 p30_104

private noncomputable def v30_96 : Nat :=
  sevenBlock! data 3018 19 3 0 96 8 v30_104

private theorem p30_96 :
    Dense.pack ((data.drop 96).take 8) 3018 19 3 0 v30_104 = v30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_96 : Dense.pack (data.drop 96) 3018 19 3 0 0 = v30_96 :=
  Dense.suffix (start := 96) (count := 8) q30_104 p30_96

private noncomputable def v30_88 : Nat :=
  sevenBlock! data 3018 19 3 0 88 8 v30_96

private theorem p30_88 :
    Dense.pack ((data.drop 88).take 8) 3018 19 3 0 v30_96 = v30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_88 : Dense.pack (data.drop 88) 3018 19 3 0 0 = v30_88 :=
  Dense.suffix (start := 88) (count := 8) q30_96 p30_88

private noncomputable def v30_80 : Nat :=
  sevenBlock! data 3018 19 3 0 80 8 v30_88

private theorem p30_80 :
    Dense.pack ((data.drop 80).take 8) 3018 19 3 0 v30_88 = v30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_80 : Dense.pack (data.drop 80) 3018 19 3 0 0 = v30_80 :=
  Dense.suffix (start := 80) (count := 8) q30_88 p30_80

private noncomputable def v30_72 : Nat :=
  sevenBlock! data 3018 19 3 0 72 8 v30_80

private theorem p30_72 :
    Dense.pack ((data.drop 72).take 8) 3018 19 3 0 v30_80 = v30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_72 : Dense.pack (data.drop 72) 3018 19 3 0 0 = v30_72 :=
  Dense.suffix (start := 72) (count := 8) q30_80 p30_72

private noncomputable def v30_64 : Nat :=
  sevenBlock! data 3018 19 3 0 64 8 v30_72

private theorem p30_64 :
    Dense.pack ((data.drop 64).take 8) 3018 19 3 0 v30_72 = v30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_64 : Dense.pack (data.drop 64) 3018 19 3 0 0 = v30_64 :=
  Dense.suffix (start := 64) (count := 8) q30_72 p30_64

private noncomputable def v30_56 : Nat :=
  sevenBlock! data 3018 19 3 0 56 8 v30_64

private theorem p30_56 :
    Dense.pack ((data.drop 56).take 8) 3018 19 3 0 v30_64 = v30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_56 : Dense.pack (data.drop 56) 3018 19 3 0 0 = v30_56 :=
  Dense.suffix (start := 56) (count := 8) q30_64 p30_56

private noncomputable def v30_48 : Nat :=
  sevenBlock! data 3018 19 3 0 48 8 v30_56

private theorem p30_48 :
    Dense.pack ((data.drop 48).take 8) 3018 19 3 0 v30_56 = v30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_48 : Dense.pack (data.drop 48) 3018 19 3 0 0 = v30_48 :=
  Dense.suffix (start := 48) (count := 8) q30_56 p30_48

private noncomputable def v30_40 : Nat :=
  sevenBlock! data 3018 19 3 0 40 8 v30_48

private theorem p30_40 :
    Dense.pack ((data.drop 40).take 8) 3018 19 3 0 v30_48 = v30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_40 : Dense.pack (data.drop 40) 3018 19 3 0 0 = v30_40 :=
  Dense.suffix (start := 40) (count := 8) q30_48 p30_40

private noncomputable def v30_32 : Nat :=
  sevenBlock! data 3018 19 3 0 32 8 v30_40

private theorem p30_32 :
    Dense.pack ((data.drop 32).take 8) 3018 19 3 0 v30_40 = v30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_32 : Dense.pack (data.drop 32) 3018 19 3 0 0 = v30_32 :=
  Dense.suffix (start := 32) (count := 8) q30_40 p30_32

private noncomputable def v30_24 : Nat :=
  sevenBlock! data 3018 19 3 0 24 8 v30_32

private theorem p30_24 :
    Dense.pack ((data.drop 24).take 8) 3018 19 3 0 v30_32 = v30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_24 : Dense.pack (data.drop 24) 3018 19 3 0 0 = v30_24 :=
  Dense.suffix (start := 24) (count := 8) q30_32 p30_24

private noncomputable def v30_16 : Nat :=
  sevenBlock! data 3018 19 3 0 16 8 v30_24

private theorem p30_16 :
    Dense.pack ((data.drop 16).take 8) 3018 19 3 0 v30_24 = v30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_16 : Dense.pack (data.drop 16) 3018 19 3 0 0 = v30_16 :=
  Dense.suffix (start := 16) (count := 8) q30_24 p30_16

private noncomputable def v30_8 : Nat :=
  sevenBlock! data 3018 19 3 0 8 8 v30_16

private theorem p30_8 :
    Dense.pack ((data.drop 8).take 8) 3018 19 3 0 v30_16 = v30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_8 : Dense.pack (data.drop 8) 3018 19 3 0 0 = v30_8 :=
  Dense.suffix (start := 8) (count := 8) q30_16 p30_8

private theorem p30_0 : Dense.pack (data.take 8) 3018 19 3 0 v30_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed30 : Dense.widePack data 3018 19 3 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q30_8 p30_0

private noncomputable def v31_136 : Nat :=
  sevenBlock! data 3018 13 3 1 136 7 0

private theorem q31_136 : Dense.pack (data.drop 136) 3018 13 3 1 0 = v31_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v31_128 : Nat :=
  sevenBlock! data 3018 13 3 1 128 8 v31_136

private theorem p31_128 :
    Dense.pack ((data.drop 128).take 8) 3018 13 3 1 v31_136 = v31_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_128 : Dense.pack (data.drop 128) 3018 13 3 1 0 = v31_128 :=
  Dense.suffix (start := 128) (count := 8) q31_136 p31_128

private noncomputable def v31_120 : Nat :=
  sevenBlock! data 3018 13 3 1 120 8 v31_128

private theorem p31_120 :
    Dense.pack ((data.drop 120).take 8) 3018 13 3 1 v31_128 = v31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_120 : Dense.pack (data.drop 120) 3018 13 3 1 0 = v31_120 :=
  Dense.suffix (start := 120) (count := 8) q31_128 p31_120

private noncomputable def v31_112 : Nat :=
  sevenBlock! data 3018 13 3 1 112 8 v31_120

private theorem p31_112 :
    Dense.pack ((data.drop 112).take 8) 3018 13 3 1 v31_120 = v31_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_112 : Dense.pack (data.drop 112) 3018 13 3 1 0 = v31_112 :=
  Dense.suffix (start := 112) (count := 8) q31_120 p31_112

private noncomputable def v31_104 : Nat :=
  sevenBlock! data 3018 13 3 1 104 8 v31_112

private theorem p31_104 :
    Dense.pack ((data.drop 104).take 8) 3018 13 3 1 v31_112 = v31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_104 : Dense.pack (data.drop 104) 3018 13 3 1 0 = v31_104 :=
  Dense.suffix (start := 104) (count := 8) q31_112 p31_104

private noncomputable def v31_96 : Nat :=
  sevenBlock! data 3018 13 3 1 96 8 v31_104

private theorem p31_96 :
    Dense.pack ((data.drop 96).take 8) 3018 13 3 1 v31_104 = v31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_96 : Dense.pack (data.drop 96) 3018 13 3 1 0 = v31_96 :=
  Dense.suffix (start := 96) (count := 8) q31_104 p31_96

private noncomputable def v31_88 : Nat :=
  sevenBlock! data 3018 13 3 1 88 8 v31_96

private theorem p31_88 :
    Dense.pack ((data.drop 88).take 8) 3018 13 3 1 v31_96 = v31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_88 : Dense.pack (data.drop 88) 3018 13 3 1 0 = v31_88 :=
  Dense.suffix (start := 88) (count := 8) q31_96 p31_88

private noncomputable def v31_80 : Nat :=
  sevenBlock! data 3018 13 3 1 80 8 v31_88

private theorem p31_80 :
    Dense.pack ((data.drop 80).take 8) 3018 13 3 1 v31_88 = v31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_80 : Dense.pack (data.drop 80) 3018 13 3 1 0 = v31_80 :=
  Dense.suffix (start := 80) (count := 8) q31_88 p31_80

private noncomputable def v31_72 : Nat :=
  sevenBlock! data 3018 13 3 1 72 8 v31_80

private theorem p31_72 :
    Dense.pack ((data.drop 72).take 8) 3018 13 3 1 v31_80 = v31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_72 : Dense.pack (data.drop 72) 3018 13 3 1 0 = v31_72 :=
  Dense.suffix (start := 72) (count := 8) q31_80 p31_72

private noncomputable def v31_64 : Nat :=
  sevenBlock! data 3018 13 3 1 64 8 v31_72

private theorem p31_64 :
    Dense.pack ((data.drop 64).take 8) 3018 13 3 1 v31_72 = v31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_64 : Dense.pack (data.drop 64) 3018 13 3 1 0 = v31_64 :=
  Dense.suffix (start := 64) (count := 8) q31_72 p31_64

private noncomputable def v31_56 : Nat :=
  sevenBlock! data 3018 13 3 1 56 8 v31_64

private theorem p31_56 :
    Dense.pack ((data.drop 56).take 8) 3018 13 3 1 v31_64 = v31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_56 : Dense.pack (data.drop 56) 3018 13 3 1 0 = v31_56 :=
  Dense.suffix (start := 56) (count := 8) q31_64 p31_56

private noncomputable def v31_48 : Nat :=
  sevenBlock! data 3018 13 3 1 48 8 v31_56

private theorem p31_48 :
    Dense.pack ((data.drop 48).take 8) 3018 13 3 1 v31_56 = v31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_48 : Dense.pack (data.drop 48) 3018 13 3 1 0 = v31_48 :=
  Dense.suffix (start := 48) (count := 8) q31_56 p31_48

private noncomputable def v31_40 : Nat :=
  sevenBlock! data 3018 13 3 1 40 8 v31_48

private theorem p31_40 :
    Dense.pack ((data.drop 40).take 8) 3018 13 3 1 v31_48 = v31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_40 : Dense.pack (data.drop 40) 3018 13 3 1 0 = v31_40 :=
  Dense.suffix (start := 40) (count := 8) q31_48 p31_40

private noncomputable def v31_32 : Nat :=
  sevenBlock! data 3018 13 3 1 32 8 v31_40

private theorem p31_32 :
    Dense.pack ((data.drop 32).take 8) 3018 13 3 1 v31_40 = v31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_32 : Dense.pack (data.drop 32) 3018 13 3 1 0 = v31_32 :=
  Dense.suffix (start := 32) (count := 8) q31_40 p31_32

private noncomputable def v31_24 : Nat :=
  sevenBlock! data 3018 13 3 1 24 8 v31_32

private theorem p31_24 :
    Dense.pack ((data.drop 24).take 8) 3018 13 3 1 v31_32 = v31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_24 : Dense.pack (data.drop 24) 3018 13 3 1 0 = v31_24 :=
  Dense.suffix (start := 24) (count := 8) q31_32 p31_24

private noncomputable def v31_16 : Nat :=
  sevenBlock! data 3018 13 3 1 16 8 v31_24

private theorem p31_16 :
    Dense.pack ((data.drop 16).take 8) 3018 13 3 1 v31_24 = v31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_16 : Dense.pack (data.drop 16) 3018 13 3 1 0 = v31_16 :=
  Dense.suffix (start := 16) (count := 8) q31_24 p31_16

private noncomputable def v31_8 : Nat :=
  sevenBlock! data 3018 13 3 1 8 8 v31_16

private theorem p31_8 :
    Dense.pack ((data.drop 8).take 8) 3018 13 3 1 v31_16 = v31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_8 : Dense.pack (data.drop 8) 3018 13 3 1 0 = v31_8 :=
  Dense.suffix (start := 8) (count := 8) q31_16 p31_8

private theorem p31_0 : Dense.pack (data.take 8) 3018 13 3 1 v31_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed31 : Dense.widePack data 3018 13 3 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q31_8 p31_0

private noncomputable def v32_136 : Nat :=
  sevenBlock! data 3018 32 3 2 136 7 0

private theorem q32_136 : Dense.pack (data.drop 136) 3018 32 3 2 0 = v32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v32_128 : Nat :=
  sevenBlock! data 3018 32 3 2 128 8 v32_136

private theorem p32_128 :
    Dense.pack ((data.drop 128).take 8) 3018 32 3 2 v32_136 = v32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_128 : Dense.pack (data.drop 128) 3018 32 3 2 0 = v32_128 :=
  Dense.suffix (start := 128) (count := 8) q32_136 p32_128

private noncomputable def v32_120 : Nat :=
  sevenBlock! data 3018 32 3 2 120 8 v32_128

private theorem p32_120 :
    Dense.pack ((data.drop 120).take 8) 3018 32 3 2 v32_128 = v32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_120 : Dense.pack (data.drop 120) 3018 32 3 2 0 = v32_120 :=
  Dense.suffix (start := 120) (count := 8) q32_128 p32_120

private noncomputable def v32_112 : Nat :=
  sevenBlock! data 3018 32 3 2 112 8 v32_120

private theorem p32_112 :
    Dense.pack ((data.drop 112).take 8) 3018 32 3 2 v32_120 = v32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_112 : Dense.pack (data.drop 112) 3018 32 3 2 0 = v32_112 :=
  Dense.suffix (start := 112) (count := 8) q32_120 p32_112

private noncomputable def v32_104 : Nat :=
  sevenBlock! data 3018 32 3 2 104 8 v32_112

private theorem p32_104 :
    Dense.pack ((data.drop 104).take 8) 3018 32 3 2 v32_112 = v32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_104 : Dense.pack (data.drop 104) 3018 32 3 2 0 = v32_104 :=
  Dense.suffix (start := 104) (count := 8) q32_112 p32_104

private noncomputable def v32_96 : Nat :=
  sevenBlock! data 3018 32 3 2 96 8 v32_104

private theorem p32_96 :
    Dense.pack ((data.drop 96).take 8) 3018 32 3 2 v32_104 = v32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_96 : Dense.pack (data.drop 96) 3018 32 3 2 0 = v32_96 :=
  Dense.suffix (start := 96) (count := 8) q32_104 p32_96

private noncomputable def v32_88 : Nat :=
  sevenBlock! data 3018 32 3 2 88 8 v32_96

private theorem p32_88 :
    Dense.pack ((data.drop 88).take 8) 3018 32 3 2 v32_96 = v32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_88 : Dense.pack (data.drop 88) 3018 32 3 2 0 = v32_88 :=
  Dense.suffix (start := 88) (count := 8) q32_96 p32_88

private noncomputable def v32_80 : Nat :=
  sevenBlock! data 3018 32 3 2 80 8 v32_88

private theorem p32_80 :
    Dense.pack ((data.drop 80).take 8) 3018 32 3 2 v32_88 = v32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_80 : Dense.pack (data.drop 80) 3018 32 3 2 0 = v32_80 :=
  Dense.suffix (start := 80) (count := 8) q32_88 p32_80

private noncomputable def v32_72 : Nat :=
  sevenBlock! data 3018 32 3 2 72 8 v32_80

private theorem p32_72 :
    Dense.pack ((data.drop 72).take 8) 3018 32 3 2 v32_80 = v32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_72 : Dense.pack (data.drop 72) 3018 32 3 2 0 = v32_72 :=
  Dense.suffix (start := 72) (count := 8) q32_80 p32_72

private noncomputable def v32_64 : Nat :=
  sevenBlock! data 3018 32 3 2 64 8 v32_72

private theorem p32_64 :
    Dense.pack ((data.drop 64).take 8) 3018 32 3 2 v32_72 = v32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_64 : Dense.pack (data.drop 64) 3018 32 3 2 0 = v32_64 :=
  Dense.suffix (start := 64) (count := 8) q32_72 p32_64

private noncomputable def v32_56 : Nat :=
  sevenBlock! data 3018 32 3 2 56 8 v32_64

private theorem p32_56 :
    Dense.pack ((data.drop 56).take 8) 3018 32 3 2 v32_64 = v32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_56 : Dense.pack (data.drop 56) 3018 32 3 2 0 = v32_56 :=
  Dense.suffix (start := 56) (count := 8) q32_64 p32_56

private noncomputable def v32_48 : Nat :=
  sevenBlock! data 3018 32 3 2 48 8 v32_56

private theorem p32_48 :
    Dense.pack ((data.drop 48).take 8) 3018 32 3 2 v32_56 = v32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_48 : Dense.pack (data.drop 48) 3018 32 3 2 0 = v32_48 :=
  Dense.suffix (start := 48) (count := 8) q32_56 p32_48

private noncomputable def v32_40 : Nat :=
  sevenBlock! data 3018 32 3 2 40 8 v32_48

private theorem p32_40 :
    Dense.pack ((data.drop 40).take 8) 3018 32 3 2 v32_48 = v32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_40 : Dense.pack (data.drop 40) 3018 32 3 2 0 = v32_40 :=
  Dense.suffix (start := 40) (count := 8) q32_48 p32_40

private noncomputable def v32_32 : Nat :=
  sevenBlock! data 3018 32 3 2 32 8 v32_40

private theorem p32_32 :
    Dense.pack ((data.drop 32).take 8) 3018 32 3 2 v32_40 = v32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_32 : Dense.pack (data.drop 32) 3018 32 3 2 0 = v32_32 :=
  Dense.suffix (start := 32) (count := 8) q32_40 p32_32

private noncomputable def v32_24 : Nat :=
  sevenBlock! data 3018 32 3 2 24 8 v32_32

private theorem p32_24 :
    Dense.pack ((data.drop 24).take 8) 3018 32 3 2 v32_32 = v32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_24 : Dense.pack (data.drop 24) 3018 32 3 2 0 = v32_24 :=
  Dense.suffix (start := 24) (count := 8) q32_32 p32_24

private noncomputable def v32_16 : Nat :=
  sevenBlock! data 3018 32 3 2 16 8 v32_24

private theorem p32_16 :
    Dense.pack ((data.drop 16).take 8) 3018 32 3 2 v32_24 = v32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_16 : Dense.pack (data.drop 16) 3018 32 3 2 0 = v32_16 :=
  Dense.suffix (start := 16) (count := 8) q32_24 p32_16

private noncomputable def v32_8 : Nat :=
  sevenBlock! data 3018 32 3 2 8 8 v32_16

private theorem p32_8 :
    Dense.pack ((data.drop 8).take 8) 3018 32 3 2 v32_16 = v32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_8 : Dense.pack (data.drop 8) 3018 32 3 2 0 = v32_8 :=
  Dense.suffix (start := 8) (count := 8) q32_16 p32_8

private theorem p32_0 : Dense.pack (data.take 8) 3018 32 3 2 v32_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed32 : Dense.widePack data 3018 32 3 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q32_8 p32_0

private noncomputable def v33_136 : Nat :=
  sevenBlock! data 3018 41 3 3 136 7 0

private theorem q33_136 : Dense.pack (data.drop 136) 3018 41 3 3 0 = v33_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v33_128 : Nat :=
  sevenBlock! data 3018 41 3 3 128 8 v33_136

private theorem p33_128 :
    Dense.pack ((data.drop 128).take 8) 3018 41 3 3 v33_136 = v33_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_128 : Dense.pack (data.drop 128) 3018 41 3 3 0 = v33_128 :=
  Dense.suffix (start := 128) (count := 8) q33_136 p33_128

private noncomputable def v33_120 : Nat :=
  sevenBlock! data 3018 41 3 3 120 8 v33_128

private theorem p33_120 :
    Dense.pack ((data.drop 120).take 8) 3018 41 3 3 v33_128 = v33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_120 : Dense.pack (data.drop 120) 3018 41 3 3 0 = v33_120 :=
  Dense.suffix (start := 120) (count := 8) q33_128 p33_120

private noncomputable def v33_112 : Nat :=
  sevenBlock! data 3018 41 3 3 112 8 v33_120

private theorem p33_112 :
    Dense.pack ((data.drop 112).take 8) 3018 41 3 3 v33_120 = v33_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_112 : Dense.pack (data.drop 112) 3018 41 3 3 0 = v33_112 :=
  Dense.suffix (start := 112) (count := 8) q33_120 p33_112

private noncomputable def v33_104 : Nat :=
  sevenBlock! data 3018 41 3 3 104 8 v33_112

private theorem p33_104 :
    Dense.pack ((data.drop 104).take 8) 3018 41 3 3 v33_112 = v33_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_104 : Dense.pack (data.drop 104) 3018 41 3 3 0 = v33_104 :=
  Dense.suffix (start := 104) (count := 8) q33_112 p33_104

private noncomputable def v33_96 : Nat :=
  sevenBlock! data 3018 41 3 3 96 8 v33_104

private theorem p33_96 :
    Dense.pack ((data.drop 96).take 8) 3018 41 3 3 v33_104 = v33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_96 : Dense.pack (data.drop 96) 3018 41 3 3 0 = v33_96 :=
  Dense.suffix (start := 96) (count := 8) q33_104 p33_96

private noncomputable def v33_88 : Nat :=
  sevenBlock! data 3018 41 3 3 88 8 v33_96

private theorem p33_88 :
    Dense.pack ((data.drop 88).take 8) 3018 41 3 3 v33_96 = v33_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_88 : Dense.pack (data.drop 88) 3018 41 3 3 0 = v33_88 :=
  Dense.suffix (start := 88) (count := 8) q33_96 p33_88

private noncomputable def v33_80 : Nat :=
  sevenBlock! data 3018 41 3 3 80 8 v33_88

private theorem p33_80 :
    Dense.pack ((data.drop 80).take 8) 3018 41 3 3 v33_88 = v33_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_80 : Dense.pack (data.drop 80) 3018 41 3 3 0 = v33_80 :=
  Dense.suffix (start := 80) (count := 8) q33_88 p33_80

private noncomputable def v33_72 : Nat :=
  sevenBlock! data 3018 41 3 3 72 8 v33_80

private theorem p33_72 :
    Dense.pack ((data.drop 72).take 8) 3018 41 3 3 v33_80 = v33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_72 : Dense.pack (data.drop 72) 3018 41 3 3 0 = v33_72 :=
  Dense.suffix (start := 72) (count := 8) q33_80 p33_72

private noncomputable def v33_64 : Nat :=
  sevenBlock! data 3018 41 3 3 64 8 v33_72

private theorem p33_64 :
    Dense.pack ((data.drop 64).take 8) 3018 41 3 3 v33_72 = v33_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_64 : Dense.pack (data.drop 64) 3018 41 3 3 0 = v33_64 :=
  Dense.suffix (start := 64) (count := 8) q33_72 p33_64

private noncomputable def v33_56 : Nat :=
  sevenBlock! data 3018 41 3 3 56 8 v33_64

private theorem p33_56 :
    Dense.pack ((data.drop 56).take 8) 3018 41 3 3 v33_64 = v33_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_56 : Dense.pack (data.drop 56) 3018 41 3 3 0 = v33_56 :=
  Dense.suffix (start := 56) (count := 8) q33_64 p33_56

private noncomputable def v33_48 : Nat :=
  sevenBlock! data 3018 41 3 3 48 8 v33_56

private theorem p33_48 :
    Dense.pack ((data.drop 48).take 8) 3018 41 3 3 v33_56 = v33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_48 : Dense.pack (data.drop 48) 3018 41 3 3 0 = v33_48 :=
  Dense.suffix (start := 48) (count := 8) q33_56 p33_48

private noncomputable def v33_40 : Nat :=
  sevenBlock! data 3018 41 3 3 40 8 v33_48

private theorem p33_40 :
    Dense.pack ((data.drop 40).take 8) 3018 41 3 3 v33_48 = v33_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_40 : Dense.pack (data.drop 40) 3018 41 3 3 0 = v33_40 :=
  Dense.suffix (start := 40) (count := 8) q33_48 p33_40

private noncomputable def v33_32 : Nat :=
  sevenBlock! data 3018 41 3 3 32 8 v33_40

private theorem p33_32 :
    Dense.pack ((data.drop 32).take 8) 3018 41 3 3 v33_40 = v33_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_32 : Dense.pack (data.drop 32) 3018 41 3 3 0 = v33_32 :=
  Dense.suffix (start := 32) (count := 8) q33_40 p33_32

private noncomputable def v33_24 : Nat :=
  sevenBlock! data 3018 41 3 3 24 8 v33_32

private theorem p33_24 :
    Dense.pack ((data.drop 24).take 8) 3018 41 3 3 v33_32 = v33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_24 : Dense.pack (data.drop 24) 3018 41 3 3 0 = v33_24 :=
  Dense.suffix (start := 24) (count := 8) q33_32 p33_24

private noncomputable def v33_16 : Nat :=
  sevenBlock! data 3018 41 3 3 16 8 v33_24

private theorem p33_16 :
    Dense.pack ((data.drop 16).take 8) 3018 41 3 3 v33_24 = v33_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_16 : Dense.pack (data.drop 16) 3018 41 3 3 0 = v33_16 :=
  Dense.suffix (start := 16) (count := 8) q33_24 p33_16

private noncomputable def v33_8 : Nat :=
  sevenBlock! data 3018 41 3 3 8 8 v33_16

private theorem p33_8 :
    Dense.pack ((data.drop 8).take 8) 3018 41 3 3 v33_16 = v33_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_8 : Dense.pack (data.drop 8) 3018 41 3 3 0 = v33_8 :=
  Dense.suffix (start := 8) (count := 8) q33_16 p33_8

private theorem p33_0 : Dense.pack (data.take 8) 3018 41 3 3 v33_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed33 : Dense.widePack data 3018 41 3 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q33_8 p33_0

private noncomputable def v34_136 : Nat :=
  sevenBlock! data 3018 36 3 4 136 7 0

private theorem q34_136 : Dense.pack (data.drop 136) 3018 36 3 4 0 = v34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v34_128 : Nat :=
  sevenBlock! data 3018 36 3 4 128 8 v34_136

private theorem p34_128 :
    Dense.pack ((data.drop 128).take 8) 3018 36 3 4 v34_136 = v34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_128 : Dense.pack (data.drop 128) 3018 36 3 4 0 = v34_128 :=
  Dense.suffix (start := 128) (count := 8) q34_136 p34_128

private noncomputable def v34_120 : Nat :=
  sevenBlock! data 3018 36 3 4 120 8 v34_128

private theorem p34_120 :
    Dense.pack ((data.drop 120).take 8) 3018 36 3 4 v34_128 = v34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_120 : Dense.pack (data.drop 120) 3018 36 3 4 0 = v34_120 :=
  Dense.suffix (start := 120) (count := 8) q34_128 p34_120

private noncomputable def v34_112 : Nat :=
  sevenBlock! data 3018 36 3 4 112 8 v34_120

private theorem p34_112 :
    Dense.pack ((data.drop 112).take 8) 3018 36 3 4 v34_120 = v34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_112 : Dense.pack (data.drop 112) 3018 36 3 4 0 = v34_112 :=
  Dense.suffix (start := 112) (count := 8) q34_120 p34_112

private noncomputable def v34_104 : Nat :=
  sevenBlock! data 3018 36 3 4 104 8 v34_112

private theorem p34_104 :
    Dense.pack ((data.drop 104).take 8) 3018 36 3 4 v34_112 = v34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_104 : Dense.pack (data.drop 104) 3018 36 3 4 0 = v34_104 :=
  Dense.suffix (start := 104) (count := 8) q34_112 p34_104

private noncomputable def v34_96 : Nat :=
  sevenBlock! data 3018 36 3 4 96 8 v34_104

private theorem p34_96 :
    Dense.pack ((data.drop 96).take 8) 3018 36 3 4 v34_104 = v34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_96 : Dense.pack (data.drop 96) 3018 36 3 4 0 = v34_96 :=
  Dense.suffix (start := 96) (count := 8) q34_104 p34_96

private noncomputable def v34_88 : Nat :=
  sevenBlock! data 3018 36 3 4 88 8 v34_96

private theorem p34_88 :
    Dense.pack ((data.drop 88).take 8) 3018 36 3 4 v34_96 = v34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_88 : Dense.pack (data.drop 88) 3018 36 3 4 0 = v34_88 :=
  Dense.suffix (start := 88) (count := 8) q34_96 p34_88

private noncomputable def v34_80 : Nat :=
  sevenBlock! data 3018 36 3 4 80 8 v34_88

private theorem p34_80 :
    Dense.pack ((data.drop 80).take 8) 3018 36 3 4 v34_88 = v34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_80 : Dense.pack (data.drop 80) 3018 36 3 4 0 = v34_80 :=
  Dense.suffix (start := 80) (count := 8) q34_88 p34_80

private noncomputable def v34_72 : Nat :=
  sevenBlock! data 3018 36 3 4 72 8 v34_80

private theorem p34_72 :
    Dense.pack ((data.drop 72).take 8) 3018 36 3 4 v34_80 = v34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_72 : Dense.pack (data.drop 72) 3018 36 3 4 0 = v34_72 :=
  Dense.suffix (start := 72) (count := 8) q34_80 p34_72

private noncomputable def v34_64 : Nat :=
  sevenBlock! data 3018 36 3 4 64 8 v34_72

private theorem p34_64 :
    Dense.pack ((data.drop 64).take 8) 3018 36 3 4 v34_72 = v34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_64 : Dense.pack (data.drop 64) 3018 36 3 4 0 = v34_64 :=
  Dense.suffix (start := 64) (count := 8) q34_72 p34_64

private noncomputable def v34_56 : Nat :=
  sevenBlock! data 3018 36 3 4 56 8 v34_64

private theorem p34_56 :
    Dense.pack ((data.drop 56).take 8) 3018 36 3 4 v34_64 = v34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_56 : Dense.pack (data.drop 56) 3018 36 3 4 0 = v34_56 :=
  Dense.suffix (start := 56) (count := 8) q34_64 p34_56

private noncomputable def v34_48 : Nat :=
  sevenBlock! data 3018 36 3 4 48 8 v34_56

private theorem p34_48 :
    Dense.pack ((data.drop 48).take 8) 3018 36 3 4 v34_56 = v34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_48 : Dense.pack (data.drop 48) 3018 36 3 4 0 = v34_48 :=
  Dense.suffix (start := 48) (count := 8) q34_56 p34_48

private noncomputable def v34_40 : Nat :=
  sevenBlock! data 3018 36 3 4 40 8 v34_48

private theorem p34_40 :
    Dense.pack ((data.drop 40).take 8) 3018 36 3 4 v34_48 = v34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_40 : Dense.pack (data.drop 40) 3018 36 3 4 0 = v34_40 :=
  Dense.suffix (start := 40) (count := 8) q34_48 p34_40

private noncomputable def v34_32 : Nat :=
  sevenBlock! data 3018 36 3 4 32 8 v34_40

private theorem p34_32 :
    Dense.pack ((data.drop 32).take 8) 3018 36 3 4 v34_40 = v34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_32 : Dense.pack (data.drop 32) 3018 36 3 4 0 = v34_32 :=
  Dense.suffix (start := 32) (count := 8) q34_40 p34_32

private noncomputable def v34_24 : Nat :=
  sevenBlock! data 3018 36 3 4 24 8 v34_32

private theorem p34_24 :
    Dense.pack ((data.drop 24).take 8) 3018 36 3 4 v34_32 = v34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_24 : Dense.pack (data.drop 24) 3018 36 3 4 0 = v34_24 :=
  Dense.suffix (start := 24) (count := 8) q34_32 p34_24

private noncomputable def v34_16 : Nat :=
  sevenBlock! data 3018 36 3 4 16 8 v34_24

private theorem p34_16 :
    Dense.pack ((data.drop 16).take 8) 3018 36 3 4 v34_24 = v34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_16 : Dense.pack (data.drop 16) 3018 36 3 4 0 = v34_16 :=
  Dense.suffix (start := 16) (count := 8) q34_24 p34_16

private noncomputable def v34_8 : Nat :=
  sevenBlock! data 3018 36 3 4 8 8 v34_16

private theorem p34_8 :
    Dense.pack ((data.drop 8).take 8) 3018 36 3 4 v34_16 = v34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_8 : Dense.pack (data.drop 8) 3018 36 3 4 0 = v34_8 :=
  Dense.suffix (start := 8) (count := 8) q34_16 p34_8

private theorem p34_0 : Dense.pack (data.take 8) 3018 36 3 4 v34_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed34 : Dense.widePack data 3018 36 3 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q34_8 p34_0

end Erdos699.Peaks.Eight.P1430Case142
