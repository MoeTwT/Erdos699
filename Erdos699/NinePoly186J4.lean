module

public import Erdos699.NinePoly186Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Packed Taylor conditions for first coordinate 4
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.P186

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

open Erdos699.Seven.Jet

private noncomputable def v40_184 : Nat :=
  sevenBlock! data 8321 40 4 0 184 3 0

private theorem q40_184 : Dense.pack (data.drop 184) 8321 40 4 0 0 = v40_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v40_176 : Nat :=
  sevenBlock! data 8321 40 4 0 176 8 v40_184

private theorem p40_176 :
    Dense.pack ((data.drop 176).take 8) 8321 40 4 0 v40_184 = v40_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_176 : Dense.pack (data.drop 176) 8321 40 4 0 0 = v40_176 :=
  Dense.suffix (start := 176) (count := 8) q40_184 p40_176

private noncomputable def v40_168 : Nat :=
  sevenBlock! data 8321 40 4 0 168 8 v40_176

private theorem p40_168 :
    Dense.pack ((data.drop 168).take 8) 8321 40 4 0 v40_176 = v40_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_168 : Dense.pack (data.drop 168) 8321 40 4 0 0 = v40_168 :=
  Dense.suffix (start := 168) (count := 8) q40_176 p40_168

private noncomputable def v40_160 : Nat :=
  sevenBlock! data 8321 40 4 0 160 8 v40_168

private theorem p40_160 :
    Dense.pack ((data.drop 160).take 8) 8321 40 4 0 v40_168 = v40_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_160 : Dense.pack (data.drop 160) 8321 40 4 0 0 = v40_160 :=
  Dense.suffix (start := 160) (count := 8) q40_168 p40_160

private noncomputable def v40_152 : Nat :=
  sevenBlock! data 8321 40 4 0 152 8 v40_160

private theorem p40_152 :
    Dense.pack ((data.drop 152).take 8) 8321 40 4 0 v40_160 = v40_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_152 : Dense.pack (data.drop 152) 8321 40 4 0 0 = v40_152 :=
  Dense.suffix (start := 152) (count := 8) q40_160 p40_152

private noncomputable def v40_144 : Nat :=
  sevenBlock! data 8321 40 4 0 144 8 v40_152

private theorem p40_144 :
    Dense.pack ((data.drop 144).take 8) 8321 40 4 0 v40_152 = v40_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_144 : Dense.pack (data.drop 144) 8321 40 4 0 0 = v40_144 :=
  Dense.suffix (start := 144) (count := 8) q40_152 p40_144

private noncomputable def v40_136 : Nat :=
  sevenBlock! data 8321 40 4 0 136 8 v40_144

private theorem p40_136 :
    Dense.pack ((data.drop 136).take 8) 8321 40 4 0 v40_144 = v40_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_136 : Dense.pack (data.drop 136) 8321 40 4 0 0 = v40_136 :=
  Dense.suffix (start := 136) (count := 8) q40_144 p40_136

private noncomputable def v40_128 : Nat :=
  sevenBlock! data 8321 40 4 0 128 8 v40_136

private theorem p40_128 :
    Dense.pack ((data.drop 128).take 8) 8321 40 4 0 v40_136 = v40_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_128 : Dense.pack (data.drop 128) 8321 40 4 0 0 = v40_128 :=
  Dense.suffix (start := 128) (count := 8) q40_136 p40_128

private noncomputable def v40_120 : Nat :=
  sevenBlock! data 8321 40 4 0 120 8 v40_128

private theorem p40_120 :
    Dense.pack ((data.drop 120).take 8) 8321 40 4 0 v40_128 = v40_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_120 : Dense.pack (data.drop 120) 8321 40 4 0 0 = v40_120 :=
  Dense.suffix (start := 120) (count := 8) q40_128 p40_120

private noncomputable def v40_112 : Nat :=
  sevenBlock! data 8321 40 4 0 112 8 v40_120

private theorem p40_112 :
    Dense.pack ((data.drop 112).take 8) 8321 40 4 0 v40_120 = v40_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_112 : Dense.pack (data.drop 112) 8321 40 4 0 0 = v40_112 :=
  Dense.suffix (start := 112) (count := 8) q40_120 p40_112

private noncomputable def v40_104 : Nat :=
  sevenBlock! data 8321 40 4 0 104 8 v40_112

private theorem p40_104 :
    Dense.pack ((data.drop 104).take 8) 8321 40 4 0 v40_112 = v40_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_104 : Dense.pack (data.drop 104) 8321 40 4 0 0 = v40_104 :=
  Dense.suffix (start := 104) (count := 8) q40_112 p40_104

private noncomputable def v40_96 : Nat :=
  sevenBlock! data 8321 40 4 0 96 8 v40_104

private theorem p40_96 :
    Dense.pack ((data.drop 96).take 8) 8321 40 4 0 v40_104 = v40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_96 : Dense.pack (data.drop 96) 8321 40 4 0 0 = v40_96 :=
  Dense.suffix (start := 96) (count := 8) q40_104 p40_96

private noncomputable def v40_88 : Nat :=
  sevenBlock! data 8321 40 4 0 88 8 v40_96

private theorem p40_88 :
    Dense.pack ((data.drop 88).take 8) 8321 40 4 0 v40_96 = v40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_88 : Dense.pack (data.drop 88) 8321 40 4 0 0 = v40_88 :=
  Dense.suffix (start := 88) (count := 8) q40_96 p40_88

private noncomputable def v40_80 : Nat :=
  sevenBlock! data 8321 40 4 0 80 8 v40_88

private theorem p40_80 :
    Dense.pack ((data.drop 80).take 8) 8321 40 4 0 v40_88 = v40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_80 : Dense.pack (data.drop 80) 8321 40 4 0 0 = v40_80 :=
  Dense.suffix (start := 80) (count := 8) q40_88 p40_80

private noncomputable def v40_72 : Nat :=
  sevenBlock! data 8321 40 4 0 72 8 v40_80

private theorem p40_72 :
    Dense.pack ((data.drop 72).take 8) 8321 40 4 0 v40_80 = v40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_72 : Dense.pack (data.drop 72) 8321 40 4 0 0 = v40_72 :=
  Dense.suffix (start := 72) (count := 8) q40_80 p40_72

private noncomputable def v40_64 : Nat :=
  sevenBlock! data 8321 40 4 0 64 8 v40_72

private theorem p40_64 :
    Dense.pack ((data.drop 64).take 8) 8321 40 4 0 v40_72 = v40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_64 : Dense.pack (data.drop 64) 8321 40 4 0 0 = v40_64 :=
  Dense.suffix (start := 64) (count := 8) q40_72 p40_64

private noncomputable def v40_56 : Nat :=
  sevenBlock! data 8321 40 4 0 56 8 v40_64

private theorem p40_56 :
    Dense.pack ((data.drop 56).take 8) 8321 40 4 0 v40_64 = v40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_56 : Dense.pack (data.drop 56) 8321 40 4 0 0 = v40_56 :=
  Dense.suffix (start := 56) (count := 8) q40_64 p40_56

private noncomputable def v40_48 : Nat :=
  sevenBlock! data 8321 40 4 0 48 8 v40_56

private theorem p40_48 :
    Dense.pack ((data.drop 48).take 8) 8321 40 4 0 v40_56 = v40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_48 : Dense.pack (data.drop 48) 8321 40 4 0 0 = v40_48 :=
  Dense.suffix (start := 48) (count := 8) q40_56 p40_48

private noncomputable def v40_40 : Nat :=
  sevenBlock! data 8321 40 4 0 40 8 v40_48

private theorem p40_40 :
    Dense.pack ((data.drop 40).take 8) 8321 40 4 0 v40_48 = v40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_40 : Dense.pack (data.drop 40) 8321 40 4 0 0 = v40_40 :=
  Dense.suffix (start := 40) (count := 8) q40_48 p40_40

private noncomputable def v40_32 : Nat :=
  sevenBlock! data 8321 40 4 0 32 8 v40_40

private theorem p40_32 :
    Dense.pack ((data.drop 32).take 8) 8321 40 4 0 v40_40 = v40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_32 : Dense.pack (data.drop 32) 8321 40 4 0 0 = v40_32 :=
  Dense.suffix (start := 32) (count := 8) q40_40 p40_32

private noncomputable def v40_24 : Nat :=
  sevenBlock! data 8321 40 4 0 24 8 v40_32

private theorem p40_24 :
    Dense.pack ((data.drop 24).take 8) 8321 40 4 0 v40_32 = v40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_24 : Dense.pack (data.drop 24) 8321 40 4 0 0 = v40_24 :=
  Dense.suffix (start := 24) (count := 8) q40_32 p40_24

private noncomputable def v40_16 : Nat :=
  sevenBlock! data 8321 40 4 0 16 8 v40_24

private theorem p40_16 :
    Dense.pack ((data.drop 16).take 8) 8321 40 4 0 v40_24 = v40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_16 : Dense.pack (data.drop 16) 8321 40 4 0 0 = v40_16 :=
  Dense.suffix (start := 16) (count := 8) q40_24 p40_16

private noncomputable def v40_8 : Nat :=
  sevenBlock! data 8321 40 4 0 8 8 v40_16

private theorem p40_8 :
    Dense.pack ((data.drop 8).take 8) 8321 40 4 0 v40_16 = v40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_8 : Dense.pack (data.drop 8) 8321 40 4 0 0 = v40_8 :=
  Dense.suffix (start := 8) (count := 8) q40_16 p40_8

private theorem p40_0 : Dense.pack (data.take 8) 8321 40 4 0 v40_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed40 : Dense.widePack data 8321 40 4 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q40_8 p40_0

private noncomputable def v41_184 : Nat :=
  sevenBlock! data 8321 32 4 1 184 3 0

private theorem q41_184 : Dense.pack (data.drop 184) 8321 32 4 1 0 = v41_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v41_176 : Nat :=
  sevenBlock! data 8321 32 4 1 176 8 v41_184

private theorem p41_176 :
    Dense.pack ((data.drop 176).take 8) 8321 32 4 1 v41_184 = v41_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_176 : Dense.pack (data.drop 176) 8321 32 4 1 0 = v41_176 :=
  Dense.suffix (start := 176) (count := 8) q41_184 p41_176

private noncomputable def v41_168 : Nat :=
  sevenBlock! data 8321 32 4 1 168 8 v41_176

private theorem p41_168 :
    Dense.pack ((data.drop 168).take 8) 8321 32 4 1 v41_176 = v41_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_168 : Dense.pack (data.drop 168) 8321 32 4 1 0 = v41_168 :=
  Dense.suffix (start := 168) (count := 8) q41_176 p41_168

private noncomputable def v41_160 : Nat :=
  sevenBlock! data 8321 32 4 1 160 8 v41_168

private theorem p41_160 :
    Dense.pack ((data.drop 160).take 8) 8321 32 4 1 v41_168 = v41_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_160 : Dense.pack (data.drop 160) 8321 32 4 1 0 = v41_160 :=
  Dense.suffix (start := 160) (count := 8) q41_168 p41_160

private noncomputable def v41_152 : Nat :=
  sevenBlock! data 8321 32 4 1 152 8 v41_160

private theorem p41_152 :
    Dense.pack ((data.drop 152).take 8) 8321 32 4 1 v41_160 = v41_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_152 : Dense.pack (data.drop 152) 8321 32 4 1 0 = v41_152 :=
  Dense.suffix (start := 152) (count := 8) q41_160 p41_152

private noncomputable def v41_144 : Nat :=
  sevenBlock! data 8321 32 4 1 144 8 v41_152

private theorem p41_144 :
    Dense.pack ((data.drop 144).take 8) 8321 32 4 1 v41_152 = v41_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_144 : Dense.pack (data.drop 144) 8321 32 4 1 0 = v41_144 :=
  Dense.suffix (start := 144) (count := 8) q41_152 p41_144

private noncomputable def v41_136 : Nat :=
  sevenBlock! data 8321 32 4 1 136 8 v41_144

private theorem p41_136 :
    Dense.pack ((data.drop 136).take 8) 8321 32 4 1 v41_144 = v41_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_136 : Dense.pack (data.drop 136) 8321 32 4 1 0 = v41_136 :=
  Dense.suffix (start := 136) (count := 8) q41_144 p41_136

private noncomputable def v41_128 : Nat :=
  sevenBlock! data 8321 32 4 1 128 8 v41_136

private theorem p41_128 :
    Dense.pack ((data.drop 128).take 8) 8321 32 4 1 v41_136 = v41_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_128 : Dense.pack (data.drop 128) 8321 32 4 1 0 = v41_128 :=
  Dense.suffix (start := 128) (count := 8) q41_136 p41_128

private noncomputable def v41_120 : Nat :=
  sevenBlock! data 8321 32 4 1 120 8 v41_128

private theorem p41_120 :
    Dense.pack ((data.drop 120).take 8) 8321 32 4 1 v41_128 = v41_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_120 : Dense.pack (data.drop 120) 8321 32 4 1 0 = v41_120 :=
  Dense.suffix (start := 120) (count := 8) q41_128 p41_120

private noncomputable def v41_112 : Nat :=
  sevenBlock! data 8321 32 4 1 112 8 v41_120

private theorem p41_112 :
    Dense.pack ((data.drop 112).take 8) 8321 32 4 1 v41_120 = v41_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_112 : Dense.pack (data.drop 112) 8321 32 4 1 0 = v41_112 :=
  Dense.suffix (start := 112) (count := 8) q41_120 p41_112

private noncomputable def v41_104 : Nat :=
  sevenBlock! data 8321 32 4 1 104 8 v41_112

private theorem p41_104 :
    Dense.pack ((data.drop 104).take 8) 8321 32 4 1 v41_112 = v41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_104 : Dense.pack (data.drop 104) 8321 32 4 1 0 = v41_104 :=
  Dense.suffix (start := 104) (count := 8) q41_112 p41_104

private noncomputable def v41_96 : Nat :=
  sevenBlock! data 8321 32 4 1 96 8 v41_104

private theorem p41_96 :
    Dense.pack ((data.drop 96).take 8) 8321 32 4 1 v41_104 = v41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_96 : Dense.pack (data.drop 96) 8321 32 4 1 0 = v41_96 :=
  Dense.suffix (start := 96) (count := 8) q41_104 p41_96

private noncomputable def v41_88 : Nat :=
  sevenBlock! data 8321 32 4 1 88 8 v41_96

private theorem p41_88 :
    Dense.pack ((data.drop 88).take 8) 8321 32 4 1 v41_96 = v41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_88 : Dense.pack (data.drop 88) 8321 32 4 1 0 = v41_88 :=
  Dense.suffix (start := 88) (count := 8) q41_96 p41_88

private noncomputable def v41_80 : Nat :=
  sevenBlock! data 8321 32 4 1 80 8 v41_88

private theorem p41_80 :
    Dense.pack ((data.drop 80).take 8) 8321 32 4 1 v41_88 = v41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_80 : Dense.pack (data.drop 80) 8321 32 4 1 0 = v41_80 :=
  Dense.suffix (start := 80) (count := 8) q41_88 p41_80

private noncomputable def v41_72 : Nat :=
  sevenBlock! data 8321 32 4 1 72 8 v41_80

private theorem p41_72 :
    Dense.pack ((data.drop 72).take 8) 8321 32 4 1 v41_80 = v41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_72 : Dense.pack (data.drop 72) 8321 32 4 1 0 = v41_72 :=
  Dense.suffix (start := 72) (count := 8) q41_80 p41_72

private noncomputable def v41_64 : Nat :=
  sevenBlock! data 8321 32 4 1 64 8 v41_72

private theorem p41_64 :
    Dense.pack ((data.drop 64).take 8) 8321 32 4 1 v41_72 = v41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_64 : Dense.pack (data.drop 64) 8321 32 4 1 0 = v41_64 :=
  Dense.suffix (start := 64) (count := 8) q41_72 p41_64

private noncomputable def v41_56 : Nat :=
  sevenBlock! data 8321 32 4 1 56 8 v41_64

private theorem p41_56 :
    Dense.pack ((data.drop 56).take 8) 8321 32 4 1 v41_64 = v41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_56 : Dense.pack (data.drop 56) 8321 32 4 1 0 = v41_56 :=
  Dense.suffix (start := 56) (count := 8) q41_64 p41_56

private noncomputable def v41_48 : Nat :=
  sevenBlock! data 8321 32 4 1 48 8 v41_56

private theorem p41_48 :
    Dense.pack ((data.drop 48).take 8) 8321 32 4 1 v41_56 = v41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_48 : Dense.pack (data.drop 48) 8321 32 4 1 0 = v41_48 :=
  Dense.suffix (start := 48) (count := 8) q41_56 p41_48

private noncomputable def v41_40 : Nat :=
  sevenBlock! data 8321 32 4 1 40 8 v41_48

private theorem p41_40 :
    Dense.pack ((data.drop 40).take 8) 8321 32 4 1 v41_48 = v41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_40 : Dense.pack (data.drop 40) 8321 32 4 1 0 = v41_40 :=
  Dense.suffix (start := 40) (count := 8) q41_48 p41_40

private noncomputable def v41_32 : Nat :=
  sevenBlock! data 8321 32 4 1 32 8 v41_40

private theorem p41_32 :
    Dense.pack ((data.drop 32).take 8) 8321 32 4 1 v41_40 = v41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_32 : Dense.pack (data.drop 32) 8321 32 4 1 0 = v41_32 :=
  Dense.suffix (start := 32) (count := 8) q41_40 p41_32

private noncomputable def v41_24 : Nat :=
  sevenBlock! data 8321 32 4 1 24 8 v41_32

private theorem p41_24 :
    Dense.pack ((data.drop 24).take 8) 8321 32 4 1 v41_32 = v41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_24 : Dense.pack (data.drop 24) 8321 32 4 1 0 = v41_24 :=
  Dense.suffix (start := 24) (count := 8) q41_32 p41_24

private noncomputable def v41_16 : Nat :=
  sevenBlock! data 8321 32 4 1 16 8 v41_24

private theorem p41_16 :
    Dense.pack ((data.drop 16).take 8) 8321 32 4 1 v41_24 = v41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_16 : Dense.pack (data.drop 16) 8321 32 4 1 0 = v41_16 :=
  Dense.suffix (start := 16) (count := 8) q41_24 p41_16

private noncomputable def v41_8 : Nat :=
  sevenBlock! data 8321 32 4 1 8 8 v41_16

private theorem p41_8 :
    Dense.pack ((data.drop 8).take 8) 8321 32 4 1 v41_16 = v41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_8 : Dense.pack (data.drop 8) 8321 32 4 1 0 = v41_8 :=
  Dense.suffix (start := 8) (count := 8) q41_16 p41_8

private theorem p41_0 : Dense.pack (data.take 8) 8321 32 4 1 v41_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed41 : Dense.widePack data 8321 32 4 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q41_8 p41_0

private noncomputable def v42_184 : Nat :=
  sevenBlock! data 8321 32 4 2 184 3 0

private theorem q42_184 : Dense.pack (data.drop 184) 8321 32 4 2 0 = v42_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v42_176 : Nat :=
  sevenBlock! data 8321 32 4 2 176 8 v42_184

private theorem p42_176 :
    Dense.pack ((data.drop 176).take 8) 8321 32 4 2 v42_184 = v42_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_176 : Dense.pack (data.drop 176) 8321 32 4 2 0 = v42_176 :=
  Dense.suffix (start := 176) (count := 8) q42_184 p42_176

private noncomputable def v42_168 : Nat :=
  sevenBlock! data 8321 32 4 2 168 8 v42_176

private theorem p42_168 :
    Dense.pack ((data.drop 168).take 8) 8321 32 4 2 v42_176 = v42_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_168 : Dense.pack (data.drop 168) 8321 32 4 2 0 = v42_168 :=
  Dense.suffix (start := 168) (count := 8) q42_176 p42_168

private noncomputable def v42_160 : Nat :=
  sevenBlock! data 8321 32 4 2 160 8 v42_168

private theorem p42_160 :
    Dense.pack ((data.drop 160).take 8) 8321 32 4 2 v42_168 = v42_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_160 : Dense.pack (data.drop 160) 8321 32 4 2 0 = v42_160 :=
  Dense.suffix (start := 160) (count := 8) q42_168 p42_160

private noncomputable def v42_152 : Nat :=
  sevenBlock! data 8321 32 4 2 152 8 v42_160

private theorem p42_152 :
    Dense.pack ((data.drop 152).take 8) 8321 32 4 2 v42_160 = v42_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_152 : Dense.pack (data.drop 152) 8321 32 4 2 0 = v42_152 :=
  Dense.suffix (start := 152) (count := 8) q42_160 p42_152

private noncomputable def v42_144 : Nat :=
  sevenBlock! data 8321 32 4 2 144 8 v42_152

private theorem p42_144 :
    Dense.pack ((data.drop 144).take 8) 8321 32 4 2 v42_152 = v42_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_144 : Dense.pack (data.drop 144) 8321 32 4 2 0 = v42_144 :=
  Dense.suffix (start := 144) (count := 8) q42_152 p42_144

private noncomputable def v42_136 : Nat :=
  sevenBlock! data 8321 32 4 2 136 8 v42_144

private theorem p42_136 :
    Dense.pack ((data.drop 136).take 8) 8321 32 4 2 v42_144 = v42_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_136 : Dense.pack (data.drop 136) 8321 32 4 2 0 = v42_136 :=
  Dense.suffix (start := 136) (count := 8) q42_144 p42_136

private noncomputable def v42_128 : Nat :=
  sevenBlock! data 8321 32 4 2 128 8 v42_136

private theorem p42_128 :
    Dense.pack ((data.drop 128).take 8) 8321 32 4 2 v42_136 = v42_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_128 : Dense.pack (data.drop 128) 8321 32 4 2 0 = v42_128 :=
  Dense.suffix (start := 128) (count := 8) q42_136 p42_128

private noncomputable def v42_120 : Nat :=
  sevenBlock! data 8321 32 4 2 120 8 v42_128

private theorem p42_120 :
    Dense.pack ((data.drop 120).take 8) 8321 32 4 2 v42_128 = v42_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_120 : Dense.pack (data.drop 120) 8321 32 4 2 0 = v42_120 :=
  Dense.suffix (start := 120) (count := 8) q42_128 p42_120

private noncomputable def v42_112 : Nat :=
  sevenBlock! data 8321 32 4 2 112 8 v42_120

private theorem p42_112 :
    Dense.pack ((data.drop 112).take 8) 8321 32 4 2 v42_120 = v42_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_112 : Dense.pack (data.drop 112) 8321 32 4 2 0 = v42_112 :=
  Dense.suffix (start := 112) (count := 8) q42_120 p42_112

private noncomputable def v42_104 : Nat :=
  sevenBlock! data 8321 32 4 2 104 8 v42_112

private theorem p42_104 :
    Dense.pack ((data.drop 104).take 8) 8321 32 4 2 v42_112 = v42_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_104 : Dense.pack (data.drop 104) 8321 32 4 2 0 = v42_104 :=
  Dense.suffix (start := 104) (count := 8) q42_112 p42_104

private noncomputable def v42_96 : Nat :=
  sevenBlock! data 8321 32 4 2 96 8 v42_104

private theorem p42_96 :
    Dense.pack ((data.drop 96).take 8) 8321 32 4 2 v42_104 = v42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_96 : Dense.pack (data.drop 96) 8321 32 4 2 0 = v42_96 :=
  Dense.suffix (start := 96) (count := 8) q42_104 p42_96

private noncomputable def v42_88 : Nat :=
  sevenBlock! data 8321 32 4 2 88 8 v42_96

private theorem p42_88 :
    Dense.pack ((data.drop 88).take 8) 8321 32 4 2 v42_96 = v42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_88 : Dense.pack (data.drop 88) 8321 32 4 2 0 = v42_88 :=
  Dense.suffix (start := 88) (count := 8) q42_96 p42_88

private noncomputable def v42_80 : Nat :=
  sevenBlock! data 8321 32 4 2 80 8 v42_88

private theorem p42_80 :
    Dense.pack ((data.drop 80).take 8) 8321 32 4 2 v42_88 = v42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_80 : Dense.pack (data.drop 80) 8321 32 4 2 0 = v42_80 :=
  Dense.suffix (start := 80) (count := 8) q42_88 p42_80

private noncomputable def v42_72 : Nat :=
  sevenBlock! data 8321 32 4 2 72 8 v42_80

private theorem p42_72 :
    Dense.pack ((data.drop 72).take 8) 8321 32 4 2 v42_80 = v42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_72 : Dense.pack (data.drop 72) 8321 32 4 2 0 = v42_72 :=
  Dense.suffix (start := 72) (count := 8) q42_80 p42_72

private noncomputable def v42_64 : Nat :=
  sevenBlock! data 8321 32 4 2 64 8 v42_72

private theorem p42_64 :
    Dense.pack ((data.drop 64).take 8) 8321 32 4 2 v42_72 = v42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_64 : Dense.pack (data.drop 64) 8321 32 4 2 0 = v42_64 :=
  Dense.suffix (start := 64) (count := 8) q42_72 p42_64

private noncomputable def v42_56 : Nat :=
  sevenBlock! data 8321 32 4 2 56 8 v42_64

private theorem p42_56 :
    Dense.pack ((data.drop 56).take 8) 8321 32 4 2 v42_64 = v42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_56 : Dense.pack (data.drop 56) 8321 32 4 2 0 = v42_56 :=
  Dense.suffix (start := 56) (count := 8) q42_64 p42_56

private noncomputable def v42_48 : Nat :=
  sevenBlock! data 8321 32 4 2 48 8 v42_56

private theorem p42_48 :
    Dense.pack ((data.drop 48).take 8) 8321 32 4 2 v42_56 = v42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_48 : Dense.pack (data.drop 48) 8321 32 4 2 0 = v42_48 :=
  Dense.suffix (start := 48) (count := 8) q42_56 p42_48

private noncomputable def v42_40 : Nat :=
  sevenBlock! data 8321 32 4 2 40 8 v42_48

private theorem p42_40 :
    Dense.pack ((data.drop 40).take 8) 8321 32 4 2 v42_48 = v42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_40 : Dense.pack (data.drop 40) 8321 32 4 2 0 = v42_40 :=
  Dense.suffix (start := 40) (count := 8) q42_48 p42_40

private noncomputable def v42_32 : Nat :=
  sevenBlock! data 8321 32 4 2 32 8 v42_40

private theorem p42_32 :
    Dense.pack ((data.drop 32).take 8) 8321 32 4 2 v42_40 = v42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_32 : Dense.pack (data.drop 32) 8321 32 4 2 0 = v42_32 :=
  Dense.suffix (start := 32) (count := 8) q42_40 p42_32

private noncomputable def v42_24 : Nat :=
  sevenBlock! data 8321 32 4 2 24 8 v42_32

private theorem p42_24 :
    Dense.pack ((data.drop 24).take 8) 8321 32 4 2 v42_32 = v42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_24 : Dense.pack (data.drop 24) 8321 32 4 2 0 = v42_24 :=
  Dense.suffix (start := 24) (count := 8) q42_32 p42_24

private noncomputable def v42_16 : Nat :=
  sevenBlock! data 8321 32 4 2 16 8 v42_24

private theorem p42_16 :
    Dense.pack ((data.drop 16).take 8) 8321 32 4 2 v42_24 = v42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_16 : Dense.pack (data.drop 16) 8321 32 4 2 0 = v42_16 :=
  Dense.suffix (start := 16) (count := 8) q42_24 p42_16

private noncomputable def v42_8 : Nat :=
  sevenBlock! data 8321 32 4 2 8 8 v42_16

private theorem p42_8 :
    Dense.pack ((data.drop 8).take 8) 8321 32 4 2 v42_16 = v42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_8 : Dense.pack (data.drop 8) 8321 32 4 2 0 = v42_8 :=
  Dense.suffix (start := 8) (count := 8) q42_16 p42_8

private theorem p42_0 : Dense.pack (data.take 8) 8321 32 4 2 v42_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed42 : Dense.widePack data 8321 32 4 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q42_8 p42_0

private noncomputable def v43_184 : Nat :=
  sevenBlock! data 8321 36 4 3 184 3 0

private theorem q43_184 : Dense.pack (data.drop 184) 8321 36 4 3 0 = v43_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v43_176 : Nat :=
  sevenBlock! data 8321 36 4 3 176 8 v43_184

private theorem p43_176 :
    Dense.pack ((data.drop 176).take 8) 8321 36 4 3 v43_184 = v43_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_176 : Dense.pack (data.drop 176) 8321 36 4 3 0 = v43_176 :=
  Dense.suffix (start := 176) (count := 8) q43_184 p43_176

private noncomputable def v43_168 : Nat :=
  sevenBlock! data 8321 36 4 3 168 8 v43_176

private theorem p43_168 :
    Dense.pack ((data.drop 168).take 8) 8321 36 4 3 v43_176 = v43_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_168 : Dense.pack (data.drop 168) 8321 36 4 3 0 = v43_168 :=
  Dense.suffix (start := 168) (count := 8) q43_176 p43_168

private noncomputable def v43_160 : Nat :=
  sevenBlock! data 8321 36 4 3 160 8 v43_168

private theorem p43_160 :
    Dense.pack ((data.drop 160).take 8) 8321 36 4 3 v43_168 = v43_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_160 : Dense.pack (data.drop 160) 8321 36 4 3 0 = v43_160 :=
  Dense.suffix (start := 160) (count := 8) q43_168 p43_160

private noncomputable def v43_152 : Nat :=
  sevenBlock! data 8321 36 4 3 152 8 v43_160

private theorem p43_152 :
    Dense.pack ((data.drop 152).take 8) 8321 36 4 3 v43_160 = v43_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_152 : Dense.pack (data.drop 152) 8321 36 4 3 0 = v43_152 :=
  Dense.suffix (start := 152) (count := 8) q43_160 p43_152

private noncomputable def v43_144 : Nat :=
  sevenBlock! data 8321 36 4 3 144 8 v43_152

private theorem p43_144 :
    Dense.pack ((data.drop 144).take 8) 8321 36 4 3 v43_152 = v43_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_144 : Dense.pack (data.drop 144) 8321 36 4 3 0 = v43_144 :=
  Dense.suffix (start := 144) (count := 8) q43_152 p43_144

private noncomputable def v43_136 : Nat :=
  sevenBlock! data 8321 36 4 3 136 8 v43_144

private theorem p43_136 :
    Dense.pack ((data.drop 136).take 8) 8321 36 4 3 v43_144 = v43_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_136 : Dense.pack (data.drop 136) 8321 36 4 3 0 = v43_136 :=
  Dense.suffix (start := 136) (count := 8) q43_144 p43_136

private noncomputable def v43_128 : Nat :=
  sevenBlock! data 8321 36 4 3 128 8 v43_136

private theorem p43_128 :
    Dense.pack ((data.drop 128).take 8) 8321 36 4 3 v43_136 = v43_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_128 : Dense.pack (data.drop 128) 8321 36 4 3 0 = v43_128 :=
  Dense.suffix (start := 128) (count := 8) q43_136 p43_128

private noncomputable def v43_120 : Nat :=
  sevenBlock! data 8321 36 4 3 120 8 v43_128

private theorem p43_120 :
    Dense.pack ((data.drop 120).take 8) 8321 36 4 3 v43_128 = v43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_120 : Dense.pack (data.drop 120) 8321 36 4 3 0 = v43_120 :=
  Dense.suffix (start := 120) (count := 8) q43_128 p43_120

private noncomputable def v43_112 : Nat :=
  sevenBlock! data 8321 36 4 3 112 8 v43_120

private theorem p43_112 :
    Dense.pack ((data.drop 112).take 8) 8321 36 4 3 v43_120 = v43_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_112 : Dense.pack (data.drop 112) 8321 36 4 3 0 = v43_112 :=
  Dense.suffix (start := 112) (count := 8) q43_120 p43_112

private noncomputable def v43_104 : Nat :=
  sevenBlock! data 8321 36 4 3 104 8 v43_112

private theorem p43_104 :
    Dense.pack ((data.drop 104).take 8) 8321 36 4 3 v43_112 = v43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_104 : Dense.pack (data.drop 104) 8321 36 4 3 0 = v43_104 :=
  Dense.suffix (start := 104) (count := 8) q43_112 p43_104

private noncomputable def v43_96 : Nat :=
  sevenBlock! data 8321 36 4 3 96 8 v43_104

private theorem p43_96 :
    Dense.pack ((data.drop 96).take 8) 8321 36 4 3 v43_104 = v43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_96 : Dense.pack (data.drop 96) 8321 36 4 3 0 = v43_96 :=
  Dense.suffix (start := 96) (count := 8) q43_104 p43_96

private noncomputable def v43_88 : Nat :=
  sevenBlock! data 8321 36 4 3 88 8 v43_96

private theorem p43_88 :
    Dense.pack ((data.drop 88).take 8) 8321 36 4 3 v43_96 = v43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_88 : Dense.pack (data.drop 88) 8321 36 4 3 0 = v43_88 :=
  Dense.suffix (start := 88) (count := 8) q43_96 p43_88

private noncomputable def v43_80 : Nat :=
  sevenBlock! data 8321 36 4 3 80 8 v43_88

private theorem p43_80 :
    Dense.pack ((data.drop 80).take 8) 8321 36 4 3 v43_88 = v43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_80 : Dense.pack (data.drop 80) 8321 36 4 3 0 = v43_80 :=
  Dense.suffix (start := 80) (count := 8) q43_88 p43_80

private noncomputable def v43_72 : Nat :=
  sevenBlock! data 8321 36 4 3 72 8 v43_80

private theorem p43_72 :
    Dense.pack ((data.drop 72).take 8) 8321 36 4 3 v43_80 = v43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_72 : Dense.pack (data.drop 72) 8321 36 4 3 0 = v43_72 :=
  Dense.suffix (start := 72) (count := 8) q43_80 p43_72

private noncomputable def v43_64 : Nat :=
  sevenBlock! data 8321 36 4 3 64 8 v43_72

private theorem p43_64 :
    Dense.pack ((data.drop 64).take 8) 8321 36 4 3 v43_72 = v43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_64 : Dense.pack (data.drop 64) 8321 36 4 3 0 = v43_64 :=
  Dense.suffix (start := 64) (count := 8) q43_72 p43_64

private noncomputable def v43_56 : Nat :=
  sevenBlock! data 8321 36 4 3 56 8 v43_64

private theorem p43_56 :
    Dense.pack ((data.drop 56).take 8) 8321 36 4 3 v43_64 = v43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_56 : Dense.pack (data.drop 56) 8321 36 4 3 0 = v43_56 :=
  Dense.suffix (start := 56) (count := 8) q43_64 p43_56

private noncomputable def v43_48 : Nat :=
  sevenBlock! data 8321 36 4 3 48 8 v43_56

private theorem p43_48 :
    Dense.pack ((data.drop 48).take 8) 8321 36 4 3 v43_56 = v43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_48 : Dense.pack (data.drop 48) 8321 36 4 3 0 = v43_48 :=
  Dense.suffix (start := 48) (count := 8) q43_56 p43_48

private noncomputable def v43_40 : Nat :=
  sevenBlock! data 8321 36 4 3 40 8 v43_48

private theorem p43_40 :
    Dense.pack ((data.drop 40).take 8) 8321 36 4 3 v43_48 = v43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_40 : Dense.pack (data.drop 40) 8321 36 4 3 0 = v43_40 :=
  Dense.suffix (start := 40) (count := 8) q43_48 p43_40

private noncomputable def v43_32 : Nat :=
  sevenBlock! data 8321 36 4 3 32 8 v43_40

private theorem p43_32 :
    Dense.pack ((data.drop 32).take 8) 8321 36 4 3 v43_40 = v43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_32 : Dense.pack (data.drop 32) 8321 36 4 3 0 = v43_32 :=
  Dense.suffix (start := 32) (count := 8) q43_40 p43_32

private noncomputable def v43_24 : Nat :=
  sevenBlock! data 8321 36 4 3 24 8 v43_32

private theorem p43_24 :
    Dense.pack ((data.drop 24).take 8) 8321 36 4 3 v43_32 = v43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_24 : Dense.pack (data.drop 24) 8321 36 4 3 0 = v43_24 :=
  Dense.suffix (start := 24) (count := 8) q43_32 p43_24

private noncomputable def v43_16 : Nat :=
  sevenBlock! data 8321 36 4 3 16 8 v43_24

private theorem p43_16 :
    Dense.pack ((data.drop 16).take 8) 8321 36 4 3 v43_24 = v43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_16 : Dense.pack (data.drop 16) 8321 36 4 3 0 = v43_16 :=
  Dense.suffix (start := 16) (count := 8) q43_24 p43_16

private noncomputable def v43_8 : Nat :=
  sevenBlock! data 8321 36 4 3 8 8 v43_16

private theorem p43_8 :
    Dense.pack ((data.drop 8).take 8) 8321 36 4 3 v43_16 = v43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_8 : Dense.pack (data.drop 8) 8321 36 4 3 0 = v43_8 :=
  Dense.suffix (start := 8) (count := 8) q43_16 p43_8

private theorem p43_0 : Dense.pack (data.take 8) 8321 36 4 3 v43_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed43 : Dense.widePack data 8321 36 4 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q43_8 p43_0

private noncomputable def v44_184 : Nat :=
  sevenBlock! data 8321 45 4 4 184 3 0

private theorem q44_184 : Dense.pack (data.drop 184) 8321 45 4 4 0 = v44_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v44_176 : Nat :=
  sevenBlock! data 8321 45 4 4 176 8 v44_184

private theorem p44_176 :
    Dense.pack ((data.drop 176).take 8) 8321 45 4 4 v44_184 = v44_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_176 : Dense.pack (data.drop 176) 8321 45 4 4 0 = v44_176 :=
  Dense.suffix (start := 176) (count := 8) q44_184 p44_176

private noncomputable def v44_168 : Nat :=
  sevenBlock! data 8321 45 4 4 168 8 v44_176

private theorem p44_168 :
    Dense.pack ((data.drop 168).take 8) 8321 45 4 4 v44_176 = v44_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_168 : Dense.pack (data.drop 168) 8321 45 4 4 0 = v44_168 :=
  Dense.suffix (start := 168) (count := 8) q44_176 p44_168

private noncomputable def v44_160 : Nat :=
  sevenBlock! data 8321 45 4 4 160 8 v44_168

private theorem p44_160 :
    Dense.pack ((data.drop 160).take 8) 8321 45 4 4 v44_168 = v44_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_160 : Dense.pack (data.drop 160) 8321 45 4 4 0 = v44_160 :=
  Dense.suffix (start := 160) (count := 8) q44_168 p44_160

private noncomputable def v44_152 : Nat :=
  sevenBlock! data 8321 45 4 4 152 8 v44_160

private theorem p44_152 :
    Dense.pack ((data.drop 152).take 8) 8321 45 4 4 v44_160 = v44_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_152 : Dense.pack (data.drop 152) 8321 45 4 4 0 = v44_152 :=
  Dense.suffix (start := 152) (count := 8) q44_160 p44_152

private noncomputable def v44_144 : Nat :=
  sevenBlock! data 8321 45 4 4 144 8 v44_152

private theorem p44_144 :
    Dense.pack ((data.drop 144).take 8) 8321 45 4 4 v44_152 = v44_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_144 : Dense.pack (data.drop 144) 8321 45 4 4 0 = v44_144 :=
  Dense.suffix (start := 144) (count := 8) q44_152 p44_144

private noncomputable def v44_136 : Nat :=
  sevenBlock! data 8321 45 4 4 136 8 v44_144

private theorem p44_136 :
    Dense.pack ((data.drop 136).take 8) 8321 45 4 4 v44_144 = v44_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_136 : Dense.pack (data.drop 136) 8321 45 4 4 0 = v44_136 :=
  Dense.suffix (start := 136) (count := 8) q44_144 p44_136

private noncomputable def v44_128 : Nat :=
  sevenBlock! data 8321 45 4 4 128 8 v44_136

private theorem p44_128 :
    Dense.pack ((data.drop 128).take 8) 8321 45 4 4 v44_136 = v44_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_128 : Dense.pack (data.drop 128) 8321 45 4 4 0 = v44_128 :=
  Dense.suffix (start := 128) (count := 8) q44_136 p44_128

private noncomputable def v44_120 : Nat :=
  sevenBlock! data 8321 45 4 4 120 8 v44_128

private theorem p44_120 :
    Dense.pack ((data.drop 120).take 8) 8321 45 4 4 v44_128 = v44_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_120 : Dense.pack (data.drop 120) 8321 45 4 4 0 = v44_120 :=
  Dense.suffix (start := 120) (count := 8) q44_128 p44_120

private noncomputable def v44_112 : Nat :=
  sevenBlock! data 8321 45 4 4 112 8 v44_120

private theorem p44_112 :
    Dense.pack ((data.drop 112).take 8) 8321 45 4 4 v44_120 = v44_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_112 : Dense.pack (data.drop 112) 8321 45 4 4 0 = v44_112 :=
  Dense.suffix (start := 112) (count := 8) q44_120 p44_112

private noncomputable def v44_104 : Nat :=
  sevenBlock! data 8321 45 4 4 104 8 v44_112

private theorem p44_104 :
    Dense.pack ((data.drop 104).take 8) 8321 45 4 4 v44_112 = v44_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_104 : Dense.pack (data.drop 104) 8321 45 4 4 0 = v44_104 :=
  Dense.suffix (start := 104) (count := 8) q44_112 p44_104

private noncomputable def v44_96 : Nat :=
  sevenBlock! data 8321 45 4 4 96 8 v44_104

private theorem p44_96 :
    Dense.pack ((data.drop 96).take 8) 8321 45 4 4 v44_104 = v44_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_96 : Dense.pack (data.drop 96) 8321 45 4 4 0 = v44_96 :=
  Dense.suffix (start := 96) (count := 8) q44_104 p44_96

private noncomputable def v44_88 : Nat :=
  sevenBlock! data 8321 45 4 4 88 8 v44_96

private theorem p44_88 :
    Dense.pack ((data.drop 88).take 8) 8321 45 4 4 v44_96 = v44_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_88 : Dense.pack (data.drop 88) 8321 45 4 4 0 = v44_88 :=
  Dense.suffix (start := 88) (count := 8) q44_96 p44_88

private noncomputable def v44_80 : Nat :=
  sevenBlock! data 8321 45 4 4 80 8 v44_88

private theorem p44_80 :
    Dense.pack ((data.drop 80).take 8) 8321 45 4 4 v44_88 = v44_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_80 : Dense.pack (data.drop 80) 8321 45 4 4 0 = v44_80 :=
  Dense.suffix (start := 80) (count := 8) q44_88 p44_80

private noncomputable def v44_72 : Nat :=
  sevenBlock! data 8321 45 4 4 72 8 v44_80

private theorem p44_72 :
    Dense.pack ((data.drop 72).take 8) 8321 45 4 4 v44_80 = v44_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_72 : Dense.pack (data.drop 72) 8321 45 4 4 0 = v44_72 :=
  Dense.suffix (start := 72) (count := 8) q44_80 p44_72

private noncomputable def v44_64 : Nat :=
  sevenBlock! data 8321 45 4 4 64 8 v44_72

private theorem p44_64 :
    Dense.pack ((data.drop 64).take 8) 8321 45 4 4 v44_72 = v44_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_64 : Dense.pack (data.drop 64) 8321 45 4 4 0 = v44_64 :=
  Dense.suffix (start := 64) (count := 8) q44_72 p44_64

private noncomputable def v44_56 : Nat :=
  sevenBlock! data 8321 45 4 4 56 8 v44_64

private theorem p44_56 :
    Dense.pack ((data.drop 56).take 8) 8321 45 4 4 v44_64 = v44_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_56 : Dense.pack (data.drop 56) 8321 45 4 4 0 = v44_56 :=
  Dense.suffix (start := 56) (count := 8) q44_64 p44_56

private noncomputable def v44_48 : Nat :=
  sevenBlock! data 8321 45 4 4 48 8 v44_56

private theorem p44_48 :
    Dense.pack ((data.drop 48).take 8) 8321 45 4 4 v44_56 = v44_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_48 : Dense.pack (data.drop 48) 8321 45 4 4 0 = v44_48 :=
  Dense.suffix (start := 48) (count := 8) q44_56 p44_48

private noncomputable def v44_40 : Nat :=
  sevenBlock! data 8321 45 4 4 40 8 v44_48

private theorem p44_40 :
    Dense.pack ((data.drop 40).take 8) 8321 45 4 4 v44_48 = v44_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_40 : Dense.pack (data.drop 40) 8321 45 4 4 0 = v44_40 :=
  Dense.suffix (start := 40) (count := 8) q44_48 p44_40

private noncomputable def v44_32 : Nat :=
  sevenBlock! data 8321 45 4 4 32 8 v44_40

private theorem p44_32 :
    Dense.pack ((data.drop 32).take 8) 8321 45 4 4 v44_40 = v44_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_32 : Dense.pack (data.drop 32) 8321 45 4 4 0 = v44_32 :=
  Dense.suffix (start := 32) (count := 8) q44_40 p44_32

private noncomputable def v44_24 : Nat :=
  sevenBlock! data 8321 45 4 4 24 8 v44_32

private theorem p44_24 :
    Dense.pack ((data.drop 24).take 8) 8321 45 4 4 v44_32 = v44_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_24 : Dense.pack (data.drop 24) 8321 45 4 4 0 = v44_24 :=
  Dense.suffix (start := 24) (count := 8) q44_32 p44_24

private noncomputable def v44_16 : Nat :=
  sevenBlock! data 8321 45 4 4 16 8 v44_24

private theorem p44_16 :
    Dense.pack ((data.drop 16).take 8) 8321 45 4 4 v44_24 = v44_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_16 : Dense.pack (data.drop 16) 8321 45 4 4 0 = v44_16 :=
  Dense.suffix (start := 16) (count := 8) q44_24 p44_16

private noncomputable def v44_8 : Nat :=
  sevenBlock! data 8321 45 4 4 8 8 v44_16

private theorem p44_8 :
    Dense.pack ((data.drop 8).take 8) 8321 45 4 4 v44_16 = v44_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q44_8 : Dense.pack (data.drop 8) 8321 45 4 4 0 = v44_8 :=
  Dense.suffix (start := 8) (count := 8) q44_16 p44_8

private theorem p44_0 : Dense.pack (data.take 8) 8321 45 4 4 v44_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed44 : Dense.widePack data 8321 45 4 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q44_8 p44_0

end Erdos699.Peaks.Nine.P186
