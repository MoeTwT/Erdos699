module

public import Erdos699.NinePoly186Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Packed Taylor conditions for first coordinate 0
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.P186

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

open Erdos699.Seven.Jet

private noncomputable def v00_184 : Nat :=
  sevenBlock! data 8321 32 0 0 184 3 0

private theorem q00_184 : Dense.pack (data.drop 184) 8321 32 0 0 0 = v00_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v00_176 : Nat :=
  sevenBlock! data 8321 32 0 0 176 8 v00_184

private theorem p00_176 :
    Dense.pack ((data.drop 176).take 8) 8321 32 0 0 v00_184 = v00_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_176 : Dense.pack (data.drop 176) 8321 32 0 0 0 = v00_176 :=
  Dense.suffix (start := 176) (count := 8) q00_184 p00_176

private noncomputable def v00_168 : Nat :=
  sevenBlock! data 8321 32 0 0 168 8 v00_176

private theorem p00_168 :
    Dense.pack ((data.drop 168).take 8) 8321 32 0 0 v00_176 = v00_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_168 : Dense.pack (data.drop 168) 8321 32 0 0 0 = v00_168 :=
  Dense.suffix (start := 168) (count := 8) q00_176 p00_168

private noncomputable def v00_160 : Nat :=
  sevenBlock! data 8321 32 0 0 160 8 v00_168

private theorem p00_160 :
    Dense.pack ((data.drop 160).take 8) 8321 32 0 0 v00_168 = v00_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_160 : Dense.pack (data.drop 160) 8321 32 0 0 0 = v00_160 :=
  Dense.suffix (start := 160) (count := 8) q00_168 p00_160

private noncomputable def v00_152 : Nat :=
  sevenBlock! data 8321 32 0 0 152 8 v00_160

private theorem p00_152 :
    Dense.pack ((data.drop 152).take 8) 8321 32 0 0 v00_160 = v00_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_152 : Dense.pack (data.drop 152) 8321 32 0 0 0 = v00_152 :=
  Dense.suffix (start := 152) (count := 8) q00_160 p00_152

private noncomputable def v00_144 : Nat :=
  sevenBlock! data 8321 32 0 0 144 8 v00_152

private theorem p00_144 :
    Dense.pack ((data.drop 144).take 8) 8321 32 0 0 v00_152 = v00_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_144 : Dense.pack (data.drop 144) 8321 32 0 0 0 = v00_144 :=
  Dense.suffix (start := 144) (count := 8) q00_152 p00_144

private noncomputable def v00_136 : Nat :=
  sevenBlock! data 8321 32 0 0 136 8 v00_144

private theorem p00_136 :
    Dense.pack ((data.drop 136).take 8) 8321 32 0 0 v00_144 = v00_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_136 : Dense.pack (data.drop 136) 8321 32 0 0 0 = v00_136 :=
  Dense.suffix (start := 136) (count := 8) q00_144 p00_136

private noncomputable def v00_128 : Nat :=
  sevenBlock! data 8321 32 0 0 128 8 v00_136

private theorem p00_128 :
    Dense.pack ((data.drop 128).take 8) 8321 32 0 0 v00_136 = v00_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_128 : Dense.pack (data.drop 128) 8321 32 0 0 0 = v00_128 :=
  Dense.suffix (start := 128) (count := 8) q00_136 p00_128

private noncomputable def v00_120 : Nat :=
  sevenBlock! data 8321 32 0 0 120 8 v00_128

private theorem p00_120 :
    Dense.pack ((data.drop 120).take 8) 8321 32 0 0 v00_128 = v00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_120 : Dense.pack (data.drop 120) 8321 32 0 0 0 = v00_120 :=
  Dense.suffix (start := 120) (count := 8) q00_128 p00_120

private noncomputable def v00_112 : Nat :=
  sevenBlock! data 8321 32 0 0 112 8 v00_120

private theorem p00_112 :
    Dense.pack ((data.drop 112).take 8) 8321 32 0 0 v00_120 = v00_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_112 : Dense.pack (data.drop 112) 8321 32 0 0 0 = v00_112 :=
  Dense.suffix (start := 112) (count := 8) q00_120 p00_112

private noncomputable def v00_104 : Nat :=
  sevenBlock! data 8321 32 0 0 104 8 v00_112

private theorem p00_104 :
    Dense.pack ((data.drop 104).take 8) 8321 32 0 0 v00_112 = v00_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_104 : Dense.pack (data.drop 104) 8321 32 0 0 0 = v00_104 :=
  Dense.suffix (start := 104) (count := 8) q00_112 p00_104

private noncomputable def v00_96 : Nat :=
  sevenBlock! data 8321 32 0 0 96 8 v00_104

private theorem p00_96 :
    Dense.pack ((data.drop 96).take 8) 8321 32 0 0 v00_104 = v00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_96 : Dense.pack (data.drop 96) 8321 32 0 0 0 = v00_96 :=
  Dense.suffix (start := 96) (count := 8) q00_104 p00_96

private noncomputable def v00_88 : Nat :=
  sevenBlock! data 8321 32 0 0 88 8 v00_96

private theorem p00_88 :
    Dense.pack ((data.drop 88).take 8) 8321 32 0 0 v00_96 = v00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_88 : Dense.pack (data.drop 88) 8321 32 0 0 0 = v00_88 :=
  Dense.suffix (start := 88) (count := 8) q00_96 p00_88

private noncomputable def v00_80 : Nat :=
  sevenBlock! data 8321 32 0 0 80 8 v00_88

private theorem p00_80 :
    Dense.pack ((data.drop 80).take 8) 8321 32 0 0 v00_88 = v00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_80 : Dense.pack (data.drop 80) 8321 32 0 0 0 = v00_80 :=
  Dense.suffix (start := 80) (count := 8) q00_88 p00_80

private noncomputable def v00_72 : Nat :=
  sevenBlock! data 8321 32 0 0 72 8 v00_80

private theorem p00_72 :
    Dense.pack ((data.drop 72).take 8) 8321 32 0 0 v00_80 = v00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_72 : Dense.pack (data.drop 72) 8321 32 0 0 0 = v00_72 :=
  Dense.suffix (start := 72) (count := 8) q00_80 p00_72

private noncomputable def v00_64 : Nat :=
  sevenBlock! data 8321 32 0 0 64 8 v00_72

private theorem p00_64 :
    Dense.pack ((data.drop 64).take 8) 8321 32 0 0 v00_72 = v00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_64 : Dense.pack (data.drop 64) 8321 32 0 0 0 = v00_64 :=
  Dense.suffix (start := 64) (count := 8) q00_72 p00_64

private noncomputable def v00_56 : Nat :=
  sevenBlock! data 8321 32 0 0 56 8 v00_64

private theorem p00_56 :
    Dense.pack ((data.drop 56).take 8) 8321 32 0 0 v00_64 = v00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_56 : Dense.pack (data.drop 56) 8321 32 0 0 0 = v00_56 :=
  Dense.suffix (start := 56) (count := 8) q00_64 p00_56

private noncomputable def v00_48 : Nat :=
  sevenBlock! data 8321 32 0 0 48 8 v00_56

private theorem p00_48 :
    Dense.pack ((data.drop 48).take 8) 8321 32 0 0 v00_56 = v00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_48 : Dense.pack (data.drop 48) 8321 32 0 0 0 = v00_48 :=
  Dense.suffix (start := 48) (count := 8) q00_56 p00_48

private noncomputable def v00_40 : Nat :=
  sevenBlock! data 8321 32 0 0 40 8 v00_48

private theorem p00_40 :
    Dense.pack ((data.drop 40).take 8) 8321 32 0 0 v00_48 = v00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_40 : Dense.pack (data.drop 40) 8321 32 0 0 0 = v00_40 :=
  Dense.suffix (start := 40) (count := 8) q00_48 p00_40

private noncomputable def v00_32 : Nat :=
  sevenBlock! data 8321 32 0 0 32 8 v00_40

private theorem p00_32 :
    Dense.pack ((data.drop 32).take 8) 8321 32 0 0 v00_40 = v00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_32 : Dense.pack (data.drop 32) 8321 32 0 0 0 = v00_32 :=
  Dense.suffix (start := 32) (count := 8) q00_40 p00_32

private noncomputable def v00_24 : Nat :=
  sevenBlock! data 8321 32 0 0 24 8 v00_32

private theorem p00_24 :
    Dense.pack ((data.drop 24).take 8) 8321 32 0 0 v00_32 = v00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_24 : Dense.pack (data.drop 24) 8321 32 0 0 0 = v00_24 :=
  Dense.suffix (start := 24) (count := 8) q00_32 p00_24

private noncomputable def v00_16 : Nat :=
  sevenBlock! data 8321 32 0 0 16 8 v00_24

private theorem p00_16 :
    Dense.pack ((data.drop 16).take 8) 8321 32 0 0 v00_24 = v00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_16 : Dense.pack (data.drop 16) 8321 32 0 0 0 = v00_16 :=
  Dense.suffix (start := 16) (count := 8) q00_24 p00_16

private noncomputable def v00_8 : Nat :=
  sevenBlock! data 8321 32 0 0 8 8 v00_16

private theorem p00_8 :
    Dense.pack ((data.drop 8).take 8) 8321 32 0 0 v00_16 = v00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_8 : Dense.pack (data.drop 8) 8321 32 0 0 0 = v00_8 :=
  Dense.suffix (start := 8) (count := 8) q00_16 p00_8

private theorem p00_0 : Dense.pack (data.take 8) 8321 32 0 0 v00_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed00 : Dense.widePack data 8321 32 0 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q00_8 p00_0

private noncomputable def v01_184 : Nat :=
  sevenBlock! data 8321 27 0 1 184 3 0

private theorem q01_184 : Dense.pack (data.drop 184) 8321 27 0 1 0 = v01_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v01_176 : Nat :=
  sevenBlock! data 8321 27 0 1 176 8 v01_184

private theorem p01_176 :
    Dense.pack ((data.drop 176).take 8) 8321 27 0 1 v01_184 = v01_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_176 : Dense.pack (data.drop 176) 8321 27 0 1 0 = v01_176 :=
  Dense.suffix (start := 176) (count := 8) q01_184 p01_176

private noncomputable def v01_168 : Nat :=
  sevenBlock! data 8321 27 0 1 168 8 v01_176

private theorem p01_168 :
    Dense.pack ((data.drop 168).take 8) 8321 27 0 1 v01_176 = v01_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_168 : Dense.pack (data.drop 168) 8321 27 0 1 0 = v01_168 :=
  Dense.suffix (start := 168) (count := 8) q01_176 p01_168

private noncomputable def v01_160 : Nat :=
  sevenBlock! data 8321 27 0 1 160 8 v01_168

private theorem p01_160 :
    Dense.pack ((data.drop 160).take 8) 8321 27 0 1 v01_168 = v01_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_160 : Dense.pack (data.drop 160) 8321 27 0 1 0 = v01_160 :=
  Dense.suffix (start := 160) (count := 8) q01_168 p01_160

private noncomputable def v01_152 : Nat :=
  sevenBlock! data 8321 27 0 1 152 8 v01_160

private theorem p01_152 :
    Dense.pack ((data.drop 152).take 8) 8321 27 0 1 v01_160 = v01_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_152 : Dense.pack (data.drop 152) 8321 27 0 1 0 = v01_152 :=
  Dense.suffix (start := 152) (count := 8) q01_160 p01_152

private noncomputable def v01_144 : Nat :=
  sevenBlock! data 8321 27 0 1 144 8 v01_152

private theorem p01_144 :
    Dense.pack ((data.drop 144).take 8) 8321 27 0 1 v01_152 = v01_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_144 : Dense.pack (data.drop 144) 8321 27 0 1 0 = v01_144 :=
  Dense.suffix (start := 144) (count := 8) q01_152 p01_144

private noncomputable def v01_136 : Nat :=
  sevenBlock! data 8321 27 0 1 136 8 v01_144

private theorem p01_136 :
    Dense.pack ((data.drop 136).take 8) 8321 27 0 1 v01_144 = v01_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_136 : Dense.pack (data.drop 136) 8321 27 0 1 0 = v01_136 :=
  Dense.suffix (start := 136) (count := 8) q01_144 p01_136

private noncomputable def v01_128 : Nat :=
  sevenBlock! data 8321 27 0 1 128 8 v01_136

private theorem p01_128 :
    Dense.pack ((data.drop 128).take 8) 8321 27 0 1 v01_136 = v01_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_128 : Dense.pack (data.drop 128) 8321 27 0 1 0 = v01_128 :=
  Dense.suffix (start := 128) (count := 8) q01_136 p01_128

private noncomputable def v01_120 : Nat :=
  sevenBlock! data 8321 27 0 1 120 8 v01_128

private theorem p01_120 :
    Dense.pack ((data.drop 120).take 8) 8321 27 0 1 v01_128 = v01_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_120 : Dense.pack (data.drop 120) 8321 27 0 1 0 = v01_120 :=
  Dense.suffix (start := 120) (count := 8) q01_128 p01_120

private noncomputable def v01_112 : Nat :=
  sevenBlock! data 8321 27 0 1 112 8 v01_120

private theorem p01_112 :
    Dense.pack ((data.drop 112).take 8) 8321 27 0 1 v01_120 = v01_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_112 : Dense.pack (data.drop 112) 8321 27 0 1 0 = v01_112 :=
  Dense.suffix (start := 112) (count := 8) q01_120 p01_112

private noncomputable def v01_104 : Nat :=
  sevenBlock! data 8321 27 0 1 104 8 v01_112

private theorem p01_104 :
    Dense.pack ((data.drop 104).take 8) 8321 27 0 1 v01_112 = v01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_104 : Dense.pack (data.drop 104) 8321 27 0 1 0 = v01_104 :=
  Dense.suffix (start := 104) (count := 8) q01_112 p01_104

private noncomputable def v01_96 : Nat :=
  sevenBlock! data 8321 27 0 1 96 8 v01_104

private theorem p01_96 :
    Dense.pack ((data.drop 96).take 8) 8321 27 0 1 v01_104 = v01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_96 : Dense.pack (data.drop 96) 8321 27 0 1 0 = v01_96 :=
  Dense.suffix (start := 96) (count := 8) q01_104 p01_96

private noncomputable def v01_88 : Nat :=
  sevenBlock! data 8321 27 0 1 88 8 v01_96

private theorem p01_88 :
    Dense.pack ((data.drop 88).take 8) 8321 27 0 1 v01_96 = v01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_88 : Dense.pack (data.drop 88) 8321 27 0 1 0 = v01_88 :=
  Dense.suffix (start := 88) (count := 8) q01_96 p01_88

private noncomputable def v01_80 : Nat :=
  sevenBlock! data 8321 27 0 1 80 8 v01_88

private theorem p01_80 :
    Dense.pack ((data.drop 80).take 8) 8321 27 0 1 v01_88 = v01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_80 : Dense.pack (data.drop 80) 8321 27 0 1 0 = v01_80 :=
  Dense.suffix (start := 80) (count := 8) q01_88 p01_80

private noncomputable def v01_72 : Nat :=
  sevenBlock! data 8321 27 0 1 72 8 v01_80

private theorem p01_72 :
    Dense.pack ((data.drop 72).take 8) 8321 27 0 1 v01_80 = v01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_72 : Dense.pack (data.drop 72) 8321 27 0 1 0 = v01_72 :=
  Dense.suffix (start := 72) (count := 8) q01_80 p01_72

private noncomputable def v01_64 : Nat :=
  sevenBlock! data 8321 27 0 1 64 8 v01_72

private theorem p01_64 :
    Dense.pack ((data.drop 64).take 8) 8321 27 0 1 v01_72 = v01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_64 : Dense.pack (data.drop 64) 8321 27 0 1 0 = v01_64 :=
  Dense.suffix (start := 64) (count := 8) q01_72 p01_64

private noncomputable def v01_56 : Nat :=
  sevenBlock! data 8321 27 0 1 56 8 v01_64

private theorem p01_56 :
    Dense.pack ((data.drop 56).take 8) 8321 27 0 1 v01_64 = v01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_56 : Dense.pack (data.drop 56) 8321 27 0 1 0 = v01_56 :=
  Dense.suffix (start := 56) (count := 8) q01_64 p01_56

private noncomputable def v01_48 : Nat :=
  sevenBlock! data 8321 27 0 1 48 8 v01_56

private theorem p01_48 :
    Dense.pack ((data.drop 48).take 8) 8321 27 0 1 v01_56 = v01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_48 : Dense.pack (data.drop 48) 8321 27 0 1 0 = v01_48 :=
  Dense.suffix (start := 48) (count := 8) q01_56 p01_48

private noncomputable def v01_40 : Nat :=
  sevenBlock! data 8321 27 0 1 40 8 v01_48

private theorem p01_40 :
    Dense.pack ((data.drop 40).take 8) 8321 27 0 1 v01_48 = v01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_40 : Dense.pack (data.drop 40) 8321 27 0 1 0 = v01_40 :=
  Dense.suffix (start := 40) (count := 8) q01_48 p01_40

private noncomputable def v01_32 : Nat :=
  sevenBlock! data 8321 27 0 1 32 8 v01_40

private theorem p01_32 :
    Dense.pack ((data.drop 32).take 8) 8321 27 0 1 v01_40 = v01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_32 : Dense.pack (data.drop 32) 8321 27 0 1 0 = v01_32 :=
  Dense.suffix (start := 32) (count := 8) q01_40 p01_32

private noncomputable def v01_24 : Nat :=
  sevenBlock! data 8321 27 0 1 24 8 v01_32

private theorem p01_24 :
    Dense.pack ((data.drop 24).take 8) 8321 27 0 1 v01_32 = v01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_24 : Dense.pack (data.drop 24) 8321 27 0 1 0 = v01_24 :=
  Dense.suffix (start := 24) (count := 8) q01_32 p01_24

private noncomputable def v01_16 : Nat :=
  sevenBlock! data 8321 27 0 1 16 8 v01_24

private theorem p01_16 :
    Dense.pack ((data.drop 16).take 8) 8321 27 0 1 v01_24 = v01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_16 : Dense.pack (data.drop 16) 8321 27 0 1 0 = v01_16 :=
  Dense.suffix (start := 16) (count := 8) q01_24 p01_16

private noncomputable def v01_8 : Nat :=
  sevenBlock! data 8321 27 0 1 8 8 v01_16

private theorem p01_8 :
    Dense.pack ((data.drop 8).take 8) 8321 27 0 1 v01_16 = v01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_8 : Dense.pack (data.drop 8) 8321 27 0 1 0 = v01_8 :=
  Dense.suffix (start := 8) (count := 8) q01_16 p01_8

private theorem p01_0 : Dense.pack (data.take 8) 8321 27 0 1 v01_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed01 : Dense.widePack data 8321 27 0 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q01_8 p01_0

private noncomputable def v02_184 : Nat :=
  sevenBlock! data 8321 19 0 2 184 3 0

private theorem q02_184 : Dense.pack (data.drop 184) 8321 19 0 2 0 = v02_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v02_176 : Nat :=
  sevenBlock! data 8321 19 0 2 176 8 v02_184

private theorem p02_176 :
    Dense.pack ((data.drop 176).take 8) 8321 19 0 2 v02_184 = v02_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_176 : Dense.pack (data.drop 176) 8321 19 0 2 0 = v02_176 :=
  Dense.suffix (start := 176) (count := 8) q02_184 p02_176

private noncomputable def v02_168 : Nat :=
  sevenBlock! data 8321 19 0 2 168 8 v02_176

private theorem p02_168 :
    Dense.pack ((data.drop 168).take 8) 8321 19 0 2 v02_176 = v02_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_168 : Dense.pack (data.drop 168) 8321 19 0 2 0 = v02_168 :=
  Dense.suffix (start := 168) (count := 8) q02_176 p02_168

private noncomputable def v02_160 : Nat :=
  sevenBlock! data 8321 19 0 2 160 8 v02_168

private theorem p02_160 :
    Dense.pack ((data.drop 160).take 8) 8321 19 0 2 v02_168 = v02_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_160 : Dense.pack (data.drop 160) 8321 19 0 2 0 = v02_160 :=
  Dense.suffix (start := 160) (count := 8) q02_168 p02_160

private noncomputable def v02_152 : Nat :=
  sevenBlock! data 8321 19 0 2 152 8 v02_160

private theorem p02_152 :
    Dense.pack ((data.drop 152).take 8) 8321 19 0 2 v02_160 = v02_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_152 : Dense.pack (data.drop 152) 8321 19 0 2 0 = v02_152 :=
  Dense.suffix (start := 152) (count := 8) q02_160 p02_152

private noncomputable def v02_144 : Nat :=
  sevenBlock! data 8321 19 0 2 144 8 v02_152

private theorem p02_144 :
    Dense.pack ((data.drop 144).take 8) 8321 19 0 2 v02_152 = v02_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_144 : Dense.pack (data.drop 144) 8321 19 0 2 0 = v02_144 :=
  Dense.suffix (start := 144) (count := 8) q02_152 p02_144

private noncomputable def v02_136 : Nat :=
  sevenBlock! data 8321 19 0 2 136 8 v02_144

private theorem p02_136 :
    Dense.pack ((data.drop 136).take 8) 8321 19 0 2 v02_144 = v02_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_136 : Dense.pack (data.drop 136) 8321 19 0 2 0 = v02_136 :=
  Dense.suffix (start := 136) (count := 8) q02_144 p02_136

private noncomputable def v02_128 : Nat :=
  sevenBlock! data 8321 19 0 2 128 8 v02_136

private theorem p02_128 :
    Dense.pack ((data.drop 128).take 8) 8321 19 0 2 v02_136 = v02_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_128 : Dense.pack (data.drop 128) 8321 19 0 2 0 = v02_128 :=
  Dense.suffix (start := 128) (count := 8) q02_136 p02_128

private noncomputable def v02_120 : Nat :=
  sevenBlock! data 8321 19 0 2 120 8 v02_128

private theorem p02_120 :
    Dense.pack ((data.drop 120).take 8) 8321 19 0 2 v02_128 = v02_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_120 : Dense.pack (data.drop 120) 8321 19 0 2 0 = v02_120 :=
  Dense.suffix (start := 120) (count := 8) q02_128 p02_120

private noncomputable def v02_112 : Nat :=
  sevenBlock! data 8321 19 0 2 112 8 v02_120

private theorem p02_112 :
    Dense.pack ((data.drop 112).take 8) 8321 19 0 2 v02_120 = v02_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_112 : Dense.pack (data.drop 112) 8321 19 0 2 0 = v02_112 :=
  Dense.suffix (start := 112) (count := 8) q02_120 p02_112

private noncomputable def v02_104 : Nat :=
  sevenBlock! data 8321 19 0 2 104 8 v02_112

private theorem p02_104 :
    Dense.pack ((data.drop 104).take 8) 8321 19 0 2 v02_112 = v02_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_104 : Dense.pack (data.drop 104) 8321 19 0 2 0 = v02_104 :=
  Dense.suffix (start := 104) (count := 8) q02_112 p02_104

private noncomputable def v02_96 : Nat :=
  sevenBlock! data 8321 19 0 2 96 8 v02_104

private theorem p02_96 :
    Dense.pack ((data.drop 96).take 8) 8321 19 0 2 v02_104 = v02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_96 : Dense.pack (data.drop 96) 8321 19 0 2 0 = v02_96 :=
  Dense.suffix (start := 96) (count := 8) q02_104 p02_96

private noncomputable def v02_88 : Nat :=
  sevenBlock! data 8321 19 0 2 88 8 v02_96

private theorem p02_88 :
    Dense.pack ((data.drop 88).take 8) 8321 19 0 2 v02_96 = v02_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_88 : Dense.pack (data.drop 88) 8321 19 0 2 0 = v02_88 :=
  Dense.suffix (start := 88) (count := 8) q02_96 p02_88

private noncomputable def v02_80 : Nat :=
  sevenBlock! data 8321 19 0 2 80 8 v02_88

private theorem p02_80 :
    Dense.pack ((data.drop 80).take 8) 8321 19 0 2 v02_88 = v02_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_80 : Dense.pack (data.drop 80) 8321 19 0 2 0 = v02_80 :=
  Dense.suffix (start := 80) (count := 8) q02_88 p02_80

private noncomputable def v02_72 : Nat :=
  sevenBlock! data 8321 19 0 2 72 8 v02_80

private theorem p02_72 :
    Dense.pack ((data.drop 72).take 8) 8321 19 0 2 v02_80 = v02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_72 : Dense.pack (data.drop 72) 8321 19 0 2 0 = v02_72 :=
  Dense.suffix (start := 72) (count := 8) q02_80 p02_72

private noncomputable def v02_64 : Nat :=
  sevenBlock! data 8321 19 0 2 64 8 v02_72

private theorem p02_64 :
    Dense.pack ((data.drop 64).take 8) 8321 19 0 2 v02_72 = v02_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_64 : Dense.pack (data.drop 64) 8321 19 0 2 0 = v02_64 :=
  Dense.suffix (start := 64) (count := 8) q02_72 p02_64

private noncomputable def v02_56 : Nat :=
  sevenBlock! data 8321 19 0 2 56 8 v02_64

private theorem p02_56 :
    Dense.pack ((data.drop 56).take 8) 8321 19 0 2 v02_64 = v02_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_56 : Dense.pack (data.drop 56) 8321 19 0 2 0 = v02_56 :=
  Dense.suffix (start := 56) (count := 8) q02_64 p02_56

private noncomputable def v02_48 : Nat :=
  sevenBlock! data 8321 19 0 2 48 8 v02_56

private theorem p02_48 :
    Dense.pack ((data.drop 48).take 8) 8321 19 0 2 v02_56 = v02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_48 : Dense.pack (data.drop 48) 8321 19 0 2 0 = v02_48 :=
  Dense.suffix (start := 48) (count := 8) q02_56 p02_48

private noncomputable def v02_40 : Nat :=
  sevenBlock! data 8321 19 0 2 40 8 v02_48

private theorem p02_40 :
    Dense.pack ((data.drop 40).take 8) 8321 19 0 2 v02_48 = v02_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_40 : Dense.pack (data.drop 40) 8321 19 0 2 0 = v02_40 :=
  Dense.suffix (start := 40) (count := 8) q02_48 p02_40

private noncomputable def v02_32 : Nat :=
  sevenBlock! data 8321 19 0 2 32 8 v02_40

private theorem p02_32 :
    Dense.pack ((data.drop 32).take 8) 8321 19 0 2 v02_40 = v02_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_32 : Dense.pack (data.drop 32) 8321 19 0 2 0 = v02_32 :=
  Dense.suffix (start := 32) (count := 8) q02_40 p02_32

private noncomputable def v02_24 : Nat :=
  sevenBlock! data 8321 19 0 2 24 8 v02_32

private theorem p02_24 :
    Dense.pack ((data.drop 24).take 8) 8321 19 0 2 v02_32 = v02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_24 : Dense.pack (data.drop 24) 8321 19 0 2 0 = v02_24 :=
  Dense.suffix (start := 24) (count := 8) q02_32 p02_24

private noncomputable def v02_16 : Nat :=
  sevenBlock! data 8321 19 0 2 16 8 v02_24

private theorem p02_16 :
    Dense.pack ((data.drop 16).take 8) 8321 19 0 2 v02_24 = v02_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_16 : Dense.pack (data.drop 16) 8321 19 0 2 0 = v02_16 :=
  Dense.suffix (start := 16) (count := 8) q02_24 p02_16

private noncomputable def v02_8 : Nat :=
  sevenBlock! data 8321 19 0 2 8 8 v02_16

private theorem p02_8 :
    Dense.pack ((data.drop 8).take 8) 8321 19 0 2 v02_16 = v02_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_8 : Dense.pack (data.drop 8) 8321 19 0 2 0 = v02_8 :=
  Dense.suffix (start := 8) (count := 8) q02_16 p02_8

private theorem p02_0 : Dense.pack (data.take 8) 8321 19 0 2 v02_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed02 : Dense.widePack data 8321 19 0 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q02_8 p02_0

private noncomputable def v03_184 : Nat :=
  sevenBlock! data 8321 14 0 3 184 3 0

private theorem q03_184 : Dense.pack (data.drop 184) 8321 14 0 3 0 = v03_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v03_176 : Nat :=
  sevenBlock! data 8321 14 0 3 176 8 v03_184

private theorem p03_176 :
    Dense.pack ((data.drop 176).take 8) 8321 14 0 3 v03_184 = v03_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_176 : Dense.pack (data.drop 176) 8321 14 0 3 0 = v03_176 :=
  Dense.suffix (start := 176) (count := 8) q03_184 p03_176

private noncomputable def v03_168 : Nat :=
  sevenBlock! data 8321 14 0 3 168 8 v03_176

private theorem p03_168 :
    Dense.pack ((data.drop 168).take 8) 8321 14 0 3 v03_176 = v03_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_168 : Dense.pack (data.drop 168) 8321 14 0 3 0 = v03_168 :=
  Dense.suffix (start := 168) (count := 8) q03_176 p03_168

private noncomputable def v03_160 : Nat :=
  sevenBlock! data 8321 14 0 3 160 8 v03_168

private theorem p03_160 :
    Dense.pack ((data.drop 160).take 8) 8321 14 0 3 v03_168 = v03_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_160 : Dense.pack (data.drop 160) 8321 14 0 3 0 = v03_160 :=
  Dense.suffix (start := 160) (count := 8) q03_168 p03_160

private noncomputable def v03_152 : Nat :=
  sevenBlock! data 8321 14 0 3 152 8 v03_160

private theorem p03_152 :
    Dense.pack ((data.drop 152).take 8) 8321 14 0 3 v03_160 = v03_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_152 : Dense.pack (data.drop 152) 8321 14 0 3 0 = v03_152 :=
  Dense.suffix (start := 152) (count := 8) q03_160 p03_152

private noncomputable def v03_144 : Nat :=
  sevenBlock! data 8321 14 0 3 144 8 v03_152

private theorem p03_144 :
    Dense.pack ((data.drop 144).take 8) 8321 14 0 3 v03_152 = v03_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_144 : Dense.pack (data.drop 144) 8321 14 0 3 0 = v03_144 :=
  Dense.suffix (start := 144) (count := 8) q03_152 p03_144

private noncomputable def v03_136 : Nat :=
  sevenBlock! data 8321 14 0 3 136 8 v03_144

private theorem p03_136 :
    Dense.pack ((data.drop 136).take 8) 8321 14 0 3 v03_144 = v03_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_136 : Dense.pack (data.drop 136) 8321 14 0 3 0 = v03_136 :=
  Dense.suffix (start := 136) (count := 8) q03_144 p03_136

private noncomputable def v03_128 : Nat :=
  sevenBlock! data 8321 14 0 3 128 8 v03_136

private theorem p03_128 :
    Dense.pack ((data.drop 128).take 8) 8321 14 0 3 v03_136 = v03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_128 : Dense.pack (data.drop 128) 8321 14 0 3 0 = v03_128 :=
  Dense.suffix (start := 128) (count := 8) q03_136 p03_128

private noncomputable def v03_120 : Nat :=
  sevenBlock! data 8321 14 0 3 120 8 v03_128

private theorem p03_120 :
    Dense.pack ((data.drop 120).take 8) 8321 14 0 3 v03_128 = v03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_120 : Dense.pack (data.drop 120) 8321 14 0 3 0 = v03_120 :=
  Dense.suffix (start := 120) (count := 8) q03_128 p03_120

private noncomputable def v03_112 : Nat :=
  sevenBlock! data 8321 14 0 3 112 8 v03_120

private theorem p03_112 :
    Dense.pack ((data.drop 112).take 8) 8321 14 0 3 v03_120 = v03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_112 : Dense.pack (data.drop 112) 8321 14 0 3 0 = v03_112 :=
  Dense.suffix (start := 112) (count := 8) q03_120 p03_112

private noncomputable def v03_104 : Nat :=
  sevenBlock! data 8321 14 0 3 104 8 v03_112

private theorem p03_104 :
    Dense.pack ((data.drop 104).take 8) 8321 14 0 3 v03_112 = v03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_104 : Dense.pack (data.drop 104) 8321 14 0 3 0 = v03_104 :=
  Dense.suffix (start := 104) (count := 8) q03_112 p03_104

private noncomputable def v03_96 : Nat :=
  sevenBlock! data 8321 14 0 3 96 8 v03_104

private theorem p03_96 :
    Dense.pack ((data.drop 96).take 8) 8321 14 0 3 v03_104 = v03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_96 : Dense.pack (data.drop 96) 8321 14 0 3 0 = v03_96 :=
  Dense.suffix (start := 96) (count := 8) q03_104 p03_96

private noncomputable def v03_88 : Nat :=
  sevenBlock! data 8321 14 0 3 88 8 v03_96

private theorem p03_88 :
    Dense.pack ((data.drop 88).take 8) 8321 14 0 3 v03_96 = v03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_88 : Dense.pack (data.drop 88) 8321 14 0 3 0 = v03_88 :=
  Dense.suffix (start := 88) (count := 8) q03_96 p03_88

private noncomputable def v03_80 : Nat :=
  sevenBlock! data 8321 14 0 3 80 8 v03_88

private theorem p03_80 :
    Dense.pack ((data.drop 80).take 8) 8321 14 0 3 v03_88 = v03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_80 : Dense.pack (data.drop 80) 8321 14 0 3 0 = v03_80 :=
  Dense.suffix (start := 80) (count := 8) q03_88 p03_80

private noncomputable def v03_72 : Nat :=
  sevenBlock! data 8321 14 0 3 72 8 v03_80

private theorem p03_72 :
    Dense.pack ((data.drop 72).take 8) 8321 14 0 3 v03_80 = v03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_72 : Dense.pack (data.drop 72) 8321 14 0 3 0 = v03_72 :=
  Dense.suffix (start := 72) (count := 8) q03_80 p03_72

private noncomputable def v03_64 : Nat :=
  sevenBlock! data 8321 14 0 3 64 8 v03_72

private theorem p03_64 :
    Dense.pack ((data.drop 64).take 8) 8321 14 0 3 v03_72 = v03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_64 : Dense.pack (data.drop 64) 8321 14 0 3 0 = v03_64 :=
  Dense.suffix (start := 64) (count := 8) q03_72 p03_64

private noncomputable def v03_56 : Nat :=
  sevenBlock! data 8321 14 0 3 56 8 v03_64

private theorem p03_56 :
    Dense.pack ((data.drop 56).take 8) 8321 14 0 3 v03_64 = v03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_56 : Dense.pack (data.drop 56) 8321 14 0 3 0 = v03_56 :=
  Dense.suffix (start := 56) (count := 8) q03_64 p03_56

private noncomputable def v03_48 : Nat :=
  sevenBlock! data 8321 14 0 3 48 8 v03_56

private theorem p03_48 :
    Dense.pack ((data.drop 48).take 8) 8321 14 0 3 v03_56 = v03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_48 : Dense.pack (data.drop 48) 8321 14 0 3 0 = v03_48 :=
  Dense.suffix (start := 48) (count := 8) q03_56 p03_48

private noncomputable def v03_40 : Nat :=
  sevenBlock! data 8321 14 0 3 40 8 v03_48

private theorem p03_40 :
    Dense.pack ((data.drop 40).take 8) 8321 14 0 3 v03_48 = v03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_40 : Dense.pack (data.drop 40) 8321 14 0 3 0 = v03_40 :=
  Dense.suffix (start := 40) (count := 8) q03_48 p03_40

private noncomputable def v03_32 : Nat :=
  sevenBlock! data 8321 14 0 3 32 8 v03_40

private theorem p03_32 :
    Dense.pack ((data.drop 32).take 8) 8321 14 0 3 v03_40 = v03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_32 : Dense.pack (data.drop 32) 8321 14 0 3 0 = v03_32 :=
  Dense.suffix (start := 32) (count := 8) q03_40 p03_32

private noncomputable def v03_24 : Nat :=
  sevenBlock! data 8321 14 0 3 24 8 v03_32

private theorem p03_24 :
    Dense.pack ((data.drop 24).take 8) 8321 14 0 3 v03_32 = v03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_24 : Dense.pack (data.drop 24) 8321 14 0 3 0 = v03_24 :=
  Dense.suffix (start := 24) (count := 8) q03_32 p03_24

private noncomputable def v03_16 : Nat :=
  sevenBlock! data 8321 14 0 3 16 8 v03_24

private theorem p03_16 :
    Dense.pack ((data.drop 16).take 8) 8321 14 0 3 v03_24 = v03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_16 : Dense.pack (data.drop 16) 8321 14 0 3 0 = v03_16 :=
  Dense.suffix (start := 16) (count := 8) q03_24 p03_16

private noncomputable def v03_8 : Nat :=
  sevenBlock! data 8321 14 0 3 8 8 v03_16

private theorem p03_8 :
    Dense.pack ((data.drop 8).take 8) 8321 14 0 3 v03_16 = v03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_8 : Dense.pack (data.drop 8) 8321 14 0 3 0 = v03_8 :=
  Dense.suffix (start := 8) (count := 8) q03_16 p03_8

private theorem p03_0 : Dense.pack (data.take 8) 8321 14 0 3 v03_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed03 : Dense.widePack data 8321 14 0 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q03_8 p03_0

private noncomputable def v04_184 : Nat :=
  sevenBlock! data 8321 40 0 4 184 3 0

private theorem q04_184 : Dense.pack (data.drop 184) 8321 40 0 4 0 = v04_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v04_176 : Nat :=
  sevenBlock! data 8321 40 0 4 176 8 v04_184

private theorem p04_176 :
    Dense.pack ((data.drop 176).take 8) 8321 40 0 4 v04_184 = v04_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_176 : Dense.pack (data.drop 176) 8321 40 0 4 0 = v04_176 :=
  Dense.suffix (start := 176) (count := 8) q04_184 p04_176

private noncomputable def v04_168 : Nat :=
  sevenBlock! data 8321 40 0 4 168 8 v04_176

private theorem p04_168 :
    Dense.pack ((data.drop 168).take 8) 8321 40 0 4 v04_176 = v04_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_168 : Dense.pack (data.drop 168) 8321 40 0 4 0 = v04_168 :=
  Dense.suffix (start := 168) (count := 8) q04_176 p04_168

private noncomputable def v04_160 : Nat :=
  sevenBlock! data 8321 40 0 4 160 8 v04_168

private theorem p04_160 :
    Dense.pack ((data.drop 160).take 8) 8321 40 0 4 v04_168 = v04_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_160 : Dense.pack (data.drop 160) 8321 40 0 4 0 = v04_160 :=
  Dense.suffix (start := 160) (count := 8) q04_168 p04_160

private noncomputable def v04_152 : Nat :=
  sevenBlock! data 8321 40 0 4 152 8 v04_160

private theorem p04_152 :
    Dense.pack ((data.drop 152).take 8) 8321 40 0 4 v04_160 = v04_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_152 : Dense.pack (data.drop 152) 8321 40 0 4 0 = v04_152 :=
  Dense.suffix (start := 152) (count := 8) q04_160 p04_152

private noncomputable def v04_144 : Nat :=
  sevenBlock! data 8321 40 0 4 144 8 v04_152

private theorem p04_144 :
    Dense.pack ((data.drop 144).take 8) 8321 40 0 4 v04_152 = v04_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_144 : Dense.pack (data.drop 144) 8321 40 0 4 0 = v04_144 :=
  Dense.suffix (start := 144) (count := 8) q04_152 p04_144

private noncomputable def v04_136 : Nat :=
  sevenBlock! data 8321 40 0 4 136 8 v04_144

private theorem p04_136 :
    Dense.pack ((data.drop 136).take 8) 8321 40 0 4 v04_144 = v04_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_136 : Dense.pack (data.drop 136) 8321 40 0 4 0 = v04_136 :=
  Dense.suffix (start := 136) (count := 8) q04_144 p04_136

private noncomputable def v04_128 : Nat :=
  sevenBlock! data 8321 40 0 4 128 8 v04_136

private theorem p04_128 :
    Dense.pack ((data.drop 128).take 8) 8321 40 0 4 v04_136 = v04_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_128 : Dense.pack (data.drop 128) 8321 40 0 4 0 = v04_128 :=
  Dense.suffix (start := 128) (count := 8) q04_136 p04_128

private noncomputable def v04_120 : Nat :=
  sevenBlock! data 8321 40 0 4 120 8 v04_128

private theorem p04_120 :
    Dense.pack ((data.drop 120).take 8) 8321 40 0 4 v04_128 = v04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_120 : Dense.pack (data.drop 120) 8321 40 0 4 0 = v04_120 :=
  Dense.suffix (start := 120) (count := 8) q04_128 p04_120

private noncomputable def v04_112 : Nat :=
  sevenBlock! data 8321 40 0 4 112 8 v04_120

private theorem p04_112 :
    Dense.pack ((data.drop 112).take 8) 8321 40 0 4 v04_120 = v04_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_112 : Dense.pack (data.drop 112) 8321 40 0 4 0 = v04_112 :=
  Dense.suffix (start := 112) (count := 8) q04_120 p04_112

private noncomputable def v04_104 : Nat :=
  sevenBlock! data 8321 40 0 4 104 8 v04_112

private theorem p04_104 :
    Dense.pack ((data.drop 104).take 8) 8321 40 0 4 v04_112 = v04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_104 : Dense.pack (data.drop 104) 8321 40 0 4 0 = v04_104 :=
  Dense.suffix (start := 104) (count := 8) q04_112 p04_104

private noncomputable def v04_96 : Nat :=
  sevenBlock! data 8321 40 0 4 96 8 v04_104

private theorem p04_96 :
    Dense.pack ((data.drop 96).take 8) 8321 40 0 4 v04_104 = v04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_96 : Dense.pack (data.drop 96) 8321 40 0 4 0 = v04_96 :=
  Dense.suffix (start := 96) (count := 8) q04_104 p04_96

private noncomputable def v04_88 : Nat :=
  sevenBlock! data 8321 40 0 4 88 8 v04_96

private theorem p04_88 :
    Dense.pack ((data.drop 88).take 8) 8321 40 0 4 v04_96 = v04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_88 : Dense.pack (data.drop 88) 8321 40 0 4 0 = v04_88 :=
  Dense.suffix (start := 88) (count := 8) q04_96 p04_88

private noncomputable def v04_80 : Nat :=
  sevenBlock! data 8321 40 0 4 80 8 v04_88

private theorem p04_80 :
    Dense.pack ((data.drop 80).take 8) 8321 40 0 4 v04_88 = v04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_80 : Dense.pack (data.drop 80) 8321 40 0 4 0 = v04_80 :=
  Dense.suffix (start := 80) (count := 8) q04_88 p04_80

private noncomputable def v04_72 : Nat :=
  sevenBlock! data 8321 40 0 4 72 8 v04_80

private theorem p04_72 :
    Dense.pack ((data.drop 72).take 8) 8321 40 0 4 v04_80 = v04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_72 : Dense.pack (data.drop 72) 8321 40 0 4 0 = v04_72 :=
  Dense.suffix (start := 72) (count := 8) q04_80 p04_72

private noncomputable def v04_64 : Nat :=
  sevenBlock! data 8321 40 0 4 64 8 v04_72

private theorem p04_64 :
    Dense.pack ((data.drop 64).take 8) 8321 40 0 4 v04_72 = v04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_64 : Dense.pack (data.drop 64) 8321 40 0 4 0 = v04_64 :=
  Dense.suffix (start := 64) (count := 8) q04_72 p04_64

private noncomputable def v04_56 : Nat :=
  sevenBlock! data 8321 40 0 4 56 8 v04_64

private theorem p04_56 :
    Dense.pack ((data.drop 56).take 8) 8321 40 0 4 v04_64 = v04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_56 : Dense.pack (data.drop 56) 8321 40 0 4 0 = v04_56 :=
  Dense.suffix (start := 56) (count := 8) q04_64 p04_56

private noncomputable def v04_48 : Nat :=
  sevenBlock! data 8321 40 0 4 48 8 v04_56

private theorem p04_48 :
    Dense.pack ((data.drop 48).take 8) 8321 40 0 4 v04_56 = v04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_48 : Dense.pack (data.drop 48) 8321 40 0 4 0 = v04_48 :=
  Dense.suffix (start := 48) (count := 8) q04_56 p04_48

private noncomputable def v04_40 : Nat :=
  sevenBlock! data 8321 40 0 4 40 8 v04_48

private theorem p04_40 :
    Dense.pack ((data.drop 40).take 8) 8321 40 0 4 v04_48 = v04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_40 : Dense.pack (data.drop 40) 8321 40 0 4 0 = v04_40 :=
  Dense.suffix (start := 40) (count := 8) q04_48 p04_40

private noncomputable def v04_32 : Nat :=
  sevenBlock! data 8321 40 0 4 32 8 v04_40

private theorem p04_32 :
    Dense.pack ((data.drop 32).take 8) 8321 40 0 4 v04_40 = v04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_32 : Dense.pack (data.drop 32) 8321 40 0 4 0 = v04_32 :=
  Dense.suffix (start := 32) (count := 8) q04_40 p04_32

private noncomputable def v04_24 : Nat :=
  sevenBlock! data 8321 40 0 4 24 8 v04_32

private theorem p04_24 :
    Dense.pack ((data.drop 24).take 8) 8321 40 0 4 v04_32 = v04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_24 : Dense.pack (data.drop 24) 8321 40 0 4 0 = v04_24 :=
  Dense.suffix (start := 24) (count := 8) q04_32 p04_24

private noncomputable def v04_16 : Nat :=
  sevenBlock! data 8321 40 0 4 16 8 v04_24

private theorem p04_16 :
    Dense.pack ((data.drop 16).take 8) 8321 40 0 4 v04_24 = v04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_16 : Dense.pack (data.drop 16) 8321 40 0 4 0 = v04_16 :=
  Dense.suffix (start := 16) (count := 8) q04_24 p04_16

private noncomputable def v04_8 : Nat :=
  sevenBlock! data 8321 40 0 4 8 8 v04_16

private theorem p04_8 :
    Dense.pack ((data.drop 8).take 8) 8321 40 0 4 v04_16 = v04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_8 : Dense.pack (data.drop 8) 8321 40 0 4 0 = v04_8 :=
  Dense.suffix (start := 8) (count := 8) q04_16 p04_8

private theorem p04_0 : Dense.pack (data.take 8) 8321 40 0 4 v04_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed04 : Dense.widePack data 8321 40 0 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q04_8 p04_0

private noncomputable def v05_184 : Nat :=
  sevenBlock! data 8321 32 0 5 184 3 0

private theorem q05_184 : Dense.pack (data.drop 184) 8321 32 0 5 0 = v05_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v05_176 : Nat :=
  sevenBlock! data 8321 32 0 5 176 8 v05_184

private theorem p05_176 :
    Dense.pack ((data.drop 176).take 8) 8321 32 0 5 v05_184 = v05_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_176 : Dense.pack (data.drop 176) 8321 32 0 5 0 = v05_176 :=
  Dense.suffix (start := 176) (count := 8) q05_184 p05_176

private noncomputable def v05_168 : Nat :=
  sevenBlock! data 8321 32 0 5 168 8 v05_176

private theorem p05_168 :
    Dense.pack ((data.drop 168).take 8) 8321 32 0 5 v05_176 = v05_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_168 : Dense.pack (data.drop 168) 8321 32 0 5 0 = v05_168 :=
  Dense.suffix (start := 168) (count := 8) q05_176 p05_168

private noncomputable def v05_160 : Nat :=
  sevenBlock! data 8321 32 0 5 160 8 v05_168

private theorem p05_160 :
    Dense.pack ((data.drop 160).take 8) 8321 32 0 5 v05_168 = v05_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_160 : Dense.pack (data.drop 160) 8321 32 0 5 0 = v05_160 :=
  Dense.suffix (start := 160) (count := 8) q05_168 p05_160

private noncomputable def v05_152 : Nat :=
  sevenBlock! data 8321 32 0 5 152 8 v05_160

private theorem p05_152 :
    Dense.pack ((data.drop 152).take 8) 8321 32 0 5 v05_160 = v05_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_152 : Dense.pack (data.drop 152) 8321 32 0 5 0 = v05_152 :=
  Dense.suffix (start := 152) (count := 8) q05_160 p05_152

private noncomputable def v05_144 : Nat :=
  sevenBlock! data 8321 32 0 5 144 8 v05_152

private theorem p05_144 :
    Dense.pack ((data.drop 144).take 8) 8321 32 0 5 v05_152 = v05_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_144 : Dense.pack (data.drop 144) 8321 32 0 5 0 = v05_144 :=
  Dense.suffix (start := 144) (count := 8) q05_152 p05_144

private noncomputable def v05_136 : Nat :=
  sevenBlock! data 8321 32 0 5 136 8 v05_144

private theorem p05_136 :
    Dense.pack ((data.drop 136).take 8) 8321 32 0 5 v05_144 = v05_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_136 : Dense.pack (data.drop 136) 8321 32 0 5 0 = v05_136 :=
  Dense.suffix (start := 136) (count := 8) q05_144 p05_136

private noncomputable def v05_128 : Nat :=
  sevenBlock! data 8321 32 0 5 128 8 v05_136

private theorem p05_128 :
    Dense.pack ((data.drop 128).take 8) 8321 32 0 5 v05_136 = v05_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_128 : Dense.pack (data.drop 128) 8321 32 0 5 0 = v05_128 :=
  Dense.suffix (start := 128) (count := 8) q05_136 p05_128

private noncomputable def v05_120 : Nat :=
  sevenBlock! data 8321 32 0 5 120 8 v05_128

private theorem p05_120 :
    Dense.pack ((data.drop 120).take 8) 8321 32 0 5 v05_128 = v05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_120 : Dense.pack (data.drop 120) 8321 32 0 5 0 = v05_120 :=
  Dense.suffix (start := 120) (count := 8) q05_128 p05_120

private noncomputable def v05_112 : Nat :=
  sevenBlock! data 8321 32 0 5 112 8 v05_120

private theorem p05_112 :
    Dense.pack ((data.drop 112).take 8) 8321 32 0 5 v05_120 = v05_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_112 : Dense.pack (data.drop 112) 8321 32 0 5 0 = v05_112 :=
  Dense.suffix (start := 112) (count := 8) q05_120 p05_112

private noncomputable def v05_104 : Nat :=
  sevenBlock! data 8321 32 0 5 104 8 v05_112

private theorem p05_104 :
    Dense.pack ((data.drop 104).take 8) 8321 32 0 5 v05_112 = v05_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_104 : Dense.pack (data.drop 104) 8321 32 0 5 0 = v05_104 :=
  Dense.suffix (start := 104) (count := 8) q05_112 p05_104

private noncomputable def v05_96 : Nat :=
  sevenBlock! data 8321 32 0 5 96 8 v05_104

private theorem p05_96 :
    Dense.pack ((data.drop 96).take 8) 8321 32 0 5 v05_104 = v05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_96 : Dense.pack (data.drop 96) 8321 32 0 5 0 = v05_96 :=
  Dense.suffix (start := 96) (count := 8) q05_104 p05_96

private noncomputable def v05_88 : Nat :=
  sevenBlock! data 8321 32 0 5 88 8 v05_96

private theorem p05_88 :
    Dense.pack ((data.drop 88).take 8) 8321 32 0 5 v05_96 = v05_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_88 : Dense.pack (data.drop 88) 8321 32 0 5 0 = v05_88 :=
  Dense.suffix (start := 88) (count := 8) q05_96 p05_88

private noncomputable def v05_80 : Nat :=
  sevenBlock! data 8321 32 0 5 80 8 v05_88

private theorem p05_80 :
    Dense.pack ((data.drop 80).take 8) 8321 32 0 5 v05_88 = v05_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_80 : Dense.pack (data.drop 80) 8321 32 0 5 0 = v05_80 :=
  Dense.suffix (start := 80) (count := 8) q05_88 p05_80

private noncomputable def v05_72 : Nat :=
  sevenBlock! data 8321 32 0 5 72 8 v05_80

private theorem p05_72 :
    Dense.pack ((data.drop 72).take 8) 8321 32 0 5 v05_80 = v05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_72 : Dense.pack (data.drop 72) 8321 32 0 5 0 = v05_72 :=
  Dense.suffix (start := 72) (count := 8) q05_80 p05_72

private noncomputable def v05_64 : Nat :=
  sevenBlock! data 8321 32 0 5 64 8 v05_72

private theorem p05_64 :
    Dense.pack ((data.drop 64).take 8) 8321 32 0 5 v05_72 = v05_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_64 : Dense.pack (data.drop 64) 8321 32 0 5 0 = v05_64 :=
  Dense.suffix (start := 64) (count := 8) q05_72 p05_64

private noncomputable def v05_56 : Nat :=
  sevenBlock! data 8321 32 0 5 56 8 v05_64

private theorem p05_56 :
    Dense.pack ((data.drop 56).take 8) 8321 32 0 5 v05_64 = v05_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_56 : Dense.pack (data.drop 56) 8321 32 0 5 0 = v05_56 :=
  Dense.suffix (start := 56) (count := 8) q05_64 p05_56

private noncomputable def v05_48 : Nat :=
  sevenBlock! data 8321 32 0 5 48 8 v05_56

private theorem p05_48 :
    Dense.pack ((data.drop 48).take 8) 8321 32 0 5 v05_56 = v05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_48 : Dense.pack (data.drop 48) 8321 32 0 5 0 = v05_48 :=
  Dense.suffix (start := 48) (count := 8) q05_56 p05_48

private noncomputable def v05_40 : Nat :=
  sevenBlock! data 8321 32 0 5 40 8 v05_48

private theorem p05_40 :
    Dense.pack ((data.drop 40).take 8) 8321 32 0 5 v05_48 = v05_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_40 : Dense.pack (data.drop 40) 8321 32 0 5 0 = v05_40 :=
  Dense.suffix (start := 40) (count := 8) q05_48 p05_40

private noncomputable def v05_32 : Nat :=
  sevenBlock! data 8321 32 0 5 32 8 v05_40

private theorem p05_32 :
    Dense.pack ((data.drop 32).take 8) 8321 32 0 5 v05_40 = v05_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_32 : Dense.pack (data.drop 32) 8321 32 0 5 0 = v05_32 :=
  Dense.suffix (start := 32) (count := 8) q05_40 p05_32

private noncomputable def v05_24 : Nat :=
  sevenBlock! data 8321 32 0 5 24 8 v05_32

private theorem p05_24 :
    Dense.pack ((data.drop 24).take 8) 8321 32 0 5 v05_32 = v05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_24 : Dense.pack (data.drop 24) 8321 32 0 5 0 = v05_24 :=
  Dense.suffix (start := 24) (count := 8) q05_32 p05_24

private noncomputable def v05_16 : Nat :=
  sevenBlock! data 8321 32 0 5 16 8 v05_24

private theorem p05_16 :
    Dense.pack ((data.drop 16).take 8) 8321 32 0 5 v05_24 = v05_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_16 : Dense.pack (data.drop 16) 8321 32 0 5 0 = v05_16 :=
  Dense.suffix (start := 16) (count := 8) q05_24 p05_16

private noncomputable def v05_8 : Nat :=
  sevenBlock! data 8321 32 0 5 8 8 v05_16

private theorem p05_8 :
    Dense.pack ((data.drop 8).take 8) 8321 32 0 5 v05_16 = v05_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_8 : Dense.pack (data.drop 8) 8321 32 0 5 0 = v05_8 :=
  Dense.suffix (start := 8) (count := 8) q05_16 p05_8

private theorem p05_0 : Dense.pack (data.take 8) 8321 32 0 5 v05_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed05 : Dense.widePack data 8321 32 0 5 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q05_8 p05_0

private noncomputable def v06_184 : Nat :=
  sevenBlock! data 8321 15 0 6 184 3 0

private theorem q06_184 : Dense.pack (data.drop 184) 8321 15 0 6 0 = v06_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v06_176 : Nat :=
  sevenBlock! data 8321 15 0 6 176 8 v06_184

private theorem p06_176 :
    Dense.pack ((data.drop 176).take 8) 8321 15 0 6 v06_184 = v06_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_176 : Dense.pack (data.drop 176) 8321 15 0 6 0 = v06_176 :=
  Dense.suffix (start := 176) (count := 8) q06_184 p06_176

private noncomputable def v06_168 : Nat :=
  sevenBlock! data 8321 15 0 6 168 8 v06_176

private theorem p06_168 :
    Dense.pack ((data.drop 168).take 8) 8321 15 0 6 v06_176 = v06_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_168 : Dense.pack (data.drop 168) 8321 15 0 6 0 = v06_168 :=
  Dense.suffix (start := 168) (count := 8) q06_176 p06_168

private noncomputable def v06_160 : Nat :=
  sevenBlock! data 8321 15 0 6 160 8 v06_168

private theorem p06_160 :
    Dense.pack ((data.drop 160).take 8) 8321 15 0 6 v06_168 = v06_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_160 : Dense.pack (data.drop 160) 8321 15 0 6 0 = v06_160 :=
  Dense.suffix (start := 160) (count := 8) q06_168 p06_160

private noncomputable def v06_152 : Nat :=
  sevenBlock! data 8321 15 0 6 152 8 v06_160

private theorem p06_152 :
    Dense.pack ((data.drop 152).take 8) 8321 15 0 6 v06_160 = v06_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_152 : Dense.pack (data.drop 152) 8321 15 0 6 0 = v06_152 :=
  Dense.suffix (start := 152) (count := 8) q06_160 p06_152

private noncomputable def v06_144 : Nat :=
  sevenBlock! data 8321 15 0 6 144 8 v06_152

private theorem p06_144 :
    Dense.pack ((data.drop 144).take 8) 8321 15 0 6 v06_152 = v06_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_144 : Dense.pack (data.drop 144) 8321 15 0 6 0 = v06_144 :=
  Dense.suffix (start := 144) (count := 8) q06_152 p06_144

private noncomputable def v06_136 : Nat :=
  sevenBlock! data 8321 15 0 6 136 8 v06_144

private theorem p06_136 :
    Dense.pack ((data.drop 136).take 8) 8321 15 0 6 v06_144 = v06_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_136 : Dense.pack (data.drop 136) 8321 15 0 6 0 = v06_136 :=
  Dense.suffix (start := 136) (count := 8) q06_144 p06_136

private noncomputable def v06_128 : Nat :=
  sevenBlock! data 8321 15 0 6 128 8 v06_136

private theorem p06_128 :
    Dense.pack ((data.drop 128).take 8) 8321 15 0 6 v06_136 = v06_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_128 : Dense.pack (data.drop 128) 8321 15 0 6 0 = v06_128 :=
  Dense.suffix (start := 128) (count := 8) q06_136 p06_128

private noncomputable def v06_120 : Nat :=
  sevenBlock! data 8321 15 0 6 120 8 v06_128

private theorem p06_120 :
    Dense.pack ((data.drop 120).take 8) 8321 15 0 6 v06_128 = v06_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_120 : Dense.pack (data.drop 120) 8321 15 0 6 0 = v06_120 :=
  Dense.suffix (start := 120) (count := 8) q06_128 p06_120

private noncomputable def v06_112 : Nat :=
  sevenBlock! data 8321 15 0 6 112 8 v06_120

private theorem p06_112 :
    Dense.pack ((data.drop 112).take 8) 8321 15 0 6 v06_120 = v06_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_112 : Dense.pack (data.drop 112) 8321 15 0 6 0 = v06_112 :=
  Dense.suffix (start := 112) (count := 8) q06_120 p06_112

private noncomputable def v06_104 : Nat :=
  sevenBlock! data 8321 15 0 6 104 8 v06_112

private theorem p06_104 :
    Dense.pack ((data.drop 104).take 8) 8321 15 0 6 v06_112 = v06_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_104 : Dense.pack (data.drop 104) 8321 15 0 6 0 = v06_104 :=
  Dense.suffix (start := 104) (count := 8) q06_112 p06_104

private noncomputable def v06_96 : Nat :=
  sevenBlock! data 8321 15 0 6 96 8 v06_104

private theorem p06_96 :
    Dense.pack ((data.drop 96).take 8) 8321 15 0 6 v06_104 = v06_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_96 : Dense.pack (data.drop 96) 8321 15 0 6 0 = v06_96 :=
  Dense.suffix (start := 96) (count := 8) q06_104 p06_96

private noncomputable def v06_88 : Nat :=
  sevenBlock! data 8321 15 0 6 88 8 v06_96

private theorem p06_88 :
    Dense.pack ((data.drop 88).take 8) 8321 15 0 6 v06_96 = v06_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_88 : Dense.pack (data.drop 88) 8321 15 0 6 0 = v06_88 :=
  Dense.suffix (start := 88) (count := 8) q06_96 p06_88

private noncomputable def v06_80 : Nat :=
  sevenBlock! data 8321 15 0 6 80 8 v06_88

private theorem p06_80 :
    Dense.pack ((data.drop 80).take 8) 8321 15 0 6 v06_88 = v06_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_80 : Dense.pack (data.drop 80) 8321 15 0 6 0 = v06_80 :=
  Dense.suffix (start := 80) (count := 8) q06_88 p06_80

private noncomputable def v06_72 : Nat :=
  sevenBlock! data 8321 15 0 6 72 8 v06_80

private theorem p06_72 :
    Dense.pack ((data.drop 72).take 8) 8321 15 0 6 v06_80 = v06_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_72 : Dense.pack (data.drop 72) 8321 15 0 6 0 = v06_72 :=
  Dense.suffix (start := 72) (count := 8) q06_80 p06_72

private noncomputable def v06_64 : Nat :=
  sevenBlock! data 8321 15 0 6 64 8 v06_72

private theorem p06_64 :
    Dense.pack ((data.drop 64).take 8) 8321 15 0 6 v06_72 = v06_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_64 : Dense.pack (data.drop 64) 8321 15 0 6 0 = v06_64 :=
  Dense.suffix (start := 64) (count := 8) q06_72 p06_64

private noncomputable def v06_56 : Nat :=
  sevenBlock! data 8321 15 0 6 56 8 v06_64

private theorem p06_56 :
    Dense.pack ((data.drop 56).take 8) 8321 15 0 6 v06_64 = v06_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_56 : Dense.pack (data.drop 56) 8321 15 0 6 0 = v06_56 :=
  Dense.suffix (start := 56) (count := 8) q06_64 p06_56

private noncomputable def v06_48 : Nat :=
  sevenBlock! data 8321 15 0 6 48 8 v06_56

private theorem p06_48 :
    Dense.pack ((data.drop 48).take 8) 8321 15 0 6 v06_56 = v06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_48 : Dense.pack (data.drop 48) 8321 15 0 6 0 = v06_48 :=
  Dense.suffix (start := 48) (count := 8) q06_56 p06_48

private noncomputable def v06_40 : Nat :=
  sevenBlock! data 8321 15 0 6 40 8 v06_48

private theorem p06_40 :
    Dense.pack ((data.drop 40).take 8) 8321 15 0 6 v06_48 = v06_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_40 : Dense.pack (data.drop 40) 8321 15 0 6 0 = v06_40 :=
  Dense.suffix (start := 40) (count := 8) q06_48 p06_40

private noncomputable def v06_32 : Nat :=
  sevenBlock! data 8321 15 0 6 32 8 v06_40

private theorem p06_32 :
    Dense.pack ((data.drop 32).take 8) 8321 15 0 6 v06_40 = v06_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_32 : Dense.pack (data.drop 32) 8321 15 0 6 0 = v06_32 :=
  Dense.suffix (start := 32) (count := 8) q06_40 p06_32

private noncomputable def v06_24 : Nat :=
  sevenBlock! data 8321 15 0 6 24 8 v06_32

private theorem p06_24 :
    Dense.pack ((data.drop 24).take 8) 8321 15 0 6 v06_32 = v06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_24 : Dense.pack (data.drop 24) 8321 15 0 6 0 = v06_24 :=
  Dense.suffix (start := 24) (count := 8) q06_32 p06_24

private noncomputable def v06_16 : Nat :=
  sevenBlock! data 8321 15 0 6 16 8 v06_24

private theorem p06_16 :
    Dense.pack ((data.drop 16).take 8) 8321 15 0 6 v06_24 = v06_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_16 : Dense.pack (data.drop 16) 8321 15 0 6 0 = v06_16 :=
  Dense.suffix (start := 16) (count := 8) q06_24 p06_16

private noncomputable def v06_8 : Nat :=
  sevenBlock! data 8321 15 0 6 8 8 v06_16

private theorem p06_8 :
    Dense.pack ((data.drop 8).take 8) 8321 15 0 6 v06_16 = v06_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_8 : Dense.pack (data.drop 8) 8321 15 0 6 0 = v06_8 :=
  Dense.suffix (start := 8) (count := 8) q06_16 p06_8

private theorem p06_0 : Dense.pack (data.take 8) 8321 15 0 6 v06_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed06 : Dense.widePack data 8321 15 0 6 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q06_8 p06_0

private noncomputable def v07_184 : Nat :=
  sevenBlock! data 8321 2 0 7 184 3 0

private theorem q07_184 : Dense.pack (data.drop 184) 8321 2 0 7 0 = v07_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v07_176 : Nat :=
  sevenBlock! data 8321 2 0 7 176 8 v07_184

private theorem p07_176 :
    Dense.pack ((data.drop 176).take 8) 8321 2 0 7 v07_184 = v07_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_176 : Dense.pack (data.drop 176) 8321 2 0 7 0 = v07_176 :=
  Dense.suffix (start := 176) (count := 8) q07_184 p07_176

private noncomputable def v07_168 : Nat :=
  sevenBlock! data 8321 2 0 7 168 8 v07_176

private theorem p07_168 :
    Dense.pack ((data.drop 168).take 8) 8321 2 0 7 v07_176 = v07_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_168 : Dense.pack (data.drop 168) 8321 2 0 7 0 = v07_168 :=
  Dense.suffix (start := 168) (count := 8) q07_176 p07_168

private noncomputable def v07_160 : Nat :=
  sevenBlock! data 8321 2 0 7 160 8 v07_168

private theorem p07_160 :
    Dense.pack ((data.drop 160).take 8) 8321 2 0 7 v07_168 = v07_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_160 : Dense.pack (data.drop 160) 8321 2 0 7 0 = v07_160 :=
  Dense.suffix (start := 160) (count := 8) q07_168 p07_160

private noncomputable def v07_152 : Nat :=
  sevenBlock! data 8321 2 0 7 152 8 v07_160

private theorem p07_152 :
    Dense.pack ((data.drop 152).take 8) 8321 2 0 7 v07_160 = v07_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_152 : Dense.pack (data.drop 152) 8321 2 0 7 0 = v07_152 :=
  Dense.suffix (start := 152) (count := 8) q07_160 p07_152

private noncomputable def v07_144 : Nat :=
  sevenBlock! data 8321 2 0 7 144 8 v07_152

private theorem p07_144 :
    Dense.pack ((data.drop 144).take 8) 8321 2 0 7 v07_152 = v07_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_144 : Dense.pack (data.drop 144) 8321 2 0 7 0 = v07_144 :=
  Dense.suffix (start := 144) (count := 8) q07_152 p07_144

private noncomputable def v07_136 : Nat :=
  sevenBlock! data 8321 2 0 7 136 8 v07_144

private theorem p07_136 :
    Dense.pack ((data.drop 136).take 8) 8321 2 0 7 v07_144 = v07_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_136 : Dense.pack (data.drop 136) 8321 2 0 7 0 = v07_136 :=
  Dense.suffix (start := 136) (count := 8) q07_144 p07_136

private noncomputable def v07_128 : Nat :=
  sevenBlock! data 8321 2 0 7 128 8 v07_136

private theorem p07_128 :
    Dense.pack ((data.drop 128).take 8) 8321 2 0 7 v07_136 = v07_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_128 : Dense.pack (data.drop 128) 8321 2 0 7 0 = v07_128 :=
  Dense.suffix (start := 128) (count := 8) q07_136 p07_128

private noncomputable def v07_120 : Nat :=
  sevenBlock! data 8321 2 0 7 120 8 v07_128

private theorem p07_120 :
    Dense.pack ((data.drop 120).take 8) 8321 2 0 7 v07_128 = v07_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_120 : Dense.pack (data.drop 120) 8321 2 0 7 0 = v07_120 :=
  Dense.suffix (start := 120) (count := 8) q07_128 p07_120

private noncomputable def v07_112 : Nat :=
  sevenBlock! data 8321 2 0 7 112 8 v07_120

private theorem p07_112 :
    Dense.pack ((data.drop 112).take 8) 8321 2 0 7 v07_120 = v07_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_112 : Dense.pack (data.drop 112) 8321 2 0 7 0 = v07_112 :=
  Dense.suffix (start := 112) (count := 8) q07_120 p07_112

private noncomputable def v07_104 : Nat :=
  sevenBlock! data 8321 2 0 7 104 8 v07_112

private theorem p07_104 :
    Dense.pack ((data.drop 104).take 8) 8321 2 0 7 v07_112 = v07_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_104 : Dense.pack (data.drop 104) 8321 2 0 7 0 = v07_104 :=
  Dense.suffix (start := 104) (count := 8) q07_112 p07_104

private noncomputable def v07_96 : Nat :=
  sevenBlock! data 8321 2 0 7 96 8 v07_104

private theorem p07_96 :
    Dense.pack ((data.drop 96).take 8) 8321 2 0 7 v07_104 = v07_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_96 : Dense.pack (data.drop 96) 8321 2 0 7 0 = v07_96 :=
  Dense.suffix (start := 96) (count := 8) q07_104 p07_96

private noncomputable def v07_88 : Nat :=
  sevenBlock! data 8321 2 0 7 88 8 v07_96

private theorem p07_88 :
    Dense.pack ((data.drop 88).take 8) 8321 2 0 7 v07_96 = v07_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_88 : Dense.pack (data.drop 88) 8321 2 0 7 0 = v07_88 :=
  Dense.suffix (start := 88) (count := 8) q07_96 p07_88

private noncomputable def v07_80 : Nat :=
  sevenBlock! data 8321 2 0 7 80 8 v07_88

private theorem p07_80 :
    Dense.pack ((data.drop 80).take 8) 8321 2 0 7 v07_88 = v07_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_80 : Dense.pack (data.drop 80) 8321 2 0 7 0 = v07_80 :=
  Dense.suffix (start := 80) (count := 8) q07_88 p07_80

private noncomputable def v07_72 : Nat :=
  sevenBlock! data 8321 2 0 7 72 8 v07_80

private theorem p07_72 :
    Dense.pack ((data.drop 72).take 8) 8321 2 0 7 v07_80 = v07_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_72 : Dense.pack (data.drop 72) 8321 2 0 7 0 = v07_72 :=
  Dense.suffix (start := 72) (count := 8) q07_80 p07_72

private noncomputable def v07_64 : Nat :=
  sevenBlock! data 8321 2 0 7 64 8 v07_72

private theorem p07_64 :
    Dense.pack ((data.drop 64).take 8) 8321 2 0 7 v07_72 = v07_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_64 : Dense.pack (data.drop 64) 8321 2 0 7 0 = v07_64 :=
  Dense.suffix (start := 64) (count := 8) q07_72 p07_64

private noncomputable def v07_56 : Nat :=
  sevenBlock! data 8321 2 0 7 56 8 v07_64

private theorem p07_56 :
    Dense.pack ((data.drop 56).take 8) 8321 2 0 7 v07_64 = v07_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_56 : Dense.pack (data.drop 56) 8321 2 0 7 0 = v07_56 :=
  Dense.suffix (start := 56) (count := 8) q07_64 p07_56

private noncomputable def v07_48 : Nat :=
  sevenBlock! data 8321 2 0 7 48 8 v07_56

private theorem p07_48 :
    Dense.pack ((data.drop 48).take 8) 8321 2 0 7 v07_56 = v07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_48 : Dense.pack (data.drop 48) 8321 2 0 7 0 = v07_48 :=
  Dense.suffix (start := 48) (count := 8) q07_56 p07_48

private noncomputable def v07_40 : Nat :=
  sevenBlock! data 8321 2 0 7 40 8 v07_48

private theorem p07_40 :
    Dense.pack ((data.drop 40).take 8) 8321 2 0 7 v07_48 = v07_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_40 : Dense.pack (data.drop 40) 8321 2 0 7 0 = v07_40 :=
  Dense.suffix (start := 40) (count := 8) q07_48 p07_40

private noncomputable def v07_32 : Nat :=
  sevenBlock! data 8321 2 0 7 32 8 v07_40

private theorem p07_32 :
    Dense.pack ((data.drop 32).take 8) 8321 2 0 7 v07_40 = v07_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_32 : Dense.pack (data.drop 32) 8321 2 0 7 0 = v07_32 :=
  Dense.suffix (start := 32) (count := 8) q07_40 p07_32

private noncomputable def v07_24 : Nat :=
  sevenBlock! data 8321 2 0 7 24 8 v07_32

private theorem p07_24 :
    Dense.pack ((data.drop 24).take 8) 8321 2 0 7 v07_32 = v07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_24 : Dense.pack (data.drop 24) 8321 2 0 7 0 = v07_24 :=
  Dense.suffix (start := 24) (count := 8) q07_32 p07_24

private noncomputable def v07_16 : Nat :=
  sevenBlock! data 8321 2 0 7 16 8 v07_24

private theorem p07_16 :
    Dense.pack ((data.drop 16).take 8) 8321 2 0 7 v07_24 = v07_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_16 : Dense.pack (data.drop 16) 8321 2 0 7 0 = v07_16 :=
  Dense.suffix (start := 16) (count := 8) q07_24 p07_16

private noncomputable def v07_8 : Nat :=
  sevenBlock! data 8321 2 0 7 8 8 v07_16

private theorem p07_8 :
    Dense.pack ((data.drop 8).take 8) 8321 2 0 7 v07_16 = v07_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_8 : Dense.pack (data.drop 8) 8321 2 0 7 0 = v07_8 :=
  Dense.suffix (start := 8) (count := 8) q07_16 p07_8

private theorem p07_0 : Dense.pack (data.take 8) 8321 2 0 7 v07_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed07 : Dense.widePack data 8321 2 0 7 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q07_8 p07_0

end Erdos699.Peaks.Nine.P186
