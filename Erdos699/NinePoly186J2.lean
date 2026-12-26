module

public import Erdos699.NinePoly186Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Packed Taylor conditions for first coordinate 2
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.P186

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

open Erdos699.Seven.Jet

private noncomputable def v20_184 : Nat :=
  sevenBlock! data 8321 19 2 0 184 3 0

private theorem q20_184 : Dense.pack (data.drop 184) 8321 19 2 0 0 = v20_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v20_176 : Nat :=
  sevenBlock! data 8321 19 2 0 176 8 v20_184

private theorem p20_176 :
    Dense.pack ((data.drop 176).take 8) 8321 19 2 0 v20_184 = v20_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_176 : Dense.pack (data.drop 176) 8321 19 2 0 0 = v20_176 :=
  Dense.suffix (start := 176) (count := 8) q20_184 p20_176

private noncomputable def v20_168 : Nat :=
  sevenBlock! data 8321 19 2 0 168 8 v20_176

private theorem p20_168 :
    Dense.pack ((data.drop 168).take 8) 8321 19 2 0 v20_176 = v20_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_168 : Dense.pack (data.drop 168) 8321 19 2 0 0 = v20_168 :=
  Dense.suffix (start := 168) (count := 8) q20_176 p20_168

private noncomputable def v20_160 : Nat :=
  sevenBlock! data 8321 19 2 0 160 8 v20_168

private theorem p20_160 :
    Dense.pack ((data.drop 160).take 8) 8321 19 2 0 v20_168 = v20_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_160 : Dense.pack (data.drop 160) 8321 19 2 0 0 = v20_160 :=
  Dense.suffix (start := 160) (count := 8) q20_168 p20_160

private noncomputable def v20_152 : Nat :=
  sevenBlock! data 8321 19 2 0 152 8 v20_160

private theorem p20_152 :
    Dense.pack ((data.drop 152).take 8) 8321 19 2 0 v20_160 = v20_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_152 : Dense.pack (data.drop 152) 8321 19 2 0 0 = v20_152 :=
  Dense.suffix (start := 152) (count := 8) q20_160 p20_152

private noncomputable def v20_144 : Nat :=
  sevenBlock! data 8321 19 2 0 144 8 v20_152

private theorem p20_144 :
    Dense.pack ((data.drop 144).take 8) 8321 19 2 0 v20_152 = v20_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_144 : Dense.pack (data.drop 144) 8321 19 2 0 0 = v20_144 :=
  Dense.suffix (start := 144) (count := 8) q20_152 p20_144

private noncomputable def v20_136 : Nat :=
  sevenBlock! data 8321 19 2 0 136 8 v20_144

private theorem p20_136 :
    Dense.pack ((data.drop 136).take 8) 8321 19 2 0 v20_144 = v20_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_136 : Dense.pack (data.drop 136) 8321 19 2 0 0 = v20_136 :=
  Dense.suffix (start := 136) (count := 8) q20_144 p20_136

private noncomputable def v20_128 : Nat :=
  sevenBlock! data 8321 19 2 0 128 8 v20_136

private theorem p20_128 :
    Dense.pack ((data.drop 128).take 8) 8321 19 2 0 v20_136 = v20_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_128 : Dense.pack (data.drop 128) 8321 19 2 0 0 = v20_128 :=
  Dense.suffix (start := 128) (count := 8) q20_136 p20_128

private noncomputable def v20_120 : Nat :=
  sevenBlock! data 8321 19 2 0 120 8 v20_128

private theorem p20_120 :
    Dense.pack ((data.drop 120).take 8) 8321 19 2 0 v20_128 = v20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_120 : Dense.pack (data.drop 120) 8321 19 2 0 0 = v20_120 :=
  Dense.suffix (start := 120) (count := 8) q20_128 p20_120

private noncomputable def v20_112 : Nat :=
  sevenBlock! data 8321 19 2 0 112 8 v20_120

private theorem p20_112 :
    Dense.pack ((data.drop 112).take 8) 8321 19 2 0 v20_120 = v20_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_112 : Dense.pack (data.drop 112) 8321 19 2 0 0 = v20_112 :=
  Dense.suffix (start := 112) (count := 8) q20_120 p20_112

private noncomputable def v20_104 : Nat :=
  sevenBlock! data 8321 19 2 0 104 8 v20_112

private theorem p20_104 :
    Dense.pack ((data.drop 104).take 8) 8321 19 2 0 v20_112 = v20_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_104 : Dense.pack (data.drop 104) 8321 19 2 0 0 = v20_104 :=
  Dense.suffix (start := 104) (count := 8) q20_112 p20_104

private noncomputable def v20_96 : Nat :=
  sevenBlock! data 8321 19 2 0 96 8 v20_104

private theorem p20_96 :
    Dense.pack ((data.drop 96).take 8) 8321 19 2 0 v20_104 = v20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_96 : Dense.pack (data.drop 96) 8321 19 2 0 0 = v20_96 :=
  Dense.suffix (start := 96) (count := 8) q20_104 p20_96

private noncomputable def v20_88 : Nat :=
  sevenBlock! data 8321 19 2 0 88 8 v20_96

private theorem p20_88 :
    Dense.pack ((data.drop 88).take 8) 8321 19 2 0 v20_96 = v20_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_88 : Dense.pack (data.drop 88) 8321 19 2 0 0 = v20_88 :=
  Dense.suffix (start := 88) (count := 8) q20_96 p20_88

private noncomputable def v20_80 : Nat :=
  sevenBlock! data 8321 19 2 0 80 8 v20_88

private theorem p20_80 :
    Dense.pack ((data.drop 80).take 8) 8321 19 2 0 v20_88 = v20_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_80 : Dense.pack (data.drop 80) 8321 19 2 0 0 = v20_80 :=
  Dense.suffix (start := 80) (count := 8) q20_88 p20_80

private noncomputable def v20_72 : Nat :=
  sevenBlock! data 8321 19 2 0 72 8 v20_80

private theorem p20_72 :
    Dense.pack ((data.drop 72).take 8) 8321 19 2 0 v20_80 = v20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_72 : Dense.pack (data.drop 72) 8321 19 2 0 0 = v20_72 :=
  Dense.suffix (start := 72) (count := 8) q20_80 p20_72

private noncomputable def v20_64 : Nat :=
  sevenBlock! data 8321 19 2 0 64 8 v20_72

private theorem p20_64 :
    Dense.pack ((data.drop 64).take 8) 8321 19 2 0 v20_72 = v20_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_64 : Dense.pack (data.drop 64) 8321 19 2 0 0 = v20_64 :=
  Dense.suffix (start := 64) (count := 8) q20_72 p20_64

private noncomputable def v20_56 : Nat :=
  sevenBlock! data 8321 19 2 0 56 8 v20_64

private theorem p20_56 :
    Dense.pack ((data.drop 56).take 8) 8321 19 2 0 v20_64 = v20_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_56 : Dense.pack (data.drop 56) 8321 19 2 0 0 = v20_56 :=
  Dense.suffix (start := 56) (count := 8) q20_64 p20_56

private noncomputable def v20_48 : Nat :=
  sevenBlock! data 8321 19 2 0 48 8 v20_56

private theorem p20_48 :
    Dense.pack ((data.drop 48).take 8) 8321 19 2 0 v20_56 = v20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_48 : Dense.pack (data.drop 48) 8321 19 2 0 0 = v20_48 :=
  Dense.suffix (start := 48) (count := 8) q20_56 p20_48

private noncomputable def v20_40 : Nat :=
  sevenBlock! data 8321 19 2 0 40 8 v20_48

private theorem p20_40 :
    Dense.pack ((data.drop 40).take 8) 8321 19 2 0 v20_48 = v20_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_40 : Dense.pack (data.drop 40) 8321 19 2 0 0 = v20_40 :=
  Dense.suffix (start := 40) (count := 8) q20_48 p20_40

private noncomputable def v20_32 : Nat :=
  sevenBlock! data 8321 19 2 0 32 8 v20_40

private theorem p20_32 :
    Dense.pack ((data.drop 32).take 8) 8321 19 2 0 v20_40 = v20_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_32 : Dense.pack (data.drop 32) 8321 19 2 0 0 = v20_32 :=
  Dense.suffix (start := 32) (count := 8) q20_40 p20_32

private noncomputable def v20_24 : Nat :=
  sevenBlock! data 8321 19 2 0 24 8 v20_32

private theorem p20_24 :
    Dense.pack ((data.drop 24).take 8) 8321 19 2 0 v20_32 = v20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_24 : Dense.pack (data.drop 24) 8321 19 2 0 0 = v20_24 :=
  Dense.suffix (start := 24) (count := 8) q20_32 p20_24

private noncomputable def v20_16 : Nat :=
  sevenBlock! data 8321 19 2 0 16 8 v20_24

private theorem p20_16 :
    Dense.pack ((data.drop 16).take 8) 8321 19 2 0 v20_24 = v20_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_16 : Dense.pack (data.drop 16) 8321 19 2 0 0 = v20_16 :=
  Dense.suffix (start := 16) (count := 8) q20_24 p20_16

private noncomputable def v20_8 : Nat :=
  sevenBlock! data 8321 19 2 0 8 8 v20_16

private theorem p20_8 :
    Dense.pack ((data.drop 8).take 8) 8321 19 2 0 v20_16 = v20_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_8 : Dense.pack (data.drop 8) 8321 19 2 0 0 = v20_8 :=
  Dense.suffix (start := 8) (count := 8) q20_16 p20_8

private theorem p20_0 : Dense.pack (data.take 8) 8321 19 2 0 v20_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed20 : Dense.widePack data 8321 19 2 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q20_8 p20_0

private noncomputable def v21_184 : Nat :=
  sevenBlock! data 8321 13 2 1 184 3 0

private theorem q21_184 : Dense.pack (data.drop 184) 8321 13 2 1 0 = v21_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v21_176 : Nat :=
  sevenBlock! data 8321 13 2 1 176 8 v21_184

private theorem p21_176 :
    Dense.pack ((data.drop 176).take 8) 8321 13 2 1 v21_184 = v21_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_176 : Dense.pack (data.drop 176) 8321 13 2 1 0 = v21_176 :=
  Dense.suffix (start := 176) (count := 8) q21_184 p21_176

private noncomputable def v21_168 : Nat :=
  sevenBlock! data 8321 13 2 1 168 8 v21_176

private theorem p21_168 :
    Dense.pack ((data.drop 168).take 8) 8321 13 2 1 v21_176 = v21_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_168 : Dense.pack (data.drop 168) 8321 13 2 1 0 = v21_168 :=
  Dense.suffix (start := 168) (count := 8) q21_176 p21_168

private noncomputable def v21_160 : Nat :=
  sevenBlock! data 8321 13 2 1 160 8 v21_168

private theorem p21_160 :
    Dense.pack ((data.drop 160).take 8) 8321 13 2 1 v21_168 = v21_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_160 : Dense.pack (data.drop 160) 8321 13 2 1 0 = v21_160 :=
  Dense.suffix (start := 160) (count := 8) q21_168 p21_160

private noncomputable def v21_152 : Nat :=
  sevenBlock! data 8321 13 2 1 152 8 v21_160

private theorem p21_152 :
    Dense.pack ((data.drop 152).take 8) 8321 13 2 1 v21_160 = v21_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_152 : Dense.pack (data.drop 152) 8321 13 2 1 0 = v21_152 :=
  Dense.suffix (start := 152) (count := 8) q21_160 p21_152

private noncomputable def v21_144 : Nat :=
  sevenBlock! data 8321 13 2 1 144 8 v21_152

private theorem p21_144 :
    Dense.pack ((data.drop 144).take 8) 8321 13 2 1 v21_152 = v21_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_144 : Dense.pack (data.drop 144) 8321 13 2 1 0 = v21_144 :=
  Dense.suffix (start := 144) (count := 8) q21_152 p21_144

private noncomputable def v21_136 : Nat :=
  sevenBlock! data 8321 13 2 1 136 8 v21_144

private theorem p21_136 :
    Dense.pack ((data.drop 136).take 8) 8321 13 2 1 v21_144 = v21_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_136 : Dense.pack (data.drop 136) 8321 13 2 1 0 = v21_136 :=
  Dense.suffix (start := 136) (count := 8) q21_144 p21_136

private noncomputable def v21_128 : Nat :=
  sevenBlock! data 8321 13 2 1 128 8 v21_136

private theorem p21_128 :
    Dense.pack ((data.drop 128).take 8) 8321 13 2 1 v21_136 = v21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_128 : Dense.pack (data.drop 128) 8321 13 2 1 0 = v21_128 :=
  Dense.suffix (start := 128) (count := 8) q21_136 p21_128

private noncomputable def v21_120 : Nat :=
  sevenBlock! data 8321 13 2 1 120 8 v21_128

private theorem p21_120 :
    Dense.pack ((data.drop 120).take 8) 8321 13 2 1 v21_128 = v21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_120 : Dense.pack (data.drop 120) 8321 13 2 1 0 = v21_120 :=
  Dense.suffix (start := 120) (count := 8) q21_128 p21_120

private noncomputable def v21_112 : Nat :=
  sevenBlock! data 8321 13 2 1 112 8 v21_120

private theorem p21_112 :
    Dense.pack ((data.drop 112).take 8) 8321 13 2 1 v21_120 = v21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_112 : Dense.pack (data.drop 112) 8321 13 2 1 0 = v21_112 :=
  Dense.suffix (start := 112) (count := 8) q21_120 p21_112

private noncomputable def v21_104 : Nat :=
  sevenBlock! data 8321 13 2 1 104 8 v21_112

private theorem p21_104 :
    Dense.pack ((data.drop 104).take 8) 8321 13 2 1 v21_112 = v21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_104 : Dense.pack (data.drop 104) 8321 13 2 1 0 = v21_104 :=
  Dense.suffix (start := 104) (count := 8) q21_112 p21_104

private noncomputable def v21_96 : Nat :=
  sevenBlock! data 8321 13 2 1 96 8 v21_104

private theorem p21_96 :
    Dense.pack ((data.drop 96).take 8) 8321 13 2 1 v21_104 = v21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_96 : Dense.pack (data.drop 96) 8321 13 2 1 0 = v21_96 :=
  Dense.suffix (start := 96) (count := 8) q21_104 p21_96

private noncomputable def v21_88 : Nat :=
  sevenBlock! data 8321 13 2 1 88 8 v21_96

private theorem p21_88 :
    Dense.pack ((data.drop 88).take 8) 8321 13 2 1 v21_96 = v21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_88 : Dense.pack (data.drop 88) 8321 13 2 1 0 = v21_88 :=
  Dense.suffix (start := 88) (count := 8) q21_96 p21_88

private noncomputable def v21_80 : Nat :=
  sevenBlock! data 8321 13 2 1 80 8 v21_88

private theorem p21_80 :
    Dense.pack ((data.drop 80).take 8) 8321 13 2 1 v21_88 = v21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_80 : Dense.pack (data.drop 80) 8321 13 2 1 0 = v21_80 :=
  Dense.suffix (start := 80) (count := 8) q21_88 p21_80

private noncomputable def v21_72 : Nat :=
  sevenBlock! data 8321 13 2 1 72 8 v21_80

private theorem p21_72 :
    Dense.pack ((data.drop 72).take 8) 8321 13 2 1 v21_80 = v21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_72 : Dense.pack (data.drop 72) 8321 13 2 1 0 = v21_72 :=
  Dense.suffix (start := 72) (count := 8) q21_80 p21_72

private noncomputable def v21_64 : Nat :=
  sevenBlock! data 8321 13 2 1 64 8 v21_72

private theorem p21_64 :
    Dense.pack ((data.drop 64).take 8) 8321 13 2 1 v21_72 = v21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_64 : Dense.pack (data.drop 64) 8321 13 2 1 0 = v21_64 :=
  Dense.suffix (start := 64) (count := 8) q21_72 p21_64

private noncomputable def v21_56 : Nat :=
  sevenBlock! data 8321 13 2 1 56 8 v21_64

private theorem p21_56 :
    Dense.pack ((data.drop 56).take 8) 8321 13 2 1 v21_64 = v21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_56 : Dense.pack (data.drop 56) 8321 13 2 1 0 = v21_56 :=
  Dense.suffix (start := 56) (count := 8) q21_64 p21_56

private noncomputable def v21_48 : Nat :=
  sevenBlock! data 8321 13 2 1 48 8 v21_56

private theorem p21_48 :
    Dense.pack ((data.drop 48).take 8) 8321 13 2 1 v21_56 = v21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_48 : Dense.pack (data.drop 48) 8321 13 2 1 0 = v21_48 :=
  Dense.suffix (start := 48) (count := 8) q21_56 p21_48

private noncomputable def v21_40 : Nat :=
  sevenBlock! data 8321 13 2 1 40 8 v21_48

private theorem p21_40 :
    Dense.pack ((data.drop 40).take 8) 8321 13 2 1 v21_48 = v21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_40 : Dense.pack (data.drop 40) 8321 13 2 1 0 = v21_40 :=
  Dense.suffix (start := 40) (count := 8) q21_48 p21_40

private noncomputable def v21_32 : Nat :=
  sevenBlock! data 8321 13 2 1 32 8 v21_40

private theorem p21_32 :
    Dense.pack ((data.drop 32).take 8) 8321 13 2 1 v21_40 = v21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_32 : Dense.pack (data.drop 32) 8321 13 2 1 0 = v21_32 :=
  Dense.suffix (start := 32) (count := 8) q21_40 p21_32

private noncomputable def v21_24 : Nat :=
  sevenBlock! data 8321 13 2 1 24 8 v21_32

private theorem p21_24 :
    Dense.pack ((data.drop 24).take 8) 8321 13 2 1 v21_32 = v21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_24 : Dense.pack (data.drop 24) 8321 13 2 1 0 = v21_24 :=
  Dense.suffix (start := 24) (count := 8) q21_32 p21_24

private noncomputable def v21_16 : Nat :=
  sevenBlock! data 8321 13 2 1 16 8 v21_24

private theorem p21_16 :
    Dense.pack ((data.drop 16).take 8) 8321 13 2 1 v21_24 = v21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_16 : Dense.pack (data.drop 16) 8321 13 2 1 0 = v21_16 :=
  Dense.suffix (start := 16) (count := 8) q21_24 p21_16

private noncomputable def v21_8 : Nat :=
  sevenBlock! data 8321 13 2 1 8 8 v21_16

private theorem p21_8 :
    Dense.pack ((data.drop 8).take 8) 8321 13 2 1 v21_16 = v21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_8 : Dense.pack (data.drop 8) 8321 13 2 1 0 = v21_8 :=
  Dense.suffix (start := 8) (count := 8) q21_16 p21_8

private theorem p21_0 : Dense.pack (data.take 8) 8321 13 2 1 v21_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed21 : Dense.widePack data 8321 13 2 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q21_8 p21_0

private noncomputable def v22_184 : Nat :=
  sevenBlock! data 8321 35 2 2 184 3 0

private theorem q22_184 : Dense.pack (data.drop 184) 8321 35 2 2 0 = v22_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v22_176 : Nat :=
  sevenBlock! data 8321 35 2 2 176 8 v22_184

private theorem p22_176 :
    Dense.pack ((data.drop 176).take 8) 8321 35 2 2 v22_184 = v22_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_176 : Dense.pack (data.drop 176) 8321 35 2 2 0 = v22_176 :=
  Dense.suffix (start := 176) (count := 8) q22_184 p22_176

private noncomputable def v22_168 : Nat :=
  sevenBlock! data 8321 35 2 2 168 8 v22_176

private theorem p22_168 :
    Dense.pack ((data.drop 168).take 8) 8321 35 2 2 v22_176 = v22_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_168 : Dense.pack (data.drop 168) 8321 35 2 2 0 = v22_168 :=
  Dense.suffix (start := 168) (count := 8) q22_176 p22_168

private noncomputable def v22_160 : Nat :=
  sevenBlock! data 8321 35 2 2 160 8 v22_168

private theorem p22_160 :
    Dense.pack ((data.drop 160).take 8) 8321 35 2 2 v22_168 = v22_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_160 : Dense.pack (data.drop 160) 8321 35 2 2 0 = v22_160 :=
  Dense.suffix (start := 160) (count := 8) q22_168 p22_160

private noncomputable def v22_152 : Nat :=
  sevenBlock! data 8321 35 2 2 152 8 v22_160

private theorem p22_152 :
    Dense.pack ((data.drop 152).take 8) 8321 35 2 2 v22_160 = v22_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_152 : Dense.pack (data.drop 152) 8321 35 2 2 0 = v22_152 :=
  Dense.suffix (start := 152) (count := 8) q22_160 p22_152

private noncomputable def v22_144 : Nat :=
  sevenBlock! data 8321 35 2 2 144 8 v22_152

private theorem p22_144 :
    Dense.pack ((data.drop 144).take 8) 8321 35 2 2 v22_152 = v22_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_144 : Dense.pack (data.drop 144) 8321 35 2 2 0 = v22_144 :=
  Dense.suffix (start := 144) (count := 8) q22_152 p22_144

private noncomputable def v22_136 : Nat :=
  sevenBlock! data 8321 35 2 2 136 8 v22_144

private theorem p22_136 :
    Dense.pack ((data.drop 136).take 8) 8321 35 2 2 v22_144 = v22_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_136 : Dense.pack (data.drop 136) 8321 35 2 2 0 = v22_136 :=
  Dense.suffix (start := 136) (count := 8) q22_144 p22_136

private noncomputable def v22_128 : Nat :=
  sevenBlock! data 8321 35 2 2 128 8 v22_136

private theorem p22_128 :
    Dense.pack ((data.drop 128).take 8) 8321 35 2 2 v22_136 = v22_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_128 : Dense.pack (data.drop 128) 8321 35 2 2 0 = v22_128 :=
  Dense.suffix (start := 128) (count := 8) q22_136 p22_128

private noncomputable def v22_120 : Nat :=
  sevenBlock! data 8321 35 2 2 120 8 v22_128

private theorem p22_120 :
    Dense.pack ((data.drop 120).take 8) 8321 35 2 2 v22_128 = v22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_120 : Dense.pack (data.drop 120) 8321 35 2 2 0 = v22_120 :=
  Dense.suffix (start := 120) (count := 8) q22_128 p22_120

private noncomputable def v22_112 : Nat :=
  sevenBlock! data 8321 35 2 2 112 8 v22_120

private theorem p22_112 :
    Dense.pack ((data.drop 112).take 8) 8321 35 2 2 v22_120 = v22_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_112 : Dense.pack (data.drop 112) 8321 35 2 2 0 = v22_112 :=
  Dense.suffix (start := 112) (count := 8) q22_120 p22_112

private noncomputable def v22_104 : Nat :=
  sevenBlock! data 8321 35 2 2 104 8 v22_112

private theorem p22_104 :
    Dense.pack ((data.drop 104).take 8) 8321 35 2 2 v22_112 = v22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_104 : Dense.pack (data.drop 104) 8321 35 2 2 0 = v22_104 :=
  Dense.suffix (start := 104) (count := 8) q22_112 p22_104

private noncomputable def v22_96 : Nat :=
  sevenBlock! data 8321 35 2 2 96 8 v22_104

private theorem p22_96 :
    Dense.pack ((data.drop 96).take 8) 8321 35 2 2 v22_104 = v22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_96 : Dense.pack (data.drop 96) 8321 35 2 2 0 = v22_96 :=
  Dense.suffix (start := 96) (count := 8) q22_104 p22_96

private noncomputable def v22_88 : Nat :=
  sevenBlock! data 8321 35 2 2 88 8 v22_96

private theorem p22_88 :
    Dense.pack ((data.drop 88).take 8) 8321 35 2 2 v22_96 = v22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_88 : Dense.pack (data.drop 88) 8321 35 2 2 0 = v22_88 :=
  Dense.suffix (start := 88) (count := 8) q22_96 p22_88

private noncomputable def v22_80 : Nat :=
  sevenBlock! data 8321 35 2 2 80 8 v22_88

private theorem p22_80 :
    Dense.pack ((data.drop 80).take 8) 8321 35 2 2 v22_88 = v22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_80 : Dense.pack (data.drop 80) 8321 35 2 2 0 = v22_80 :=
  Dense.suffix (start := 80) (count := 8) q22_88 p22_80

private noncomputable def v22_72 : Nat :=
  sevenBlock! data 8321 35 2 2 72 8 v22_80

private theorem p22_72 :
    Dense.pack ((data.drop 72).take 8) 8321 35 2 2 v22_80 = v22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_72 : Dense.pack (data.drop 72) 8321 35 2 2 0 = v22_72 :=
  Dense.suffix (start := 72) (count := 8) q22_80 p22_72

private noncomputable def v22_64 : Nat :=
  sevenBlock! data 8321 35 2 2 64 8 v22_72

private theorem p22_64 :
    Dense.pack ((data.drop 64).take 8) 8321 35 2 2 v22_72 = v22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_64 : Dense.pack (data.drop 64) 8321 35 2 2 0 = v22_64 :=
  Dense.suffix (start := 64) (count := 8) q22_72 p22_64

private noncomputable def v22_56 : Nat :=
  sevenBlock! data 8321 35 2 2 56 8 v22_64

private theorem p22_56 :
    Dense.pack ((data.drop 56).take 8) 8321 35 2 2 v22_64 = v22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_56 : Dense.pack (data.drop 56) 8321 35 2 2 0 = v22_56 :=
  Dense.suffix (start := 56) (count := 8) q22_64 p22_56

private noncomputable def v22_48 : Nat :=
  sevenBlock! data 8321 35 2 2 48 8 v22_56

private theorem p22_48 :
    Dense.pack ((data.drop 48).take 8) 8321 35 2 2 v22_56 = v22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_48 : Dense.pack (data.drop 48) 8321 35 2 2 0 = v22_48 :=
  Dense.suffix (start := 48) (count := 8) q22_56 p22_48

private noncomputable def v22_40 : Nat :=
  sevenBlock! data 8321 35 2 2 40 8 v22_48

private theorem p22_40 :
    Dense.pack ((data.drop 40).take 8) 8321 35 2 2 v22_48 = v22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_40 : Dense.pack (data.drop 40) 8321 35 2 2 0 = v22_40 :=
  Dense.suffix (start := 40) (count := 8) q22_48 p22_40

private noncomputable def v22_32 : Nat :=
  sevenBlock! data 8321 35 2 2 32 8 v22_40

private theorem p22_32 :
    Dense.pack ((data.drop 32).take 8) 8321 35 2 2 v22_40 = v22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_32 : Dense.pack (data.drop 32) 8321 35 2 2 0 = v22_32 :=
  Dense.suffix (start := 32) (count := 8) q22_40 p22_32

private noncomputable def v22_24 : Nat :=
  sevenBlock! data 8321 35 2 2 24 8 v22_32

private theorem p22_24 :
    Dense.pack ((data.drop 24).take 8) 8321 35 2 2 v22_32 = v22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_24 : Dense.pack (data.drop 24) 8321 35 2 2 0 = v22_24 :=
  Dense.suffix (start := 24) (count := 8) q22_32 p22_24

private noncomputable def v22_16 : Nat :=
  sevenBlock! data 8321 35 2 2 16 8 v22_24

private theorem p22_16 :
    Dense.pack ((data.drop 16).take 8) 8321 35 2 2 v22_24 = v22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_16 : Dense.pack (data.drop 16) 8321 35 2 2 0 = v22_16 :=
  Dense.suffix (start := 16) (count := 8) q22_24 p22_16

private noncomputable def v22_8 : Nat :=
  sevenBlock! data 8321 35 2 2 8 8 v22_16

private theorem p22_8 :
    Dense.pack ((data.drop 8).take 8) 8321 35 2 2 v22_16 = v22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_8 : Dense.pack (data.drop 8) 8321 35 2 2 0 = v22_8 :=
  Dense.suffix (start := 8) (count := 8) q22_16 p22_8

private theorem p22_0 : Dense.pack (data.take 8) 8321 35 2 2 v22_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed22 : Dense.widePack data 8321 35 2 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q22_8 p22_0

private noncomputable def v23_184 : Nat :=
  sevenBlock! data 8321 28 2 3 184 3 0

private theorem q23_184 : Dense.pack (data.drop 184) 8321 28 2 3 0 = v23_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v23_176 : Nat :=
  sevenBlock! data 8321 28 2 3 176 8 v23_184

private theorem p23_176 :
    Dense.pack ((data.drop 176).take 8) 8321 28 2 3 v23_184 = v23_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_176 : Dense.pack (data.drop 176) 8321 28 2 3 0 = v23_176 :=
  Dense.suffix (start := 176) (count := 8) q23_184 p23_176

private noncomputable def v23_168 : Nat :=
  sevenBlock! data 8321 28 2 3 168 8 v23_176

private theorem p23_168 :
    Dense.pack ((data.drop 168).take 8) 8321 28 2 3 v23_176 = v23_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_168 : Dense.pack (data.drop 168) 8321 28 2 3 0 = v23_168 :=
  Dense.suffix (start := 168) (count := 8) q23_176 p23_168

private noncomputable def v23_160 : Nat :=
  sevenBlock! data 8321 28 2 3 160 8 v23_168

private theorem p23_160 :
    Dense.pack ((data.drop 160).take 8) 8321 28 2 3 v23_168 = v23_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_160 : Dense.pack (data.drop 160) 8321 28 2 3 0 = v23_160 :=
  Dense.suffix (start := 160) (count := 8) q23_168 p23_160

private noncomputable def v23_152 : Nat :=
  sevenBlock! data 8321 28 2 3 152 8 v23_160

private theorem p23_152 :
    Dense.pack ((data.drop 152).take 8) 8321 28 2 3 v23_160 = v23_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_152 : Dense.pack (data.drop 152) 8321 28 2 3 0 = v23_152 :=
  Dense.suffix (start := 152) (count := 8) q23_160 p23_152

private noncomputable def v23_144 : Nat :=
  sevenBlock! data 8321 28 2 3 144 8 v23_152

private theorem p23_144 :
    Dense.pack ((data.drop 144).take 8) 8321 28 2 3 v23_152 = v23_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_144 : Dense.pack (data.drop 144) 8321 28 2 3 0 = v23_144 :=
  Dense.suffix (start := 144) (count := 8) q23_152 p23_144

private noncomputable def v23_136 : Nat :=
  sevenBlock! data 8321 28 2 3 136 8 v23_144

private theorem p23_136 :
    Dense.pack ((data.drop 136).take 8) 8321 28 2 3 v23_144 = v23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_136 : Dense.pack (data.drop 136) 8321 28 2 3 0 = v23_136 :=
  Dense.suffix (start := 136) (count := 8) q23_144 p23_136

private noncomputable def v23_128 : Nat :=
  sevenBlock! data 8321 28 2 3 128 8 v23_136

private theorem p23_128 :
    Dense.pack ((data.drop 128).take 8) 8321 28 2 3 v23_136 = v23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_128 : Dense.pack (data.drop 128) 8321 28 2 3 0 = v23_128 :=
  Dense.suffix (start := 128) (count := 8) q23_136 p23_128

private noncomputable def v23_120 : Nat :=
  sevenBlock! data 8321 28 2 3 120 8 v23_128

private theorem p23_120 :
    Dense.pack ((data.drop 120).take 8) 8321 28 2 3 v23_128 = v23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_120 : Dense.pack (data.drop 120) 8321 28 2 3 0 = v23_120 :=
  Dense.suffix (start := 120) (count := 8) q23_128 p23_120

private noncomputable def v23_112 : Nat :=
  sevenBlock! data 8321 28 2 3 112 8 v23_120

private theorem p23_112 :
    Dense.pack ((data.drop 112).take 8) 8321 28 2 3 v23_120 = v23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_112 : Dense.pack (data.drop 112) 8321 28 2 3 0 = v23_112 :=
  Dense.suffix (start := 112) (count := 8) q23_120 p23_112

private noncomputable def v23_104 : Nat :=
  sevenBlock! data 8321 28 2 3 104 8 v23_112

private theorem p23_104 :
    Dense.pack ((data.drop 104).take 8) 8321 28 2 3 v23_112 = v23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_104 : Dense.pack (data.drop 104) 8321 28 2 3 0 = v23_104 :=
  Dense.suffix (start := 104) (count := 8) q23_112 p23_104

private noncomputable def v23_96 : Nat :=
  sevenBlock! data 8321 28 2 3 96 8 v23_104

private theorem p23_96 :
    Dense.pack ((data.drop 96).take 8) 8321 28 2 3 v23_104 = v23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_96 : Dense.pack (data.drop 96) 8321 28 2 3 0 = v23_96 :=
  Dense.suffix (start := 96) (count := 8) q23_104 p23_96

private noncomputable def v23_88 : Nat :=
  sevenBlock! data 8321 28 2 3 88 8 v23_96

private theorem p23_88 :
    Dense.pack ((data.drop 88).take 8) 8321 28 2 3 v23_96 = v23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_88 : Dense.pack (data.drop 88) 8321 28 2 3 0 = v23_88 :=
  Dense.suffix (start := 88) (count := 8) q23_96 p23_88

private noncomputable def v23_80 : Nat :=
  sevenBlock! data 8321 28 2 3 80 8 v23_88

private theorem p23_80 :
    Dense.pack ((data.drop 80).take 8) 8321 28 2 3 v23_88 = v23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_80 : Dense.pack (data.drop 80) 8321 28 2 3 0 = v23_80 :=
  Dense.suffix (start := 80) (count := 8) q23_88 p23_80

private noncomputable def v23_72 : Nat :=
  sevenBlock! data 8321 28 2 3 72 8 v23_80

private theorem p23_72 :
    Dense.pack ((data.drop 72).take 8) 8321 28 2 3 v23_80 = v23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_72 : Dense.pack (data.drop 72) 8321 28 2 3 0 = v23_72 :=
  Dense.suffix (start := 72) (count := 8) q23_80 p23_72

private noncomputable def v23_64 : Nat :=
  sevenBlock! data 8321 28 2 3 64 8 v23_72

private theorem p23_64 :
    Dense.pack ((data.drop 64).take 8) 8321 28 2 3 v23_72 = v23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_64 : Dense.pack (data.drop 64) 8321 28 2 3 0 = v23_64 :=
  Dense.suffix (start := 64) (count := 8) q23_72 p23_64

private noncomputable def v23_56 : Nat :=
  sevenBlock! data 8321 28 2 3 56 8 v23_64

private theorem p23_56 :
    Dense.pack ((data.drop 56).take 8) 8321 28 2 3 v23_64 = v23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_56 : Dense.pack (data.drop 56) 8321 28 2 3 0 = v23_56 :=
  Dense.suffix (start := 56) (count := 8) q23_64 p23_56

private noncomputable def v23_48 : Nat :=
  sevenBlock! data 8321 28 2 3 48 8 v23_56

private theorem p23_48 :
    Dense.pack ((data.drop 48).take 8) 8321 28 2 3 v23_56 = v23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_48 : Dense.pack (data.drop 48) 8321 28 2 3 0 = v23_48 :=
  Dense.suffix (start := 48) (count := 8) q23_56 p23_48

private noncomputable def v23_40 : Nat :=
  sevenBlock! data 8321 28 2 3 40 8 v23_48

private theorem p23_40 :
    Dense.pack ((data.drop 40).take 8) 8321 28 2 3 v23_48 = v23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_40 : Dense.pack (data.drop 40) 8321 28 2 3 0 = v23_40 :=
  Dense.suffix (start := 40) (count := 8) q23_48 p23_40

private noncomputable def v23_32 : Nat :=
  sevenBlock! data 8321 28 2 3 32 8 v23_40

private theorem p23_32 :
    Dense.pack ((data.drop 32).take 8) 8321 28 2 3 v23_40 = v23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_32 : Dense.pack (data.drop 32) 8321 28 2 3 0 = v23_32 :=
  Dense.suffix (start := 32) (count := 8) q23_40 p23_32

private noncomputable def v23_24 : Nat :=
  sevenBlock! data 8321 28 2 3 24 8 v23_32

private theorem p23_24 :
    Dense.pack ((data.drop 24).take 8) 8321 28 2 3 v23_32 = v23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_24 : Dense.pack (data.drop 24) 8321 28 2 3 0 = v23_24 :=
  Dense.suffix (start := 24) (count := 8) q23_32 p23_24

private noncomputable def v23_16 : Nat :=
  sevenBlock! data 8321 28 2 3 16 8 v23_24

private theorem p23_16 :
    Dense.pack ((data.drop 16).take 8) 8321 28 2 3 v23_24 = v23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_16 : Dense.pack (data.drop 16) 8321 28 2 3 0 = v23_16 :=
  Dense.suffix (start := 16) (count := 8) q23_24 p23_16

private noncomputable def v23_8 : Nat :=
  sevenBlock! data 8321 28 2 3 8 8 v23_16

private theorem p23_8 :
    Dense.pack ((data.drop 8).take 8) 8321 28 2 3 v23_16 = v23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_8 : Dense.pack (data.drop 8) 8321 28 2 3 0 = v23_8 :=
  Dense.suffix (start := 8) (count := 8) q23_16 p23_8

private theorem p23_0 : Dense.pack (data.take 8) 8321 28 2 3 v23_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed23 : Dense.widePack data 8321 28 2 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q23_8 p23_0

private noncomputable def v24_184 : Nat :=
  sevenBlock! data 8321 32 2 4 184 3 0

private theorem q24_184 : Dense.pack (data.drop 184) 8321 32 2 4 0 = v24_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v24_176 : Nat :=
  sevenBlock! data 8321 32 2 4 176 8 v24_184

private theorem p24_176 :
    Dense.pack ((data.drop 176).take 8) 8321 32 2 4 v24_184 = v24_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_176 : Dense.pack (data.drop 176) 8321 32 2 4 0 = v24_176 :=
  Dense.suffix (start := 176) (count := 8) q24_184 p24_176

private noncomputable def v24_168 : Nat :=
  sevenBlock! data 8321 32 2 4 168 8 v24_176

private theorem p24_168 :
    Dense.pack ((data.drop 168).take 8) 8321 32 2 4 v24_176 = v24_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_168 : Dense.pack (data.drop 168) 8321 32 2 4 0 = v24_168 :=
  Dense.suffix (start := 168) (count := 8) q24_176 p24_168

private noncomputable def v24_160 : Nat :=
  sevenBlock! data 8321 32 2 4 160 8 v24_168

private theorem p24_160 :
    Dense.pack ((data.drop 160).take 8) 8321 32 2 4 v24_168 = v24_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_160 : Dense.pack (data.drop 160) 8321 32 2 4 0 = v24_160 :=
  Dense.suffix (start := 160) (count := 8) q24_168 p24_160

private noncomputable def v24_152 : Nat :=
  sevenBlock! data 8321 32 2 4 152 8 v24_160

private theorem p24_152 :
    Dense.pack ((data.drop 152).take 8) 8321 32 2 4 v24_160 = v24_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_152 : Dense.pack (data.drop 152) 8321 32 2 4 0 = v24_152 :=
  Dense.suffix (start := 152) (count := 8) q24_160 p24_152

private noncomputable def v24_144 : Nat :=
  sevenBlock! data 8321 32 2 4 144 8 v24_152

private theorem p24_144 :
    Dense.pack ((data.drop 144).take 8) 8321 32 2 4 v24_152 = v24_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_144 : Dense.pack (data.drop 144) 8321 32 2 4 0 = v24_144 :=
  Dense.suffix (start := 144) (count := 8) q24_152 p24_144

private noncomputable def v24_136 : Nat :=
  sevenBlock! data 8321 32 2 4 136 8 v24_144

private theorem p24_136 :
    Dense.pack ((data.drop 136).take 8) 8321 32 2 4 v24_144 = v24_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_136 : Dense.pack (data.drop 136) 8321 32 2 4 0 = v24_136 :=
  Dense.suffix (start := 136) (count := 8) q24_144 p24_136

private noncomputable def v24_128 : Nat :=
  sevenBlock! data 8321 32 2 4 128 8 v24_136

private theorem p24_128 :
    Dense.pack ((data.drop 128).take 8) 8321 32 2 4 v24_136 = v24_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_128 : Dense.pack (data.drop 128) 8321 32 2 4 0 = v24_128 :=
  Dense.suffix (start := 128) (count := 8) q24_136 p24_128

private noncomputable def v24_120 : Nat :=
  sevenBlock! data 8321 32 2 4 120 8 v24_128

private theorem p24_120 :
    Dense.pack ((data.drop 120).take 8) 8321 32 2 4 v24_128 = v24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_120 : Dense.pack (data.drop 120) 8321 32 2 4 0 = v24_120 :=
  Dense.suffix (start := 120) (count := 8) q24_128 p24_120

private noncomputable def v24_112 : Nat :=
  sevenBlock! data 8321 32 2 4 112 8 v24_120

private theorem p24_112 :
    Dense.pack ((data.drop 112).take 8) 8321 32 2 4 v24_120 = v24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_112 : Dense.pack (data.drop 112) 8321 32 2 4 0 = v24_112 :=
  Dense.suffix (start := 112) (count := 8) q24_120 p24_112

private noncomputable def v24_104 : Nat :=
  sevenBlock! data 8321 32 2 4 104 8 v24_112

private theorem p24_104 :
    Dense.pack ((data.drop 104).take 8) 8321 32 2 4 v24_112 = v24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_104 : Dense.pack (data.drop 104) 8321 32 2 4 0 = v24_104 :=
  Dense.suffix (start := 104) (count := 8) q24_112 p24_104

private noncomputable def v24_96 : Nat :=
  sevenBlock! data 8321 32 2 4 96 8 v24_104

private theorem p24_96 :
    Dense.pack ((data.drop 96).take 8) 8321 32 2 4 v24_104 = v24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_96 : Dense.pack (data.drop 96) 8321 32 2 4 0 = v24_96 :=
  Dense.suffix (start := 96) (count := 8) q24_104 p24_96

private noncomputable def v24_88 : Nat :=
  sevenBlock! data 8321 32 2 4 88 8 v24_96

private theorem p24_88 :
    Dense.pack ((data.drop 88).take 8) 8321 32 2 4 v24_96 = v24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_88 : Dense.pack (data.drop 88) 8321 32 2 4 0 = v24_88 :=
  Dense.suffix (start := 88) (count := 8) q24_96 p24_88

private noncomputable def v24_80 : Nat :=
  sevenBlock! data 8321 32 2 4 80 8 v24_88

private theorem p24_80 :
    Dense.pack ((data.drop 80).take 8) 8321 32 2 4 v24_88 = v24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_80 : Dense.pack (data.drop 80) 8321 32 2 4 0 = v24_80 :=
  Dense.suffix (start := 80) (count := 8) q24_88 p24_80

private noncomputable def v24_72 : Nat :=
  sevenBlock! data 8321 32 2 4 72 8 v24_80

private theorem p24_72 :
    Dense.pack ((data.drop 72).take 8) 8321 32 2 4 v24_80 = v24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_72 : Dense.pack (data.drop 72) 8321 32 2 4 0 = v24_72 :=
  Dense.suffix (start := 72) (count := 8) q24_80 p24_72

private noncomputable def v24_64 : Nat :=
  sevenBlock! data 8321 32 2 4 64 8 v24_72

private theorem p24_64 :
    Dense.pack ((data.drop 64).take 8) 8321 32 2 4 v24_72 = v24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_64 : Dense.pack (data.drop 64) 8321 32 2 4 0 = v24_64 :=
  Dense.suffix (start := 64) (count := 8) q24_72 p24_64

private noncomputable def v24_56 : Nat :=
  sevenBlock! data 8321 32 2 4 56 8 v24_64

private theorem p24_56 :
    Dense.pack ((data.drop 56).take 8) 8321 32 2 4 v24_64 = v24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_56 : Dense.pack (data.drop 56) 8321 32 2 4 0 = v24_56 :=
  Dense.suffix (start := 56) (count := 8) q24_64 p24_56

private noncomputable def v24_48 : Nat :=
  sevenBlock! data 8321 32 2 4 48 8 v24_56

private theorem p24_48 :
    Dense.pack ((data.drop 48).take 8) 8321 32 2 4 v24_56 = v24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_48 : Dense.pack (data.drop 48) 8321 32 2 4 0 = v24_48 :=
  Dense.suffix (start := 48) (count := 8) q24_56 p24_48

private noncomputable def v24_40 : Nat :=
  sevenBlock! data 8321 32 2 4 40 8 v24_48

private theorem p24_40 :
    Dense.pack ((data.drop 40).take 8) 8321 32 2 4 v24_48 = v24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_40 : Dense.pack (data.drop 40) 8321 32 2 4 0 = v24_40 :=
  Dense.suffix (start := 40) (count := 8) q24_48 p24_40

private noncomputable def v24_32 : Nat :=
  sevenBlock! data 8321 32 2 4 32 8 v24_40

private theorem p24_32 :
    Dense.pack ((data.drop 32).take 8) 8321 32 2 4 v24_40 = v24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_32 : Dense.pack (data.drop 32) 8321 32 2 4 0 = v24_32 :=
  Dense.suffix (start := 32) (count := 8) q24_40 p24_32

private noncomputable def v24_24 : Nat :=
  sevenBlock! data 8321 32 2 4 24 8 v24_32

private theorem p24_24 :
    Dense.pack ((data.drop 24).take 8) 8321 32 2 4 v24_32 = v24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_24 : Dense.pack (data.drop 24) 8321 32 2 4 0 = v24_24 :=
  Dense.suffix (start := 24) (count := 8) q24_32 p24_24

private noncomputable def v24_16 : Nat :=
  sevenBlock! data 8321 32 2 4 16 8 v24_24

private theorem p24_16 :
    Dense.pack ((data.drop 16).take 8) 8321 32 2 4 v24_24 = v24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_16 : Dense.pack (data.drop 16) 8321 32 2 4 0 = v24_16 :=
  Dense.suffix (start := 16) (count := 8) q24_24 p24_16

private noncomputable def v24_8 : Nat :=
  sevenBlock! data 8321 32 2 4 8 8 v24_16

private theorem p24_8 :
    Dense.pack ((data.drop 8).take 8) 8321 32 2 4 v24_16 = v24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_8 : Dense.pack (data.drop 8) 8321 32 2 4 0 = v24_8 :=
  Dense.suffix (start := 8) (count := 8) q24_16 p24_8

private theorem p24_0 : Dense.pack (data.take 8) 8321 32 2 4 v24_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed24 : Dense.widePack data 8321 32 2 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q24_8 p24_0

private noncomputable def v25_184 : Nat :=
  sevenBlock! data 8321 35 2 5 184 3 0

private theorem q25_184 : Dense.pack (data.drop 184) 8321 35 2 5 0 = v25_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v25_176 : Nat :=
  sevenBlock! data 8321 35 2 5 176 8 v25_184

private theorem p25_176 :
    Dense.pack ((data.drop 176).take 8) 8321 35 2 5 v25_184 = v25_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_176 : Dense.pack (data.drop 176) 8321 35 2 5 0 = v25_176 :=
  Dense.suffix (start := 176) (count := 8) q25_184 p25_176

private noncomputable def v25_168 : Nat :=
  sevenBlock! data 8321 35 2 5 168 8 v25_176

private theorem p25_168 :
    Dense.pack ((data.drop 168).take 8) 8321 35 2 5 v25_176 = v25_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_168 : Dense.pack (data.drop 168) 8321 35 2 5 0 = v25_168 :=
  Dense.suffix (start := 168) (count := 8) q25_176 p25_168

private noncomputable def v25_160 : Nat :=
  sevenBlock! data 8321 35 2 5 160 8 v25_168

private theorem p25_160 :
    Dense.pack ((data.drop 160).take 8) 8321 35 2 5 v25_168 = v25_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_160 : Dense.pack (data.drop 160) 8321 35 2 5 0 = v25_160 :=
  Dense.suffix (start := 160) (count := 8) q25_168 p25_160

private noncomputable def v25_152 : Nat :=
  sevenBlock! data 8321 35 2 5 152 8 v25_160

private theorem p25_152 :
    Dense.pack ((data.drop 152).take 8) 8321 35 2 5 v25_160 = v25_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_152 : Dense.pack (data.drop 152) 8321 35 2 5 0 = v25_152 :=
  Dense.suffix (start := 152) (count := 8) q25_160 p25_152

private noncomputable def v25_144 : Nat :=
  sevenBlock! data 8321 35 2 5 144 8 v25_152

private theorem p25_144 :
    Dense.pack ((data.drop 144).take 8) 8321 35 2 5 v25_152 = v25_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_144 : Dense.pack (data.drop 144) 8321 35 2 5 0 = v25_144 :=
  Dense.suffix (start := 144) (count := 8) q25_152 p25_144

private noncomputable def v25_136 : Nat :=
  sevenBlock! data 8321 35 2 5 136 8 v25_144

private theorem p25_136 :
    Dense.pack ((data.drop 136).take 8) 8321 35 2 5 v25_144 = v25_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_136 : Dense.pack (data.drop 136) 8321 35 2 5 0 = v25_136 :=
  Dense.suffix (start := 136) (count := 8) q25_144 p25_136

private noncomputable def v25_128 : Nat :=
  sevenBlock! data 8321 35 2 5 128 8 v25_136

private theorem p25_128 :
    Dense.pack ((data.drop 128).take 8) 8321 35 2 5 v25_136 = v25_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_128 : Dense.pack (data.drop 128) 8321 35 2 5 0 = v25_128 :=
  Dense.suffix (start := 128) (count := 8) q25_136 p25_128

private noncomputable def v25_120 : Nat :=
  sevenBlock! data 8321 35 2 5 120 8 v25_128

private theorem p25_120 :
    Dense.pack ((data.drop 120).take 8) 8321 35 2 5 v25_128 = v25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_120 : Dense.pack (data.drop 120) 8321 35 2 5 0 = v25_120 :=
  Dense.suffix (start := 120) (count := 8) q25_128 p25_120

private noncomputable def v25_112 : Nat :=
  sevenBlock! data 8321 35 2 5 112 8 v25_120

private theorem p25_112 :
    Dense.pack ((data.drop 112).take 8) 8321 35 2 5 v25_120 = v25_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_112 : Dense.pack (data.drop 112) 8321 35 2 5 0 = v25_112 :=
  Dense.suffix (start := 112) (count := 8) q25_120 p25_112

private noncomputable def v25_104 : Nat :=
  sevenBlock! data 8321 35 2 5 104 8 v25_112

private theorem p25_104 :
    Dense.pack ((data.drop 104).take 8) 8321 35 2 5 v25_112 = v25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_104 : Dense.pack (data.drop 104) 8321 35 2 5 0 = v25_104 :=
  Dense.suffix (start := 104) (count := 8) q25_112 p25_104

private noncomputable def v25_96 : Nat :=
  sevenBlock! data 8321 35 2 5 96 8 v25_104

private theorem p25_96 :
    Dense.pack ((data.drop 96).take 8) 8321 35 2 5 v25_104 = v25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_96 : Dense.pack (data.drop 96) 8321 35 2 5 0 = v25_96 :=
  Dense.suffix (start := 96) (count := 8) q25_104 p25_96

private noncomputable def v25_88 : Nat :=
  sevenBlock! data 8321 35 2 5 88 8 v25_96

private theorem p25_88 :
    Dense.pack ((data.drop 88).take 8) 8321 35 2 5 v25_96 = v25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_88 : Dense.pack (data.drop 88) 8321 35 2 5 0 = v25_88 :=
  Dense.suffix (start := 88) (count := 8) q25_96 p25_88

private noncomputable def v25_80 : Nat :=
  sevenBlock! data 8321 35 2 5 80 8 v25_88

private theorem p25_80 :
    Dense.pack ((data.drop 80).take 8) 8321 35 2 5 v25_88 = v25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_80 : Dense.pack (data.drop 80) 8321 35 2 5 0 = v25_80 :=
  Dense.suffix (start := 80) (count := 8) q25_88 p25_80

private noncomputable def v25_72 : Nat :=
  sevenBlock! data 8321 35 2 5 72 8 v25_80

private theorem p25_72 :
    Dense.pack ((data.drop 72).take 8) 8321 35 2 5 v25_80 = v25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_72 : Dense.pack (data.drop 72) 8321 35 2 5 0 = v25_72 :=
  Dense.suffix (start := 72) (count := 8) q25_80 p25_72

private noncomputable def v25_64 : Nat :=
  sevenBlock! data 8321 35 2 5 64 8 v25_72

private theorem p25_64 :
    Dense.pack ((data.drop 64).take 8) 8321 35 2 5 v25_72 = v25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_64 : Dense.pack (data.drop 64) 8321 35 2 5 0 = v25_64 :=
  Dense.suffix (start := 64) (count := 8) q25_72 p25_64

private noncomputable def v25_56 : Nat :=
  sevenBlock! data 8321 35 2 5 56 8 v25_64

private theorem p25_56 :
    Dense.pack ((data.drop 56).take 8) 8321 35 2 5 v25_64 = v25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_56 : Dense.pack (data.drop 56) 8321 35 2 5 0 = v25_56 :=
  Dense.suffix (start := 56) (count := 8) q25_64 p25_56

private noncomputable def v25_48 : Nat :=
  sevenBlock! data 8321 35 2 5 48 8 v25_56

private theorem p25_48 :
    Dense.pack ((data.drop 48).take 8) 8321 35 2 5 v25_56 = v25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_48 : Dense.pack (data.drop 48) 8321 35 2 5 0 = v25_48 :=
  Dense.suffix (start := 48) (count := 8) q25_56 p25_48

private noncomputable def v25_40 : Nat :=
  sevenBlock! data 8321 35 2 5 40 8 v25_48

private theorem p25_40 :
    Dense.pack ((data.drop 40).take 8) 8321 35 2 5 v25_48 = v25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_40 : Dense.pack (data.drop 40) 8321 35 2 5 0 = v25_40 :=
  Dense.suffix (start := 40) (count := 8) q25_48 p25_40

private noncomputable def v25_32 : Nat :=
  sevenBlock! data 8321 35 2 5 32 8 v25_40

private theorem p25_32 :
    Dense.pack ((data.drop 32).take 8) 8321 35 2 5 v25_40 = v25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_32 : Dense.pack (data.drop 32) 8321 35 2 5 0 = v25_32 :=
  Dense.suffix (start := 32) (count := 8) q25_40 p25_32

private noncomputable def v25_24 : Nat :=
  sevenBlock! data 8321 35 2 5 24 8 v25_32

private theorem p25_24 :
    Dense.pack ((data.drop 24).take 8) 8321 35 2 5 v25_32 = v25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_24 : Dense.pack (data.drop 24) 8321 35 2 5 0 = v25_24 :=
  Dense.suffix (start := 24) (count := 8) q25_32 p25_24

private noncomputable def v25_16 : Nat :=
  sevenBlock! data 8321 35 2 5 16 8 v25_24

private theorem p25_16 :
    Dense.pack ((data.drop 16).take 8) 8321 35 2 5 v25_24 = v25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_16 : Dense.pack (data.drop 16) 8321 35 2 5 0 = v25_16 :=
  Dense.suffix (start := 16) (count := 8) q25_24 p25_16

private noncomputable def v25_8 : Nat :=
  sevenBlock! data 8321 35 2 5 8 8 v25_16

private theorem p25_8 :
    Dense.pack ((data.drop 8).take 8) 8321 35 2 5 v25_16 = v25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_8 : Dense.pack (data.drop 8) 8321 35 2 5 0 = v25_8 :=
  Dense.suffix (start := 8) (count := 8) q25_16 p25_8

private theorem p25_0 : Dense.pack (data.take 8) 8321 35 2 5 v25_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed25 : Dense.widePack data 8321 35 2 5 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q25_8 p25_0

private noncomputable def v26_184 : Nat :=
  sevenBlock! data 8321 23 2 6 184 3 0

private theorem q26_184 : Dense.pack (data.drop 184) 8321 23 2 6 0 = v26_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v26_176 : Nat :=
  sevenBlock! data 8321 23 2 6 176 8 v26_184

private theorem p26_176 :
    Dense.pack ((data.drop 176).take 8) 8321 23 2 6 v26_184 = v26_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_176 : Dense.pack (data.drop 176) 8321 23 2 6 0 = v26_176 :=
  Dense.suffix (start := 176) (count := 8) q26_184 p26_176

private noncomputable def v26_168 : Nat :=
  sevenBlock! data 8321 23 2 6 168 8 v26_176

private theorem p26_168 :
    Dense.pack ((data.drop 168).take 8) 8321 23 2 6 v26_176 = v26_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_168 : Dense.pack (data.drop 168) 8321 23 2 6 0 = v26_168 :=
  Dense.suffix (start := 168) (count := 8) q26_176 p26_168

private noncomputable def v26_160 : Nat :=
  sevenBlock! data 8321 23 2 6 160 8 v26_168

private theorem p26_160 :
    Dense.pack ((data.drop 160).take 8) 8321 23 2 6 v26_168 = v26_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_160 : Dense.pack (data.drop 160) 8321 23 2 6 0 = v26_160 :=
  Dense.suffix (start := 160) (count := 8) q26_168 p26_160

private noncomputable def v26_152 : Nat :=
  sevenBlock! data 8321 23 2 6 152 8 v26_160

private theorem p26_152 :
    Dense.pack ((data.drop 152).take 8) 8321 23 2 6 v26_160 = v26_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_152 : Dense.pack (data.drop 152) 8321 23 2 6 0 = v26_152 :=
  Dense.suffix (start := 152) (count := 8) q26_160 p26_152

private noncomputable def v26_144 : Nat :=
  sevenBlock! data 8321 23 2 6 144 8 v26_152

private theorem p26_144 :
    Dense.pack ((data.drop 144).take 8) 8321 23 2 6 v26_152 = v26_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_144 : Dense.pack (data.drop 144) 8321 23 2 6 0 = v26_144 :=
  Dense.suffix (start := 144) (count := 8) q26_152 p26_144

private noncomputable def v26_136 : Nat :=
  sevenBlock! data 8321 23 2 6 136 8 v26_144

private theorem p26_136 :
    Dense.pack ((data.drop 136).take 8) 8321 23 2 6 v26_144 = v26_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_136 : Dense.pack (data.drop 136) 8321 23 2 6 0 = v26_136 :=
  Dense.suffix (start := 136) (count := 8) q26_144 p26_136

private noncomputable def v26_128 : Nat :=
  sevenBlock! data 8321 23 2 6 128 8 v26_136

private theorem p26_128 :
    Dense.pack ((data.drop 128).take 8) 8321 23 2 6 v26_136 = v26_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_128 : Dense.pack (data.drop 128) 8321 23 2 6 0 = v26_128 :=
  Dense.suffix (start := 128) (count := 8) q26_136 p26_128

private noncomputable def v26_120 : Nat :=
  sevenBlock! data 8321 23 2 6 120 8 v26_128

private theorem p26_120 :
    Dense.pack ((data.drop 120).take 8) 8321 23 2 6 v26_128 = v26_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_120 : Dense.pack (data.drop 120) 8321 23 2 6 0 = v26_120 :=
  Dense.suffix (start := 120) (count := 8) q26_128 p26_120

private noncomputable def v26_112 : Nat :=
  sevenBlock! data 8321 23 2 6 112 8 v26_120

private theorem p26_112 :
    Dense.pack ((data.drop 112).take 8) 8321 23 2 6 v26_120 = v26_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_112 : Dense.pack (data.drop 112) 8321 23 2 6 0 = v26_112 :=
  Dense.suffix (start := 112) (count := 8) q26_120 p26_112

private noncomputable def v26_104 : Nat :=
  sevenBlock! data 8321 23 2 6 104 8 v26_112

private theorem p26_104 :
    Dense.pack ((data.drop 104).take 8) 8321 23 2 6 v26_112 = v26_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_104 : Dense.pack (data.drop 104) 8321 23 2 6 0 = v26_104 :=
  Dense.suffix (start := 104) (count := 8) q26_112 p26_104

private noncomputable def v26_96 : Nat :=
  sevenBlock! data 8321 23 2 6 96 8 v26_104

private theorem p26_96 :
    Dense.pack ((data.drop 96).take 8) 8321 23 2 6 v26_104 = v26_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_96 : Dense.pack (data.drop 96) 8321 23 2 6 0 = v26_96 :=
  Dense.suffix (start := 96) (count := 8) q26_104 p26_96

private noncomputable def v26_88 : Nat :=
  sevenBlock! data 8321 23 2 6 88 8 v26_96

private theorem p26_88 :
    Dense.pack ((data.drop 88).take 8) 8321 23 2 6 v26_96 = v26_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_88 : Dense.pack (data.drop 88) 8321 23 2 6 0 = v26_88 :=
  Dense.suffix (start := 88) (count := 8) q26_96 p26_88

private noncomputable def v26_80 : Nat :=
  sevenBlock! data 8321 23 2 6 80 8 v26_88

private theorem p26_80 :
    Dense.pack ((data.drop 80).take 8) 8321 23 2 6 v26_88 = v26_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_80 : Dense.pack (data.drop 80) 8321 23 2 6 0 = v26_80 :=
  Dense.suffix (start := 80) (count := 8) q26_88 p26_80

private noncomputable def v26_72 : Nat :=
  sevenBlock! data 8321 23 2 6 72 8 v26_80

private theorem p26_72 :
    Dense.pack ((data.drop 72).take 8) 8321 23 2 6 v26_80 = v26_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_72 : Dense.pack (data.drop 72) 8321 23 2 6 0 = v26_72 :=
  Dense.suffix (start := 72) (count := 8) q26_80 p26_72

private noncomputable def v26_64 : Nat :=
  sevenBlock! data 8321 23 2 6 64 8 v26_72

private theorem p26_64 :
    Dense.pack ((data.drop 64).take 8) 8321 23 2 6 v26_72 = v26_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_64 : Dense.pack (data.drop 64) 8321 23 2 6 0 = v26_64 :=
  Dense.suffix (start := 64) (count := 8) q26_72 p26_64

private noncomputable def v26_56 : Nat :=
  sevenBlock! data 8321 23 2 6 56 8 v26_64

private theorem p26_56 :
    Dense.pack ((data.drop 56).take 8) 8321 23 2 6 v26_64 = v26_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_56 : Dense.pack (data.drop 56) 8321 23 2 6 0 = v26_56 :=
  Dense.suffix (start := 56) (count := 8) q26_64 p26_56

private noncomputable def v26_48 : Nat :=
  sevenBlock! data 8321 23 2 6 48 8 v26_56

private theorem p26_48 :
    Dense.pack ((data.drop 48).take 8) 8321 23 2 6 v26_56 = v26_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_48 : Dense.pack (data.drop 48) 8321 23 2 6 0 = v26_48 :=
  Dense.suffix (start := 48) (count := 8) q26_56 p26_48

private noncomputable def v26_40 : Nat :=
  sevenBlock! data 8321 23 2 6 40 8 v26_48

private theorem p26_40 :
    Dense.pack ((data.drop 40).take 8) 8321 23 2 6 v26_48 = v26_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_40 : Dense.pack (data.drop 40) 8321 23 2 6 0 = v26_40 :=
  Dense.suffix (start := 40) (count := 8) q26_48 p26_40

private noncomputable def v26_32 : Nat :=
  sevenBlock! data 8321 23 2 6 32 8 v26_40

private theorem p26_32 :
    Dense.pack ((data.drop 32).take 8) 8321 23 2 6 v26_40 = v26_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_32 : Dense.pack (data.drop 32) 8321 23 2 6 0 = v26_32 :=
  Dense.suffix (start := 32) (count := 8) q26_40 p26_32

private noncomputable def v26_24 : Nat :=
  sevenBlock! data 8321 23 2 6 24 8 v26_32

private theorem p26_24 :
    Dense.pack ((data.drop 24).take 8) 8321 23 2 6 v26_32 = v26_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_24 : Dense.pack (data.drop 24) 8321 23 2 6 0 = v26_24 :=
  Dense.suffix (start := 24) (count := 8) q26_32 p26_24

private noncomputable def v26_16 : Nat :=
  sevenBlock! data 8321 23 2 6 16 8 v26_24

private theorem p26_16 :
    Dense.pack ((data.drop 16).take 8) 8321 23 2 6 v26_24 = v26_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_16 : Dense.pack (data.drop 16) 8321 23 2 6 0 = v26_16 :=
  Dense.suffix (start := 16) (count := 8) q26_24 p26_16

private noncomputable def v26_8 : Nat :=
  sevenBlock! data 8321 23 2 6 8 8 v26_16

private theorem p26_8 :
    Dense.pack ((data.drop 8).take 8) 8321 23 2 6 v26_16 = v26_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q26_8 : Dense.pack (data.drop 8) 8321 23 2 6 0 = v26_8 :=
  Dense.suffix (start := 8) (count := 8) q26_16 p26_8

private theorem p26_0 : Dense.pack (data.take 8) 8321 23 2 6 v26_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed26 : Dense.widePack data 8321 23 2 6 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q26_8 p26_0

end Erdos699.Peaks.Nine.P186
