module

public import Erdos699.NinePoly186Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Packed Taylor conditions for first coordinate 1
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.P186

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

open Erdos699.Seven.Jet

private noncomputable def v10_184 : Nat :=
  sevenBlock! data 8321 27 1 0 184 3 0

private theorem q10_184 : Dense.pack (data.drop 184) 8321 27 1 0 0 = v10_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v10_176 : Nat :=
  sevenBlock! data 8321 27 1 0 176 8 v10_184

private theorem p10_176 :
    Dense.pack ((data.drop 176).take 8) 8321 27 1 0 v10_184 = v10_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_176 : Dense.pack (data.drop 176) 8321 27 1 0 0 = v10_176 :=
  Dense.suffix (start := 176) (count := 8) q10_184 p10_176

private noncomputable def v10_168 : Nat :=
  sevenBlock! data 8321 27 1 0 168 8 v10_176

private theorem p10_168 :
    Dense.pack ((data.drop 168).take 8) 8321 27 1 0 v10_176 = v10_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_168 : Dense.pack (data.drop 168) 8321 27 1 0 0 = v10_168 :=
  Dense.suffix (start := 168) (count := 8) q10_176 p10_168

private noncomputable def v10_160 : Nat :=
  sevenBlock! data 8321 27 1 0 160 8 v10_168

private theorem p10_160 :
    Dense.pack ((data.drop 160).take 8) 8321 27 1 0 v10_168 = v10_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_160 : Dense.pack (data.drop 160) 8321 27 1 0 0 = v10_160 :=
  Dense.suffix (start := 160) (count := 8) q10_168 p10_160

private noncomputable def v10_152 : Nat :=
  sevenBlock! data 8321 27 1 0 152 8 v10_160

private theorem p10_152 :
    Dense.pack ((data.drop 152).take 8) 8321 27 1 0 v10_160 = v10_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_152 : Dense.pack (data.drop 152) 8321 27 1 0 0 = v10_152 :=
  Dense.suffix (start := 152) (count := 8) q10_160 p10_152

private noncomputable def v10_144 : Nat :=
  sevenBlock! data 8321 27 1 0 144 8 v10_152

private theorem p10_144 :
    Dense.pack ((data.drop 144).take 8) 8321 27 1 0 v10_152 = v10_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_144 : Dense.pack (data.drop 144) 8321 27 1 0 0 = v10_144 :=
  Dense.suffix (start := 144) (count := 8) q10_152 p10_144

private noncomputable def v10_136 : Nat :=
  sevenBlock! data 8321 27 1 0 136 8 v10_144

private theorem p10_136 :
    Dense.pack ((data.drop 136).take 8) 8321 27 1 0 v10_144 = v10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_136 : Dense.pack (data.drop 136) 8321 27 1 0 0 = v10_136 :=
  Dense.suffix (start := 136) (count := 8) q10_144 p10_136

private noncomputable def v10_128 : Nat :=
  sevenBlock! data 8321 27 1 0 128 8 v10_136

private theorem p10_128 :
    Dense.pack ((data.drop 128).take 8) 8321 27 1 0 v10_136 = v10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_128 : Dense.pack (data.drop 128) 8321 27 1 0 0 = v10_128 :=
  Dense.suffix (start := 128) (count := 8) q10_136 p10_128

private noncomputable def v10_120 : Nat :=
  sevenBlock! data 8321 27 1 0 120 8 v10_128

private theorem p10_120 :
    Dense.pack ((data.drop 120).take 8) 8321 27 1 0 v10_128 = v10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_120 : Dense.pack (data.drop 120) 8321 27 1 0 0 = v10_120 :=
  Dense.suffix (start := 120) (count := 8) q10_128 p10_120

private noncomputable def v10_112 : Nat :=
  sevenBlock! data 8321 27 1 0 112 8 v10_120

private theorem p10_112 :
    Dense.pack ((data.drop 112).take 8) 8321 27 1 0 v10_120 = v10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_112 : Dense.pack (data.drop 112) 8321 27 1 0 0 = v10_112 :=
  Dense.suffix (start := 112) (count := 8) q10_120 p10_112

private noncomputable def v10_104 : Nat :=
  sevenBlock! data 8321 27 1 0 104 8 v10_112

private theorem p10_104 :
    Dense.pack ((data.drop 104).take 8) 8321 27 1 0 v10_112 = v10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_104 : Dense.pack (data.drop 104) 8321 27 1 0 0 = v10_104 :=
  Dense.suffix (start := 104) (count := 8) q10_112 p10_104

private noncomputable def v10_96 : Nat :=
  sevenBlock! data 8321 27 1 0 96 8 v10_104

private theorem p10_96 :
    Dense.pack ((data.drop 96).take 8) 8321 27 1 0 v10_104 = v10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_96 : Dense.pack (data.drop 96) 8321 27 1 0 0 = v10_96 :=
  Dense.suffix (start := 96) (count := 8) q10_104 p10_96

private noncomputable def v10_88 : Nat :=
  sevenBlock! data 8321 27 1 0 88 8 v10_96

private theorem p10_88 :
    Dense.pack ((data.drop 88).take 8) 8321 27 1 0 v10_96 = v10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_88 : Dense.pack (data.drop 88) 8321 27 1 0 0 = v10_88 :=
  Dense.suffix (start := 88) (count := 8) q10_96 p10_88

private noncomputable def v10_80 : Nat :=
  sevenBlock! data 8321 27 1 0 80 8 v10_88

private theorem p10_80 :
    Dense.pack ((data.drop 80).take 8) 8321 27 1 0 v10_88 = v10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_80 : Dense.pack (data.drop 80) 8321 27 1 0 0 = v10_80 :=
  Dense.suffix (start := 80) (count := 8) q10_88 p10_80

private noncomputable def v10_72 : Nat :=
  sevenBlock! data 8321 27 1 0 72 8 v10_80

private theorem p10_72 :
    Dense.pack ((data.drop 72).take 8) 8321 27 1 0 v10_80 = v10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_72 : Dense.pack (data.drop 72) 8321 27 1 0 0 = v10_72 :=
  Dense.suffix (start := 72) (count := 8) q10_80 p10_72

private noncomputable def v10_64 : Nat :=
  sevenBlock! data 8321 27 1 0 64 8 v10_72

private theorem p10_64 :
    Dense.pack ((data.drop 64).take 8) 8321 27 1 0 v10_72 = v10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_64 : Dense.pack (data.drop 64) 8321 27 1 0 0 = v10_64 :=
  Dense.suffix (start := 64) (count := 8) q10_72 p10_64

private noncomputable def v10_56 : Nat :=
  sevenBlock! data 8321 27 1 0 56 8 v10_64

private theorem p10_56 :
    Dense.pack ((data.drop 56).take 8) 8321 27 1 0 v10_64 = v10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_56 : Dense.pack (data.drop 56) 8321 27 1 0 0 = v10_56 :=
  Dense.suffix (start := 56) (count := 8) q10_64 p10_56

private noncomputable def v10_48 : Nat :=
  sevenBlock! data 8321 27 1 0 48 8 v10_56

private theorem p10_48 :
    Dense.pack ((data.drop 48).take 8) 8321 27 1 0 v10_56 = v10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_48 : Dense.pack (data.drop 48) 8321 27 1 0 0 = v10_48 :=
  Dense.suffix (start := 48) (count := 8) q10_56 p10_48

private noncomputable def v10_40 : Nat :=
  sevenBlock! data 8321 27 1 0 40 8 v10_48

private theorem p10_40 :
    Dense.pack ((data.drop 40).take 8) 8321 27 1 0 v10_48 = v10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_40 : Dense.pack (data.drop 40) 8321 27 1 0 0 = v10_40 :=
  Dense.suffix (start := 40) (count := 8) q10_48 p10_40

private noncomputable def v10_32 : Nat :=
  sevenBlock! data 8321 27 1 0 32 8 v10_40

private theorem p10_32 :
    Dense.pack ((data.drop 32).take 8) 8321 27 1 0 v10_40 = v10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_32 : Dense.pack (data.drop 32) 8321 27 1 0 0 = v10_32 :=
  Dense.suffix (start := 32) (count := 8) q10_40 p10_32

private noncomputable def v10_24 : Nat :=
  sevenBlock! data 8321 27 1 0 24 8 v10_32

private theorem p10_24 :
    Dense.pack ((data.drop 24).take 8) 8321 27 1 0 v10_32 = v10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_24 : Dense.pack (data.drop 24) 8321 27 1 0 0 = v10_24 :=
  Dense.suffix (start := 24) (count := 8) q10_32 p10_24

private noncomputable def v10_16 : Nat :=
  sevenBlock! data 8321 27 1 0 16 8 v10_24

private theorem p10_16 :
    Dense.pack ((data.drop 16).take 8) 8321 27 1 0 v10_24 = v10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_16 : Dense.pack (data.drop 16) 8321 27 1 0 0 = v10_16 :=
  Dense.suffix (start := 16) (count := 8) q10_24 p10_16

private noncomputable def v10_8 : Nat :=
  sevenBlock! data 8321 27 1 0 8 8 v10_16

private theorem p10_8 :
    Dense.pack ((data.drop 8).take 8) 8321 27 1 0 v10_16 = v10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_8 : Dense.pack (data.drop 8) 8321 27 1 0 0 = v10_8 :=
  Dense.suffix (start := 8) (count := 8) q10_16 p10_8

private theorem p10_0 : Dense.pack (data.take 8) 8321 27 1 0 v10_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed10 : Dense.widePack data 8321 27 1 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q10_8 p10_0

private noncomputable def v11_184 : Nat :=
  sevenBlock! data 8321 18 1 1 184 3 0

private theorem q11_184 : Dense.pack (data.drop 184) 8321 18 1 1 0 = v11_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v11_176 : Nat :=
  sevenBlock! data 8321 18 1 1 176 8 v11_184

private theorem p11_176 :
    Dense.pack ((data.drop 176).take 8) 8321 18 1 1 v11_184 = v11_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_176 : Dense.pack (data.drop 176) 8321 18 1 1 0 = v11_176 :=
  Dense.suffix (start := 176) (count := 8) q11_184 p11_176

private noncomputable def v11_168 : Nat :=
  sevenBlock! data 8321 18 1 1 168 8 v11_176

private theorem p11_168 :
    Dense.pack ((data.drop 168).take 8) 8321 18 1 1 v11_176 = v11_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_168 : Dense.pack (data.drop 168) 8321 18 1 1 0 = v11_168 :=
  Dense.suffix (start := 168) (count := 8) q11_176 p11_168

private noncomputable def v11_160 : Nat :=
  sevenBlock! data 8321 18 1 1 160 8 v11_168

private theorem p11_160 :
    Dense.pack ((data.drop 160).take 8) 8321 18 1 1 v11_168 = v11_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_160 : Dense.pack (data.drop 160) 8321 18 1 1 0 = v11_160 :=
  Dense.suffix (start := 160) (count := 8) q11_168 p11_160

private noncomputable def v11_152 : Nat :=
  sevenBlock! data 8321 18 1 1 152 8 v11_160

private theorem p11_152 :
    Dense.pack ((data.drop 152).take 8) 8321 18 1 1 v11_160 = v11_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_152 : Dense.pack (data.drop 152) 8321 18 1 1 0 = v11_152 :=
  Dense.suffix (start := 152) (count := 8) q11_160 p11_152

private noncomputable def v11_144 : Nat :=
  sevenBlock! data 8321 18 1 1 144 8 v11_152

private theorem p11_144 :
    Dense.pack ((data.drop 144).take 8) 8321 18 1 1 v11_152 = v11_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_144 : Dense.pack (data.drop 144) 8321 18 1 1 0 = v11_144 :=
  Dense.suffix (start := 144) (count := 8) q11_152 p11_144

private noncomputable def v11_136 : Nat :=
  sevenBlock! data 8321 18 1 1 136 8 v11_144

private theorem p11_136 :
    Dense.pack ((data.drop 136).take 8) 8321 18 1 1 v11_144 = v11_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_136 : Dense.pack (data.drop 136) 8321 18 1 1 0 = v11_136 :=
  Dense.suffix (start := 136) (count := 8) q11_144 p11_136

private noncomputable def v11_128 : Nat :=
  sevenBlock! data 8321 18 1 1 128 8 v11_136

private theorem p11_128 :
    Dense.pack ((data.drop 128).take 8) 8321 18 1 1 v11_136 = v11_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_128 : Dense.pack (data.drop 128) 8321 18 1 1 0 = v11_128 :=
  Dense.suffix (start := 128) (count := 8) q11_136 p11_128

private noncomputable def v11_120 : Nat :=
  sevenBlock! data 8321 18 1 1 120 8 v11_128

private theorem p11_120 :
    Dense.pack ((data.drop 120).take 8) 8321 18 1 1 v11_128 = v11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_120 : Dense.pack (data.drop 120) 8321 18 1 1 0 = v11_120 :=
  Dense.suffix (start := 120) (count := 8) q11_128 p11_120

private noncomputable def v11_112 : Nat :=
  sevenBlock! data 8321 18 1 1 112 8 v11_120

private theorem p11_112 :
    Dense.pack ((data.drop 112).take 8) 8321 18 1 1 v11_120 = v11_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_112 : Dense.pack (data.drop 112) 8321 18 1 1 0 = v11_112 :=
  Dense.suffix (start := 112) (count := 8) q11_120 p11_112

private noncomputable def v11_104 : Nat :=
  sevenBlock! data 8321 18 1 1 104 8 v11_112

private theorem p11_104 :
    Dense.pack ((data.drop 104).take 8) 8321 18 1 1 v11_112 = v11_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_104 : Dense.pack (data.drop 104) 8321 18 1 1 0 = v11_104 :=
  Dense.suffix (start := 104) (count := 8) q11_112 p11_104

private noncomputable def v11_96 : Nat :=
  sevenBlock! data 8321 18 1 1 96 8 v11_104

private theorem p11_96 :
    Dense.pack ((data.drop 96).take 8) 8321 18 1 1 v11_104 = v11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_96 : Dense.pack (data.drop 96) 8321 18 1 1 0 = v11_96 :=
  Dense.suffix (start := 96) (count := 8) q11_104 p11_96

private noncomputable def v11_88 : Nat :=
  sevenBlock! data 8321 18 1 1 88 8 v11_96

private theorem p11_88 :
    Dense.pack ((data.drop 88).take 8) 8321 18 1 1 v11_96 = v11_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_88 : Dense.pack (data.drop 88) 8321 18 1 1 0 = v11_88 :=
  Dense.suffix (start := 88) (count := 8) q11_96 p11_88

private noncomputable def v11_80 : Nat :=
  sevenBlock! data 8321 18 1 1 80 8 v11_88

private theorem p11_80 :
    Dense.pack ((data.drop 80).take 8) 8321 18 1 1 v11_88 = v11_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_80 : Dense.pack (data.drop 80) 8321 18 1 1 0 = v11_80 :=
  Dense.suffix (start := 80) (count := 8) q11_88 p11_80

private noncomputable def v11_72 : Nat :=
  sevenBlock! data 8321 18 1 1 72 8 v11_80

private theorem p11_72 :
    Dense.pack ((data.drop 72).take 8) 8321 18 1 1 v11_80 = v11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_72 : Dense.pack (data.drop 72) 8321 18 1 1 0 = v11_72 :=
  Dense.suffix (start := 72) (count := 8) q11_80 p11_72

private noncomputable def v11_64 : Nat :=
  sevenBlock! data 8321 18 1 1 64 8 v11_72

private theorem p11_64 :
    Dense.pack ((data.drop 64).take 8) 8321 18 1 1 v11_72 = v11_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_64 : Dense.pack (data.drop 64) 8321 18 1 1 0 = v11_64 :=
  Dense.suffix (start := 64) (count := 8) q11_72 p11_64

private noncomputable def v11_56 : Nat :=
  sevenBlock! data 8321 18 1 1 56 8 v11_64

private theorem p11_56 :
    Dense.pack ((data.drop 56).take 8) 8321 18 1 1 v11_64 = v11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_56 : Dense.pack (data.drop 56) 8321 18 1 1 0 = v11_56 :=
  Dense.suffix (start := 56) (count := 8) q11_64 p11_56

private noncomputable def v11_48 : Nat :=
  sevenBlock! data 8321 18 1 1 48 8 v11_56

private theorem p11_48 :
    Dense.pack ((data.drop 48).take 8) 8321 18 1 1 v11_56 = v11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_48 : Dense.pack (data.drop 48) 8321 18 1 1 0 = v11_48 :=
  Dense.suffix (start := 48) (count := 8) q11_56 p11_48

private noncomputable def v11_40 : Nat :=
  sevenBlock! data 8321 18 1 1 40 8 v11_48

private theorem p11_40 :
    Dense.pack ((data.drop 40).take 8) 8321 18 1 1 v11_48 = v11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_40 : Dense.pack (data.drop 40) 8321 18 1 1 0 = v11_40 :=
  Dense.suffix (start := 40) (count := 8) q11_48 p11_40

private noncomputable def v11_32 : Nat :=
  sevenBlock! data 8321 18 1 1 32 8 v11_40

private theorem p11_32 :
    Dense.pack ((data.drop 32).take 8) 8321 18 1 1 v11_40 = v11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_32 : Dense.pack (data.drop 32) 8321 18 1 1 0 = v11_32 :=
  Dense.suffix (start := 32) (count := 8) q11_40 p11_32

private noncomputable def v11_24 : Nat :=
  sevenBlock! data 8321 18 1 1 24 8 v11_32

private theorem p11_24 :
    Dense.pack ((data.drop 24).take 8) 8321 18 1 1 v11_32 = v11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_24 : Dense.pack (data.drop 24) 8321 18 1 1 0 = v11_24 :=
  Dense.suffix (start := 24) (count := 8) q11_32 p11_24

private noncomputable def v11_16 : Nat :=
  sevenBlock! data 8321 18 1 1 16 8 v11_24

private theorem p11_16 :
    Dense.pack ((data.drop 16).take 8) 8321 18 1 1 v11_24 = v11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_16 : Dense.pack (data.drop 16) 8321 18 1 1 0 = v11_16 :=
  Dense.suffix (start := 16) (count := 8) q11_24 p11_16

private noncomputable def v11_8 : Nat :=
  sevenBlock! data 8321 18 1 1 8 8 v11_16

private theorem p11_8 :
    Dense.pack ((data.drop 8).take 8) 8321 18 1 1 v11_16 = v11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_8 : Dense.pack (data.drop 8) 8321 18 1 1 0 = v11_8 :=
  Dense.suffix (start := 8) (count := 8) q11_16 p11_8

private theorem p11_0 : Dense.pack (data.take 8) 8321 18 1 1 v11_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed11 : Dense.widePack data 8321 18 1 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q11_8 p11_0

private noncomputable def v12_184 : Nat :=
  sevenBlock! data 8321 13 1 2 184 3 0

private theorem q12_184 : Dense.pack (data.drop 184) 8321 13 1 2 0 = v12_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v12_176 : Nat :=
  sevenBlock! data 8321 13 1 2 176 8 v12_184

private theorem p12_176 :
    Dense.pack ((data.drop 176).take 8) 8321 13 1 2 v12_184 = v12_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_176 : Dense.pack (data.drop 176) 8321 13 1 2 0 = v12_176 :=
  Dense.suffix (start := 176) (count := 8) q12_184 p12_176

private noncomputable def v12_168 : Nat :=
  sevenBlock! data 8321 13 1 2 168 8 v12_176

private theorem p12_168 :
    Dense.pack ((data.drop 168).take 8) 8321 13 1 2 v12_176 = v12_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_168 : Dense.pack (data.drop 168) 8321 13 1 2 0 = v12_168 :=
  Dense.suffix (start := 168) (count := 8) q12_176 p12_168

private noncomputable def v12_160 : Nat :=
  sevenBlock! data 8321 13 1 2 160 8 v12_168

private theorem p12_160 :
    Dense.pack ((data.drop 160).take 8) 8321 13 1 2 v12_168 = v12_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_160 : Dense.pack (data.drop 160) 8321 13 1 2 0 = v12_160 :=
  Dense.suffix (start := 160) (count := 8) q12_168 p12_160

private noncomputable def v12_152 : Nat :=
  sevenBlock! data 8321 13 1 2 152 8 v12_160

private theorem p12_152 :
    Dense.pack ((data.drop 152).take 8) 8321 13 1 2 v12_160 = v12_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_152 : Dense.pack (data.drop 152) 8321 13 1 2 0 = v12_152 :=
  Dense.suffix (start := 152) (count := 8) q12_160 p12_152

private noncomputable def v12_144 : Nat :=
  sevenBlock! data 8321 13 1 2 144 8 v12_152

private theorem p12_144 :
    Dense.pack ((data.drop 144).take 8) 8321 13 1 2 v12_152 = v12_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_144 : Dense.pack (data.drop 144) 8321 13 1 2 0 = v12_144 :=
  Dense.suffix (start := 144) (count := 8) q12_152 p12_144

private noncomputable def v12_136 : Nat :=
  sevenBlock! data 8321 13 1 2 136 8 v12_144

private theorem p12_136 :
    Dense.pack ((data.drop 136).take 8) 8321 13 1 2 v12_144 = v12_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_136 : Dense.pack (data.drop 136) 8321 13 1 2 0 = v12_136 :=
  Dense.suffix (start := 136) (count := 8) q12_144 p12_136

private noncomputable def v12_128 : Nat :=
  sevenBlock! data 8321 13 1 2 128 8 v12_136

private theorem p12_128 :
    Dense.pack ((data.drop 128).take 8) 8321 13 1 2 v12_136 = v12_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_128 : Dense.pack (data.drop 128) 8321 13 1 2 0 = v12_128 :=
  Dense.suffix (start := 128) (count := 8) q12_136 p12_128

private noncomputable def v12_120 : Nat :=
  sevenBlock! data 8321 13 1 2 120 8 v12_128

private theorem p12_120 :
    Dense.pack ((data.drop 120).take 8) 8321 13 1 2 v12_128 = v12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_120 : Dense.pack (data.drop 120) 8321 13 1 2 0 = v12_120 :=
  Dense.suffix (start := 120) (count := 8) q12_128 p12_120

private noncomputable def v12_112 : Nat :=
  sevenBlock! data 8321 13 1 2 112 8 v12_120

private theorem p12_112 :
    Dense.pack ((data.drop 112).take 8) 8321 13 1 2 v12_120 = v12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_112 : Dense.pack (data.drop 112) 8321 13 1 2 0 = v12_112 :=
  Dense.suffix (start := 112) (count := 8) q12_120 p12_112

private noncomputable def v12_104 : Nat :=
  sevenBlock! data 8321 13 1 2 104 8 v12_112

private theorem p12_104 :
    Dense.pack ((data.drop 104).take 8) 8321 13 1 2 v12_112 = v12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_104 : Dense.pack (data.drop 104) 8321 13 1 2 0 = v12_104 :=
  Dense.suffix (start := 104) (count := 8) q12_112 p12_104

private noncomputable def v12_96 : Nat :=
  sevenBlock! data 8321 13 1 2 96 8 v12_104

private theorem p12_96 :
    Dense.pack ((data.drop 96).take 8) 8321 13 1 2 v12_104 = v12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_96 : Dense.pack (data.drop 96) 8321 13 1 2 0 = v12_96 :=
  Dense.suffix (start := 96) (count := 8) q12_104 p12_96

private noncomputable def v12_88 : Nat :=
  sevenBlock! data 8321 13 1 2 88 8 v12_96

private theorem p12_88 :
    Dense.pack ((data.drop 88).take 8) 8321 13 1 2 v12_96 = v12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_88 : Dense.pack (data.drop 88) 8321 13 1 2 0 = v12_88 :=
  Dense.suffix (start := 88) (count := 8) q12_96 p12_88

private noncomputable def v12_80 : Nat :=
  sevenBlock! data 8321 13 1 2 80 8 v12_88

private theorem p12_80 :
    Dense.pack ((data.drop 80).take 8) 8321 13 1 2 v12_88 = v12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_80 : Dense.pack (data.drop 80) 8321 13 1 2 0 = v12_80 :=
  Dense.suffix (start := 80) (count := 8) q12_88 p12_80

private noncomputable def v12_72 : Nat :=
  sevenBlock! data 8321 13 1 2 72 8 v12_80

private theorem p12_72 :
    Dense.pack ((data.drop 72).take 8) 8321 13 1 2 v12_80 = v12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_72 : Dense.pack (data.drop 72) 8321 13 1 2 0 = v12_72 :=
  Dense.suffix (start := 72) (count := 8) q12_80 p12_72

private noncomputable def v12_64 : Nat :=
  sevenBlock! data 8321 13 1 2 64 8 v12_72

private theorem p12_64 :
    Dense.pack ((data.drop 64).take 8) 8321 13 1 2 v12_72 = v12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_64 : Dense.pack (data.drop 64) 8321 13 1 2 0 = v12_64 :=
  Dense.suffix (start := 64) (count := 8) q12_72 p12_64

private noncomputable def v12_56 : Nat :=
  sevenBlock! data 8321 13 1 2 56 8 v12_64

private theorem p12_56 :
    Dense.pack ((data.drop 56).take 8) 8321 13 1 2 v12_64 = v12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_56 : Dense.pack (data.drop 56) 8321 13 1 2 0 = v12_56 :=
  Dense.suffix (start := 56) (count := 8) q12_64 p12_56

private noncomputable def v12_48 : Nat :=
  sevenBlock! data 8321 13 1 2 48 8 v12_56

private theorem p12_48 :
    Dense.pack ((data.drop 48).take 8) 8321 13 1 2 v12_56 = v12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_48 : Dense.pack (data.drop 48) 8321 13 1 2 0 = v12_48 :=
  Dense.suffix (start := 48) (count := 8) q12_56 p12_48

private noncomputable def v12_40 : Nat :=
  sevenBlock! data 8321 13 1 2 40 8 v12_48

private theorem p12_40 :
    Dense.pack ((data.drop 40).take 8) 8321 13 1 2 v12_48 = v12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_40 : Dense.pack (data.drop 40) 8321 13 1 2 0 = v12_40 :=
  Dense.suffix (start := 40) (count := 8) q12_48 p12_40

private noncomputable def v12_32 : Nat :=
  sevenBlock! data 8321 13 1 2 32 8 v12_40

private theorem p12_32 :
    Dense.pack ((data.drop 32).take 8) 8321 13 1 2 v12_40 = v12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_32 : Dense.pack (data.drop 32) 8321 13 1 2 0 = v12_32 :=
  Dense.suffix (start := 32) (count := 8) q12_40 p12_32

private noncomputable def v12_24 : Nat :=
  sevenBlock! data 8321 13 1 2 24 8 v12_32

private theorem p12_24 :
    Dense.pack ((data.drop 24).take 8) 8321 13 1 2 v12_32 = v12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_24 : Dense.pack (data.drop 24) 8321 13 1 2 0 = v12_24 :=
  Dense.suffix (start := 24) (count := 8) q12_32 p12_24

private noncomputable def v12_16 : Nat :=
  sevenBlock! data 8321 13 1 2 16 8 v12_24

private theorem p12_16 :
    Dense.pack ((data.drop 16).take 8) 8321 13 1 2 v12_24 = v12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_16 : Dense.pack (data.drop 16) 8321 13 1 2 0 = v12_16 :=
  Dense.suffix (start := 16) (count := 8) q12_24 p12_16

private noncomputable def v12_8 : Nat :=
  sevenBlock! data 8321 13 1 2 8 8 v12_16

private theorem p12_8 :
    Dense.pack ((data.drop 8).take 8) 8321 13 1 2 v12_16 = v12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_8 : Dense.pack (data.drop 8) 8321 13 1 2 0 = v12_8 :=
  Dense.suffix (start := 8) (count := 8) q12_16 p12_8

private theorem p12_0 : Dense.pack (data.take 8) 8321 13 1 2 v12_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed12 : Dense.widePack data 8321 13 1 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q12_8 p12_0

private noncomputable def v13_184 : Nat :=
  sevenBlock! data 8321 35 1 3 184 3 0

private theorem q13_184 : Dense.pack (data.drop 184) 8321 35 1 3 0 = v13_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v13_176 : Nat :=
  sevenBlock! data 8321 35 1 3 176 8 v13_184

private theorem p13_176 :
    Dense.pack ((data.drop 176).take 8) 8321 35 1 3 v13_184 = v13_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_176 : Dense.pack (data.drop 176) 8321 35 1 3 0 = v13_176 :=
  Dense.suffix (start := 176) (count := 8) q13_184 p13_176

private noncomputable def v13_168 : Nat :=
  sevenBlock! data 8321 35 1 3 168 8 v13_176

private theorem p13_168 :
    Dense.pack ((data.drop 168).take 8) 8321 35 1 3 v13_176 = v13_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_168 : Dense.pack (data.drop 168) 8321 35 1 3 0 = v13_168 :=
  Dense.suffix (start := 168) (count := 8) q13_176 p13_168

private noncomputable def v13_160 : Nat :=
  sevenBlock! data 8321 35 1 3 160 8 v13_168

private theorem p13_160 :
    Dense.pack ((data.drop 160).take 8) 8321 35 1 3 v13_168 = v13_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_160 : Dense.pack (data.drop 160) 8321 35 1 3 0 = v13_160 :=
  Dense.suffix (start := 160) (count := 8) q13_168 p13_160

private noncomputable def v13_152 : Nat :=
  sevenBlock! data 8321 35 1 3 152 8 v13_160

private theorem p13_152 :
    Dense.pack ((data.drop 152).take 8) 8321 35 1 3 v13_160 = v13_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_152 : Dense.pack (data.drop 152) 8321 35 1 3 0 = v13_152 :=
  Dense.suffix (start := 152) (count := 8) q13_160 p13_152

private noncomputable def v13_144 : Nat :=
  sevenBlock! data 8321 35 1 3 144 8 v13_152

private theorem p13_144 :
    Dense.pack ((data.drop 144).take 8) 8321 35 1 3 v13_152 = v13_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_144 : Dense.pack (data.drop 144) 8321 35 1 3 0 = v13_144 :=
  Dense.suffix (start := 144) (count := 8) q13_152 p13_144

private noncomputable def v13_136 : Nat :=
  sevenBlock! data 8321 35 1 3 136 8 v13_144

private theorem p13_136 :
    Dense.pack ((data.drop 136).take 8) 8321 35 1 3 v13_144 = v13_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_136 : Dense.pack (data.drop 136) 8321 35 1 3 0 = v13_136 :=
  Dense.suffix (start := 136) (count := 8) q13_144 p13_136

private noncomputable def v13_128 : Nat :=
  sevenBlock! data 8321 35 1 3 128 8 v13_136

private theorem p13_128 :
    Dense.pack ((data.drop 128).take 8) 8321 35 1 3 v13_136 = v13_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_128 : Dense.pack (data.drop 128) 8321 35 1 3 0 = v13_128 :=
  Dense.suffix (start := 128) (count := 8) q13_136 p13_128

private noncomputable def v13_120 : Nat :=
  sevenBlock! data 8321 35 1 3 120 8 v13_128

private theorem p13_120 :
    Dense.pack ((data.drop 120).take 8) 8321 35 1 3 v13_128 = v13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_120 : Dense.pack (data.drop 120) 8321 35 1 3 0 = v13_120 :=
  Dense.suffix (start := 120) (count := 8) q13_128 p13_120

private noncomputable def v13_112 : Nat :=
  sevenBlock! data 8321 35 1 3 112 8 v13_120

private theorem p13_112 :
    Dense.pack ((data.drop 112).take 8) 8321 35 1 3 v13_120 = v13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_112 : Dense.pack (data.drop 112) 8321 35 1 3 0 = v13_112 :=
  Dense.suffix (start := 112) (count := 8) q13_120 p13_112

private noncomputable def v13_104 : Nat :=
  sevenBlock! data 8321 35 1 3 104 8 v13_112

private theorem p13_104 :
    Dense.pack ((data.drop 104).take 8) 8321 35 1 3 v13_112 = v13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_104 : Dense.pack (data.drop 104) 8321 35 1 3 0 = v13_104 :=
  Dense.suffix (start := 104) (count := 8) q13_112 p13_104

private noncomputable def v13_96 : Nat :=
  sevenBlock! data 8321 35 1 3 96 8 v13_104

private theorem p13_96 :
    Dense.pack ((data.drop 96).take 8) 8321 35 1 3 v13_104 = v13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_96 : Dense.pack (data.drop 96) 8321 35 1 3 0 = v13_96 :=
  Dense.suffix (start := 96) (count := 8) q13_104 p13_96

private noncomputable def v13_88 : Nat :=
  sevenBlock! data 8321 35 1 3 88 8 v13_96

private theorem p13_88 :
    Dense.pack ((data.drop 88).take 8) 8321 35 1 3 v13_96 = v13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_88 : Dense.pack (data.drop 88) 8321 35 1 3 0 = v13_88 :=
  Dense.suffix (start := 88) (count := 8) q13_96 p13_88

private noncomputable def v13_80 : Nat :=
  sevenBlock! data 8321 35 1 3 80 8 v13_88

private theorem p13_80 :
    Dense.pack ((data.drop 80).take 8) 8321 35 1 3 v13_88 = v13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_80 : Dense.pack (data.drop 80) 8321 35 1 3 0 = v13_80 :=
  Dense.suffix (start := 80) (count := 8) q13_88 p13_80

private noncomputable def v13_72 : Nat :=
  sevenBlock! data 8321 35 1 3 72 8 v13_80

private theorem p13_72 :
    Dense.pack ((data.drop 72).take 8) 8321 35 1 3 v13_80 = v13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_72 : Dense.pack (data.drop 72) 8321 35 1 3 0 = v13_72 :=
  Dense.suffix (start := 72) (count := 8) q13_80 p13_72

private noncomputable def v13_64 : Nat :=
  sevenBlock! data 8321 35 1 3 64 8 v13_72

private theorem p13_64 :
    Dense.pack ((data.drop 64).take 8) 8321 35 1 3 v13_72 = v13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_64 : Dense.pack (data.drop 64) 8321 35 1 3 0 = v13_64 :=
  Dense.suffix (start := 64) (count := 8) q13_72 p13_64

private noncomputable def v13_56 : Nat :=
  sevenBlock! data 8321 35 1 3 56 8 v13_64

private theorem p13_56 :
    Dense.pack ((data.drop 56).take 8) 8321 35 1 3 v13_64 = v13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_56 : Dense.pack (data.drop 56) 8321 35 1 3 0 = v13_56 :=
  Dense.suffix (start := 56) (count := 8) q13_64 p13_56

private noncomputable def v13_48 : Nat :=
  sevenBlock! data 8321 35 1 3 48 8 v13_56

private theorem p13_48 :
    Dense.pack ((data.drop 48).take 8) 8321 35 1 3 v13_56 = v13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_48 : Dense.pack (data.drop 48) 8321 35 1 3 0 = v13_48 :=
  Dense.suffix (start := 48) (count := 8) q13_56 p13_48

private noncomputable def v13_40 : Nat :=
  sevenBlock! data 8321 35 1 3 40 8 v13_48

private theorem p13_40 :
    Dense.pack ((data.drop 40).take 8) 8321 35 1 3 v13_48 = v13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_40 : Dense.pack (data.drop 40) 8321 35 1 3 0 = v13_40 :=
  Dense.suffix (start := 40) (count := 8) q13_48 p13_40

private noncomputable def v13_32 : Nat :=
  sevenBlock! data 8321 35 1 3 32 8 v13_40

private theorem p13_32 :
    Dense.pack ((data.drop 32).take 8) 8321 35 1 3 v13_40 = v13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_32 : Dense.pack (data.drop 32) 8321 35 1 3 0 = v13_32 :=
  Dense.suffix (start := 32) (count := 8) q13_40 p13_32

private noncomputable def v13_24 : Nat :=
  sevenBlock! data 8321 35 1 3 24 8 v13_32

private theorem p13_24 :
    Dense.pack ((data.drop 24).take 8) 8321 35 1 3 v13_32 = v13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_24 : Dense.pack (data.drop 24) 8321 35 1 3 0 = v13_24 :=
  Dense.suffix (start := 24) (count := 8) q13_32 p13_24

private noncomputable def v13_16 : Nat :=
  sevenBlock! data 8321 35 1 3 16 8 v13_24

private theorem p13_16 :
    Dense.pack ((data.drop 16).take 8) 8321 35 1 3 v13_24 = v13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_16 : Dense.pack (data.drop 16) 8321 35 1 3 0 = v13_16 :=
  Dense.suffix (start := 16) (count := 8) q13_24 p13_16

private noncomputable def v13_8 : Nat :=
  sevenBlock! data 8321 35 1 3 8 8 v13_16

private theorem p13_8 :
    Dense.pack ((data.drop 8).take 8) 8321 35 1 3 v13_16 = v13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_8 : Dense.pack (data.drop 8) 8321 35 1 3 0 = v13_8 :=
  Dense.suffix (start := 8) (count := 8) q13_16 p13_8

private theorem p13_0 : Dense.pack (data.take 8) 8321 35 1 3 v13_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed13 : Dense.widePack data 8321 35 1 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q13_8 p13_0

private noncomputable def v14_184 : Nat :=
  sevenBlock! data 8321 32 1 4 184 3 0

private theorem q14_184 : Dense.pack (data.drop 184) 8321 32 1 4 0 = v14_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v14_176 : Nat :=
  sevenBlock! data 8321 32 1 4 176 8 v14_184

private theorem p14_176 :
    Dense.pack ((data.drop 176).take 8) 8321 32 1 4 v14_184 = v14_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_176 : Dense.pack (data.drop 176) 8321 32 1 4 0 = v14_176 :=
  Dense.suffix (start := 176) (count := 8) q14_184 p14_176

private noncomputable def v14_168 : Nat :=
  sevenBlock! data 8321 32 1 4 168 8 v14_176

private theorem p14_168 :
    Dense.pack ((data.drop 168).take 8) 8321 32 1 4 v14_176 = v14_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_168 : Dense.pack (data.drop 168) 8321 32 1 4 0 = v14_168 :=
  Dense.suffix (start := 168) (count := 8) q14_176 p14_168

private noncomputable def v14_160 : Nat :=
  sevenBlock! data 8321 32 1 4 160 8 v14_168

private theorem p14_160 :
    Dense.pack ((data.drop 160).take 8) 8321 32 1 4 v14_168 = v14_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_160 : Dense.pack (data.drop 160) 8321 32 1 4 0 = v14_160 :=
  Dense.suffix (start := 160) (count := 8) q14_168 p14_160

private noncomputable def v14_152 : Nat :=
  sevenBlock! data 8321 32 1 4 152 8 v14_160

private theorem p14_152 :
    Dense.pack ((data.drop 152).take 8) 8321 32 1 4 v14_160 = v14_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_152 : Dense.pack (data.drop 152) 8321 32 1 4 0 = v14_152 :=
  Dense.suffix (start := 152) (count := 8) q14_160 p14_152

private noncomputable def v14_144 : Nat :=
  sevenBlock! data 8321 32 1 4 144 8 v14_152

private theorem p14_144 :
    Dense.pack ((data.drop 144).take 8) 8321 32 1 4 v14_152 = v14_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_144 : Dense.pack (data.drop 144) 8321 32 1 4 0 = v14_144 :=
  Dense.suffix (start := 144) (count := 8) q14_152 p14_144

private noncomputable def v14_136 : Nat :=
  sevenBlock! data 8321 32 1 4 136 8 v14_144

private theorem p14_136 :
    Dense.pack ((data.drop 136).take 8) 8321 32 1 4 v14_144 = v14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_136 : Dense.pack (data.drop 136) 8321 32 1 4 0 = v14_136 :=
  Dense.suffix (start := 136) (count := 8) q14_144 p14_136

private noncomputable def v14_128 : Nat :=
  sevenBlock! data 8321 32 1 4 128 8 v14_136

private theorem p14_128 :
    Dense.pack ((data.drop 128).take 8) 8321 32 1 4 v14_136 = v14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_128 : Dense.pack (data.drop 128) 8321 32 1 4 0 = v14_128 :=
  Dense.suffix (start := 128) (count := 8) q14_136 p14_128

private noncomputable def v14_120 : Nat :=
  sevenBlock! data 8321 32 1 4 120 8 v14_128

private theorem p14_120 :
    Dense.pack ((data.drop 120).take 8) 8321 32 1 4 v14_128 = v14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_120 : Dense.pack (data.drop 120) 8321 32 1 4 0 = v14_120 :=
  Dense.suffix (start := 120) (count := 8) q14_128 p14_120

private noncomputable def v14_112 : Nat :=
  sevenBlock! data 8321 32 1 4 112 8 v14_120

private theorem p14_112 :
    Dense.pack ((data.drop 112).take 8) 8321 32 1 4 v14_120 = v14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_112 : Dense.pack (data.drop 112) 8321 32 1 4 0 = v14_112 :=
  Dense.suffix (start := 112) (count := 8) q14_120 p14_112

private noncomputable def v14_104 : Nat :=
  sevenBlock! data 8321 32 1 4 104 8 v14_112

private theorem p14_104 :
    Dense.pack ((data.drop 104).take 8) 8321 32 1 4 v14_112 = v14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_104 : Dense.pack (data.drop 104) 8321 32 1 4 0 = v14_104 :=
  Dense.suffix (start := 104) (count := 8) q14_112 p14_104

private noncomputable def v14_96 : Nat :=
  sevenBlock! data 8321 32 1 4 96 8 v14_104

private theorem p14_96 :
    Dense.pack ((data.drop 96).take 8) 8321 32 1 4 v14_104 = v14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_96 : Dense.pack (data.drop 96) 8321 32 1 4 0 = v14_96 :=
  Dense.suffix (start := 96) (count := 8) q14_104 p14_96

private noncomputable def v14_88 : Nat :=
  sevenBlock! data 8321 32 1 4 88 8 v14_96

private theorem p14_88 :
    Dense.pack ((data.drop 88).take 8) 8321 32 1 4 v14_96 = v14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_88 : Dense.pack (data.drop 88) 8321 32 1 4 0 = v14_88 :=
  Dense.suffix (start := 88) (count := 8) q14_96 p14_88

private noncomputable def v14_80 : Nat :=
  sevenBlock! data 8321 32 1 4 80 8 v14_88

private theorem p14_80 :
    Dense.pack ((data.drop 80).take 8) 8321 32 1 4 v14_88 = v14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_80 : Dense.pack (data.drop 80) 8321 32 1 4 0 = v14_80 :=
  Dense.suffix (start := 80) (count := 8) q14_88 p14_80

private noncomputable def v14_72 : Nat :=
  sevenBlock! data 8321 32 1 4 72 8 v14_80

private theorem p14_72 :
    Dense.pack ((data.drop 72).take 8) 8321 32 1 4 v14_80 = v14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_72 : Dense.pack (data.drop 72) 8321 32 1 4 0 = v14_72 :=
  Dense.suffix (start := 72) (count := 8) q14_80 p14_72

private noncomputable def v14_64 : Nat :=
  sevenBlock! data 8321 32 1 4 64 8 v14_72

private theorem p14_64 :
    Dense.pack ((data.drop 64).take 8) 8321 32 1 4 v14_72 = v14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_64 : Dense.pack (data.drop 64) 8321 32 1 4 0 = v14_64 :=
  Dense.suffix (start := 64) (count := 8) q14_72 p14_64

private noncomputable def v14_56 : Nat :=
  sevenBlock! data 8321 32 1 4 56 8 v14_64

private theorem p14_56 :
    Dense.pack ((data.drop 56).take 8) 8321 32 1 4 v14_64 = v14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_56 : Dense.pack (data.drop 56) 8321 32 1 4 0 = v14_56 :=
  Dense.suffix (start := 56) (count := 8) q14_64 p14_56

private noncomputable def v14_48 : Nat :=
  sevenBlock! data 8321 32 1 4 48 8 v14_56

private theorem p14_48 :
    Dense.pack ((data.drop 48).take 8) 8321 32 1 4 v14_56 = v14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_48 : Dense.pack (data.drop 48) 8321 32 1 4 0 = v14_48 :=
  Dense.suffix (start := 48) (count := 8) q14_56 p14_48

private noncomputable def v14_40 : Nat :=
  sevenBlock! data 8321 32 1 4 40 8 v14_48

private theorem p14_40 :
    Dense.pack ((data.drop 40).take 8) 8321 32 1 4 v14_48 = v14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_40 : Dense.pack (data.drop 40) 8321 32 1 4 0 = v14_40 :=
  Dense.suffix (start := 40) (count := 8) q14_48 p14_40

private noncomputable def v14_32 : Nat :=
  sevenBlock! data 8321 32 1 4 32 8 v14_40

private theorem p14_32 :
    Dense.pack ((data.drop 32).take 8) 8321 32 1 4 v14_40 = v14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_32 : Dense.pack (data.drop 32) 8321 32 1 4 0 = v14_32 :=
  Dense.suffix (start := 32) (count := 8) q14_40 p14_32

private noncomputable def v14_24 : Nat :=
  sevenBlock! data 8321 32 1 4 24 8 v14_32

private theorem p14_24 :
    Dense.pack ((data.drop 24).take 8) 8321 32 1 4 v14_32 = v14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_24 : Dense.pack (data.drop 24) 8321 32 1 4 0 = v14_24 :=
  Dense.suffix (start := 24) (count := 8) q14_32 p14_24

private noncomputable def v14_16 : Nat :=
  sevenBlock! data 8321 32 1 4 16 8 v14_24

private theorem p14_16 :
    Dense.pack ((data.drop 16).take 8) 8321 32 1 4 v14_24 = v14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_16 : Dense.pack (data.drop 16) 8321 32 1 4 0 = v14_16 :=
  Dense.suffix (start := 16) (count := 8) q14_24 p14_16

private noncomputable def v14_8 : Nat :=
  sevenBlock! data 8321 32 1 4 8 8 v14_16

private theorem p14_8 :
    Dense.pack ((data.drop 8).take 8) 8321 32 1 4 v14_16 = v14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_8 : Dense.pack (data.drop 8) 8321 32 1 4 0 = v14_8 :=
  Dense.suffix (start := 8) (count := 8) q14_16 p14_8

private theorem p14_0 : Dense.pack (data.take 8) 8321 32 1 4 v14_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed14 : Dense.widePack data 8321 32 1 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q14_8 p14_0

private noncomputable def v15_184 : Nat :=
  sevenBlock! data 8321 31 1 5 184 3 0

private theorem q15_184 : Dense.pack (data.drop 184) 8321 31 1 5 0 = v15_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v15_176 : Nat :=
  sevenBlock! data 8321 31 1 5 176 8 v15_184

private theorem p15_176 :
    Dense.pack ((data.drop 176).take 8) 8321 31 1 5 v15_184 = v15_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_176 : Dense.pack (data.drop 176) 8321 31 1 5 0 = v15_176 :=
  Dense.suffix (start := 176) (count := 8) q15_184 p15_176

private noncomputable def v15_168 : Nat :=
  sevenBlock! data 8321 31 1 5 168 8 v15_176

private theorem p15_168 :
    Dense.pack ((data.drop 168).take 8) 8321 31 1 5 v15_176 = v15_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_168 : Dense.pack (data.drop 168) 8321 31 1 5 0 = v15_168 :=
  Dense.suffix (start := 168) (count := 8) q15_176 p15_168

private noncomputable def v15_160 : Nat :=
  sevenBlock! data 8321 31 1 5 160 8 v15_168

private theorem p15_160 :
    Dense.pack ((data.drop 160).take 8) 8321 31 1 5 v15_168 = v15_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_160 : Dense.pack (data.drop 160) 8321 31 1 5 0 = v15_160 :=
  Dense.suffix (start := 160) (count := 8) q15_168 p15_160

private noncomputable def v15_152 : Nat :=
  sevenBlock! data 8321 31 1 5 152 8 v15_160

private theorem p15_152 :
    Dense.pack ((data.drop 152).take 8) 8321 31 1 5 v15_160 = v15_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_152 : Dense.pack (data.drop 152) 8321 31 1 5 0 = v15_152 :=
  Dense.suffix (start := 152) (count := 8) q15_160 p15_152

private noncomputable def v15_144 : Nat :=
  sevenBlock! data 8321 31 1 5 144 8 v15_152

private theorem p15_144 :
    Dense.pack ((data.drop 144).take 8) 8321 31 1 5 v15_152 = v15_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_144 : Dense.pack (data.drop 144) 8321 31 1 5 0 = v15_144 :=
  Dense.suffix (start := 144) (count := 8) q15_152 p15_144

private noncomputable def v15_136 : Nat :=
  sevenBlock! data 8321 31 1 5 136 8 v15_144

private theorem p15_136 :
    Dense.pack ((data.drop 136).take 8) 8321 31 1 5 v15_144 = v15_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_136 : Dense.pack (data.drop 136) 8321 31 1 5 0 = v15_136 :=
  Dense.suffix (start := 136) (count := 8) q15_144 p15_136

private noncomputable def v15_128 : Nat :=
  sevenBlock! data 8321 31 1 5 128 8 v15_136

private theorem p15_128 :
    Dense.pack ((data.drop 128).take 8) 8321 31 1 5 v15_136 = v15_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_128 : Dense.pack (data.drop 128) 8321 31 1 5 0 = v15_128 :=
  Dense.suffix (start := 128) (count := 8) q15_136 p15_128

private noncomputable def v15_120 : Nat :=
  sevenBlock! data 8321 31 1 5 120 8 v15_128

private theorem p15_120 :
    Dense.pack ((data.drop 120).take 8) 8321 31 1 5 v15_128 = v15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_120 : Dense.pack (data.drop 120) 8321 31 1 5 0 = v15_120 :=
  Dense.suffix (start := 120) (count := 8) q15_128 p15_120

private noncomputable def v15_112 : Nat :=
  sevenBlock! data 8321 31 1 5 112 8 v15_120

private theorem p15_112 :
    Dense.pack ((data.drop 112).take 8) 8321 31 1 5 v15_120 = v15_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_112 : Dense.pack (data.drop 112) 8321 31 1 5 0 = v15_112 :=
  Dense.suffix (start := 112) (count := 8) q15_120 p15_112

private noncomputable def v15_104 : Nat :=
  sevenBlock! data 8321 31 1 5 104 8 v15_112

private theorem p15_104 :
    Dense.pack ((data.drop 104).take 8) 8321 31 1 5 v15_112 = v15_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_104 : Dense.pack (data.drop 104) 8321 31 1 5 0 = v15_104 :=
  Dense.suffix (start := 104) (count := 8) q15_112 p15_104

private noncomputable def v15_96 : Nat :=
  sevenBlock! data 8321 31 1 5 96 8 v15_104

private theorem p15_96 :
    Dense.pack ((data.drop 96).take 8) 8321 31 1 5 v15_104 = v15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_96 : Dense.pack (data.drop 96) 8321 31 1 5 0 = v15_96 :=
  Dense.suffix (start := 96) (count := 8) q15_104 p15_96

private noncomputable def v15_88 : Nat :=
  sevenBlock! data 8321 31 1 5 88 8 v15_96

private theorem p15_88 :
    Dense.pack ((data.drop 88).take 8) 8321 31 1 5 v15_96 = v15_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_88 : Dense.pack (data.drop 88) 8321 31 1 5 0 = v15_88 :=
  Dense.suffix (start := 88) (count := 8) q15_96 p15_88

private noncomputable def v15_80 : Nat :=
  sevenBlock! data 8321 31 1 5 80 8 v15_88

private theorem p15_80 :
    Dense.pack ((data.drop 80).take 8) 8321 31 1 5 v15_88 = v15_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_80 : Dense.pack (data.drop 80) 8321 31 1 5 0 = v15_80 :=
  Dense.suffix (start := 80) (count := 8) q15_88 p15_80

private noncomputable def v15_72 : Nat :=
  sevenBlock! data 8321 31 1 5 72 8 v15_80

private theorem p15_72 :
    Dense.pack ((data.drop 72).take 8) 8321 31 1 5 v15_80 = v15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_72 : Dense.pack (data.drop 72) 8321 31 1 5 0 = v15_72 :=
  Dense.suffix (start := 72) (count := 8) q15_80 p15_72

private noncomputable def v15_64 : Nat :=
  sevenBlock! data 8321 31 1 5 64 8 v15_72

private theorem p15_64 :
    Dense.pack ((data.drop 64).take 8) 8321 31 1 5 v15_72 = v15_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_64 : Dense.pack (data.drop 64) 8321 31 1 5 0 = v15_64 :=
  Dense.suffix (start := 64) (count := 8) q15_72 p15_64

private noncomputable def v15_56 : Nat :=
  sevenBlock! data 8321 31 1 5 56 8 v15_64

private theorem p15_56 :
    Dense.pack ((data.drop 56).take 8) 8321 31 1 5 v15_64 = v15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_56 : Dense.pack (data.drop 56) 8321 31 1 5 0 = v15_56 :=
  Dense.suffix (start := 56) (count := 8) q15_64 p15_56

private noncomputable def v15_48 : Nat :=
  sevenBlock! data 8321 31 1 5 48 8 v15_56

private theorem p15_48 :
    Dense.pack ((data.drop 48).take 8) 8321 31 1 5 v15_56 = v15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_48 : Dense.pack (data.drop 48) 8321 31 1 5 0 = v15_48 :=
  Dense.suffix (start := 48) (count := 8) q15_56 p15_48

private noncomputable def v15_40 : Nat :=
  sevenBlock! data 8321 31 1 5 40 8 v15_48

private theorem p15_40 :
    Dense.pack ((data.drop 40).take 8) 8321 31 1 5 v15_48 = v15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_40 : Dense.pack (data.drop 40) 8321 31 1 5 0 = v15_40 :=
  Dense.suffix (start := 40) (count := 8) q15_48 p15_40

private noncomputable def v15_32 : Nat :=
  sevenBlock! data 8321 31 1 5 32 8 v15_40

private theorem p15_32 :
    Dense.pack ((data.drop 32).take 8) 8321 31 1 5 v15_40 = v15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_32 : Dense.pack (data.drop 32) 8321 31 1 5 0 = v15_32 :=
  Dense.suffix (start := 32) (count := 8) q15_40 p15_32

private noncomputable def v15_24 : Nat :=
  sevenBlock! data 8321 31 1 5 24 8 v15_32

private theorem p15_24 :
    Dense.pack ((data.drop 24).take 8) 8321 31 1 5 v15_32 = v15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_24 : Dense.pack (data.drop 24) 8321 31 1 5 0 = v15_24 :=
  Dense.suffix (start := 24) (count := 8) q15_32 p15_24

private noncomputable def v15_16 : Nat :=
  sevenBlock! data 8321 31 1 5 16 8 v15_24

private theorem p15_16 :
    Dense.pack ((data.drop 16).take 8) 8321 31 1 5 v15_24 = v15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_16 : Dense.pack (data.drop 16) 8321 31 1 5 0 = v15_16 :=
  Dense.suffix (start := 16) (count := 8) q15_24 p15_16

private noncomputable def v15_8 : Nat :=
  sevenBlock! data 8321 31 1 5 8 8 v15_16

private theorem p15_8 :
    Dense.pack ((data.drop 8).take 8) 8321 31 1 5 v15_16 = v15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_8 : Dense.pack (data.drop 8) 8321 31 1 5 0 = v15_8 :=
  Dense.suffix (start := 8) (count := 8) q15_16 p15_8

private theorem p15_0 : Dense.pack (data.take 8) 8321 31 1 5 v15_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed15 : Dense.widePack data 8321 31 1 5 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q15_8 p15_0

private noncomputable def v16_184 : Nat :=
  sevenBlock! data 8321 18 1 6 184 3 0

private theorem q16_184 : Dense.pack (data.drop 184) 8321 18 1 6 0 = v16_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v16_176 : Nat :=
  sevenBlock! data 8321 18 1 6 176 8 v16_184

private theorem p16_176 :
    Dense.pack ((data.drop 176).take 8) 8321 18 1 6 v16_184 = v16_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_176 : Dense.pack (data.drop 176) 8321 18 1 6 0 = v16_176 :=
  Dense.suffix (start := 176) (count := 8) q16_184 p16_176

private noncomputable def v16_168 : Nat :=
  sevenBlock! data 8321 18 1 6 168 8 v16_176

private theorem p16_168 :
    Dense.pack ((data.drop 168).take 8) 8321 18 1 6 v16_176 = v16_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_168 : Dense.pack (data.drop 168) 8321 18 1 6 0 = v16_168 :=
  Dense.suffix (start := 168) (count := 8) q16_176 p16_168

private noncomputable def v16_160 : Nat :=
  sevenBlock! data 8321 18 1 6 160 8 v16_168

private theorem p16_160 :
    Dense.pack ((data.drop 160).take 8) 8321 18 1 6 v16_168 = v16_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_160 : Dense.pack (data.drop 160) 8321 18 1 6 0 = v16_160 :=
  Dense.suffix (start := 160) (count := 8) q16_168 p16_160

private noncomputable def v16_152 : Nat :=
  sevenBlock! data 8321 18 1 6 152 8 v16_160

private theorem p16_152 :
    Dense.pack ((data.drop 152).take 8) 8321 18 1 6 v16_160 = v16_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_152 : Dense.pack (data.drop 152) 8321 18 1 6 0 = v16_152 :=
  Dense.suffix (start := 152) (count := 8) q16_160 p16_152

private noncomputable def v16_144 : Nat :=
  sevenBlock! data 8321 18 1 6 144 8 v16_152

private theorem p16_144 :
    Dense.pack ((data.drop 144).take 8) 8321 18 1 6 v16_152 = v16_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_144 : Dense.pack (data.drop 144) 8321 18 1 6 0 = v16_144 :=
  Dense.suffix (start := 144) (count := 8) q16_152 p16_144

private noncomputable def v16_136 : Nat :=
  sevenBlock! data 8321 18 1 6 136 8 v16_144

private theorem p16_136 :
    Dense.pack ((data.drop 136).take 8) 8321 18 1 6 v16_144 = v16_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_136 : Dense.pack (data.drop 136) 8321 18 1 6 0 = v16_136 :=
  Dense.suffix (start := 136) (count := 8) q16_144 p16_136

private noncomputable def v16_128 : Nat :=
  sevenBlock! data 8321 18 1 6 128 8 v16_136

private theorem p16_128 :
    Dense.pack ((data.drop 128).take 8) 8321 18 1 6 v16_136 = v16_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_128 : Dense.pack (data.drop 128) 8321 18 1 6 0 = v16_128 :=
  Dense.suffix (start := 128) (count := 8) q16_136 p16_128

private noncomputable def v16_120 : Nat :=
  sevenBlock! data 8321 18 1 6 120 8 v16_128

private theorem p16_120 :
    Dense.pack ((data.drop 120).take 8) 8321 18 1 6 v16_128 = v16_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_120 : Dense.pack (data.drop 120) 8321 18 1 6 0 = v16_120 :=
  Dense.suffix (start := 120) (count := 8) q16_128 p16_120

private noncomputable def v16_112 : Nat :=
  sevenBlock! data 8321 18 1 6 112 8 v16_120

private theorem p16_112 :
    Dense.pack ((data.drop 112).take 8) 8321 18 1 6 v16_120 = v16_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_112 : Dense.pack (data.drop 112) 8321 18 1 6 0 = v16_112 :=
  Dense.suffix (start := 112) (count := 8) q16_120 p16_112

private noncomputable def v16_104 : Nat :=
  sevenBlock! data 8321 18 1 6 104 8 v16_112

private theorem p16_104 :
    Dense.pack ((data.drop 104).take 8) 8321 18 1 6 v16_112 = v16_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_104 : Dense.pack (data.drop 104) 8321 18 1 6 0 = v16_104 :=
  Dense.suffix (start := 104) (count := 8) q16_112 p16_104

private noncomputable def v16_96 : Nat :=
  sevenBlock! data 8321 18 1 6 96 8 v16_104

private theorem p16_96 :
    Dense.pack ((data.drop 96).take 8) 8321 18 1 6 v16_104 = v16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_96 : Dense.pack (data.drop 96) 8321 18 1 6 0 = v16_96 :=
  Dense.suffix (start := 96) (count := 8) q16_104 p16_96

private noncomputable def v16_88 : Nat :=
  sevenBlock! data 8321 18 1 6 88 8 v16_96

private theorem p16_88 :
    Dense.pack ((data.drop 88).take 8) 8321 18 1 6 v16_96 = v16_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_88 : Dense.pack (data.drop 88) 8321 18 1 6 0 = v16_88 :=
  Dense.suffix (start := 88) (count := 8) q16_96 p16_88

private noncomputable def v16_80 : Nat :=
  sevenBlock! data 8321 18 1 6 80 8 v16_88

private theorem p16_80 :
    Dense.pack ((data.drop 80).take 8) 8321 18 1 6 v16_88 = v16_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_80 : Dense.pack (data.drop 80) 8321 18 1 6 0 = v16_80 :=
  Dense.suffix (start := 80) (count := 8) q16_88 p16_80

private noncomputable def v16_72 : Nat :=
  sevenBlock! data 8321 18 1 6 72 8 v16_80

private theorem p16_72 :
    Dense.pack ((data.drop 72).take 8) 8321 18 1 6 v16_80 = v16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_72 : Dense.pack (data.drop 72) 8321 18 1 6 0 = v16_72 :=
  Dense.suffix (start := 72) (count := 8) q16_80 p16_72

private noncomputable def v16_64 : Nat :=
  sevenBlock! data 8321 18 1 6 64 8 v16_72

private theorem p16_64 :
    Dense.pack ((data.drop 64).take 8) 8321 18 1 6 v16_72 = v16_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_64 : Dense.pack (data.drop 64) 8321 18 1 6 0 = v16_64 :=
  Dense.suffix (start := 64) (count := 8) q16_72 p16_64

private noncomputable def v16_56 : Nat :=
  sevenBlock! data 8321 18 1 6 56 8 v16_64

private theorem p16_56 :
    Dense.pack ((data.drop 56).take 8) 8321 18 1 6 v16_64 = v16_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_56 : Dense.pack (data.drop 56) 8321 18 1 6 0 = v16_56 :=
  Dense.suffix (start := 56) (count := 8) q16_64 p16_56

private noncomputable def v16_48 : Nat :=
  sevenBlock! data 8321 18 1 6 48 8 v16_56

private theorem p16_48 :
    Dense.pack ((data.drop 48).take 8) 8321 18 1 6 v16_56 = v16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_48 : Dense.pack (data.drop 48) 8321 18 1 6 0 = v16_48 :=
  Dense.suffix (start := 48) (count := 8) q16_56 p16_48

private noncomputable def v16_40 : Nat :=
  sevenBlock! data 8321 18 1 6 40 8 v16_48

private theorem p16_40 :
    Dense.pack ((data.drop 40).take 8) 8321 18 1 6 v16_48 = v16_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_40 : Dense.pack (data.drop 40) 8321 18 1 6 0 = v16_40 :=
  Dense.suffix (start := 40) (count := 8) q16_48 p16_40

private noncomputable def v16_32 : Nat :=
  sevenBlock! data 8321 18 1 6 32 8 v16_40

private theorem p16_32 :
    Dense.pack ((data.drop 32).take 8) 8321 18 1 6 v16_40 = v16_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_32 : Dense.pack (data.drop 32) 8321 18 1 6 0 = v16_32 :=
  Dense.suffix (start := 32) (count := 8) q16_40 p16_32

private noncomputable def v16_24 : Nat :=
  sevenBlock! data 8321 18 1 6 24 8 v16_32

private theorem p16_24 :
    Dense.pack ((data.drop 24).take 8) 8321 18 1 6 v16_32 = v16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_24 : Dense.pack (data.drop 24) 8321 18 1 6 0 = v16_24 :=
  Dense.suffix (start := 24) (count := 8) q16_32 p16_24

private noncomputable def v16_16 : Nat :=
  sevenBlock! data 8321 18 1 6 16 8 v16_24

private theorem p16_16 :
    Dense.pack ((data.drop 16).take 8) 8321 18 1 6 v16_24 = v16_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_16 : Dense.pack (data.drop 16) 8321 18 1 6 0 = v16_16 :=
  Dense.suffix (start := 16) (count := 8) q16_24 p16_16

private noncomputable def v16_8 : Nat :=
  sevenBlock! data 8321 18 1 6 8 8 v16_16

private theorem p16_8 :
    Dense.pack ((data.drop 8).take 8) 8321 18 1 6 v16_16 = v16_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_8 : Dense.pack (data.drop 8) 8321 18 1 6 0 = v16_8 :=
  Dense.suffix (start := 8) (count := 8) q16_16 p16_8

private theorem p16_0 : Dense.pack (data.take 8) 8321 18 1 6 v16_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed16 : Dense.widePack data 8321 18 1 6 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q16_8 p16_0

private noncomputable def v17_184 : Nat :=
  sevenBlock! data 8321 6 1 7 184 3 0

private theorem q17_184 : Dense.pack (data.drop 184) 8321 6 1 7 0 = v17_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v17_176 : Nat :=
  sevenBlock! data 8321 6 1 7 176 8 v17_184

private theorem p17_176 :
    Dense.pack ((data.drop 176).take 8) 8321 6 1 7 v17_184 = v17_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_176 : Dense.pack (data.drop 176) 8321 6 1 7 0 = v17_176 :=
  Dense.suffix (start := 176) (count := 8) q17_184 p17_176

private noncomputable def v17_168 : Nat :=
  sevenBlock! data 8321 6 1 7 168 8 v17_176

private theorem p17_168 :
    Dense.pack ((data.drop 168).take 8) 8321 6 1 7 v17_176 = v17_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_168 : Dense.pack (data.drop 168) 8321 6 1 7 0 = v17_168 :=
  Dense.suffix (start := 168) (count := 8) q17_176 p17_168

private noncomputable def v17_160 : Nat :=
  sevenBlock! data 8321 6 1 7 160 8 v17_168

private theorem p17_160 :
    Dense.pack ((data.drop 160).take 8) 8321 6 1 7 v17_168 = v17_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_160 : Dense.pack (data.drop 160) 8321 6 1 7 0 = v17_160 :=
  Dense.suffix (start := 160) (count := 8) q17_168 p17_160

private noncomputable def v17_152 : Nat :=
  sevenBlock! data 8321 6 1 7 152 8 v17_160

private theorem p17_152 :
    Dense.pack ((data.drop 152).take 8) 8321 6 1 7 v17_160 = v17_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_152 : Dense.pack (data.drop 152) 8321 6 1 7 0 = v17_152 :=
  Dense.suffix (start := 152) (count := 8) q17_160 p17_152

private noncomputable def v17_144 : Nat :=
  sevenBlock! data 8321 6 1 7 144 8 v17_152

private theorem p17_144 :
    Dense.pack ((data.drop 144).take 8) 8321 6 1 7 v17_152 = v17_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_144 : Dense.pack (data.drop 144) 8321 6 1 7 0 = v17_144 :=
  Dense.suffix (start := 144) (count := 8) q17_152 p17_144

private noncomputable def v17_136 : Nat :=
  sevenBlock! data 8321 6 1 7 136 8 v17_144

private theorem p17_136 :
    Dense.pack ((data.drop 136).take 8) 8321 6 1 7 v17_144 = v17_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_136 : Dense.pack (data.drop 136) 8321 6 1 7 0 = v17_136 :=
  Dense.suffix (start := 136) (count := 8) q17_144 p17_136

private noncomputable def v17_128 : Nat :=
  sevenBlock! data 8321 6 1 7 128 8 v17_136

private theorem p17_128 :
    Dense.pack ((data.drop 128).take 8) 8321 6 1 7 v17_136 = v17_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_128 : Dense.pack (data.drop 128) 8321 6 1 7 0 = v17_128 :=
  Dense.suffix (start := 128) (count := 8) q17_136 p17_128

private noncomputable def v17_120 : Nat :=
  sevenBlock! data 8321 6 1 7 120 8 v17_128

private theorem p17_120 :
    Dense.pack ((data.drop 120).take 8) 8321 6 1 7 v17_128 = v17_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_120 : Dense.pack (data.drop 120) 8321 6 1 7 0 = v17_120 :=
  Dense.suffix (start := 120) (count := 8) q17_128 p17_120

private noncomputable def v17_112 : Nat :=
  sevenBlock! data 8321 6 1 7 112 8 v17_120

private theorem p17_112 :
    Dense.pack ((data.drop 112).take 8) 8321 6 1 7 v17_120 = v17_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_112 : Dense.pack (data.drop 112) 8321 6 1 7 0 = v17_112 :=
  Dense.suffix (start := 112) (count := 8) q17_120 p17_112

private noncomputable def v17_104 : Nat :=
  sevenBlock! data 8321 6 1 7 104 8 v17_112

private theorem p17_104 :
    Dense.pack ((data.drop 104).take 8) 8321 6 1 7 v17_112 = v17_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_104 : Dense.pack (data.drop 104) 8321 6 1 7 0 = v17_104 :=
  Dense.suffix (start := 104) (count := 8) q17_112 p17_104

private noncomputable def v17_96 : Nat :=
  sevenBlock! data 8321 6 1 7 96 8 v17_104

private theorem p17_96 :
    Dense.pack ((data.drop 96).take 8) 8321 6 1 7 v17_104 = v17_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_96 : Dense.pack (data.drop 96) 8321 6 1 7 0 = v17_96 :=
  Dense.suffix (start := 96) (count := 8) q17_104 p17_96

private noncomputable def v17_88 : Nat :=
  sevenBlock! data 8321 6 1 7 88 8 v17_96

private theorem p17_88 :
    Dense.pack ((data.drop 88).take 8) 8321 6 1 7 v17_96 = v17_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_88 : Dense.pack (data.drop 88) 8321 6 1 7 0 = v17_88 :=
  Dense.suffix (start := 88) (count := 8) q17_96 p17_88

private noncomputable def v17_80 : Nat :=
  sevenBlock! data 8321 6 1 7 80 8 v17_88

private theorem p17_80 :
    Dense.pack ((data.drop 80).take 8) 8321 6 1 7 v17_88 = v17_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_80 : Dense.pack (data.drop 80) 8321 6 1 7 0 = v17_80 :=
  Dense.suffix (start := 80) (count := 8) q17_88 p17_80

private noncomputable def v17_72 : Nat :=
  sevenBlock! data 8321 6 1 7 72 8 v17_80

private theorem p17_72 :
    Dense.pack ((data.drop 72).take 8) 8321 6 1 7 v17_80 = v17_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_72 : Dense.pack (data.drop 72) 8321 6 1 7 0 = v17_72 :=
  Dense.suffix (start := 72) (count := 8) q17_80 p17_72

private noncomputable def v17_64 : Nat :=
  sevenBlock! data 8321 6 1 7 64 8 v17_72

private theorem p17_64 :
    Dense.pack ((data.drop 64).take 8) 8321 6 1 7 v17_72 = v17_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_64 : Dense.pack (data.drop 64) 8321 6 1 7 0 = v17_64 :=
  Dense.suffix (start := 64) (count := 8) q17_72 p17_64

private noncomputable def v17_56 : Nat :=
  sevenBlock! data 8321 6 1 7 56 8 v17_64

private theorem p17_56 :
    Dense.pack ((data.drop 56).take 8) 8321 6 1 7 v17_64 = v17_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_56 : Dense.pack (data.drop 56) 8321 6 1 7 0 = v17_56 :=
  Dense.suffix (start := 56) (count := 8) q17_64 p17_56

private noncomputable def v17_48 : Nat :=
  sevenBlock! data 8321 6 1 7 48 8 v17_56

private theorem p17_48 :
    Dense.pack ((data.drop 48).take 8) 8321 6 1 7 v17_56 = v17_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_48 : Dense.pack (data.drop 48) 8321 6 1 7 0 = v17_48 :=
  Dense.suffix (start := 48) (count := 8) q17_56 p17_48

private noncomputable def v17_40 : Nat :=
  sevenBlock! data 8321 6 1 7 40 8 v17_48

private theorem p17_40 :
    Dense.pack ((data.drop 40).take 8) 8321 6 1 7 v17_48 = v17_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_40 : Dense.pack (data.drop 40) 8321 6 1 7 0 = v17_40 :=
  Dense.suffix (start := 40) (count := 8) q17_48 p17_40

private noncomputable def v17_32 : Nat :=
  sevenBlock! data 8321 6 1 7 32 8 v17_40

private theorem p17_32 :
    Dense.pack ((data.drop 32).take 8) 8321 6 1 7 v17_40 = v17_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_32 : Dense.pack (data.drop 32) 8321 6 1 7 0 = v17_32 :=
  Dense.suffix (start := 32) (count := 8) q17_40 p17_32

private noncomputable def v17_24 : Nat :=
  sevenBlock! data 8321 6 1 7 24 8 v17_32

private theorem p17_24 :
    Dense.pack ((data.drop 24).take 8) 8321 6 1 7 v17_32 = v17_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_24 : Dense.pack (data.drop 24) 8321 6 1 7 0 = v17_24 :=
  Dense.suffix (start := 24) (count := 8) q17_32 p17_24

private noncomputable def v17_16 : Nat :=
  sevenBlock! data 8321 6 1 7 16 8 v17_24

private theorem p17_16 :
    Dense.pack ((data.drop 16).take 8) 8321 6 1 7 v17_24 = v17_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_16 : Dense.pack (data.drop 16) 8321 6 1 7 0 = v17_16 :=
  Dense.suffix (start := 16) (count := 8) q17_24 p17_16

private noncomputable def v17_8 : Nat :=
  sevenBlock! data 8321 6 1 7 8 8 v17_16

private theorem p17_8 :
    Dense.pack ((data.drop 8).take 8) 8321 6 1 7 v17_16 = v17_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q17_8 : Dense.pack (data.drop 8) 8321 6 1 7 0 = v17_8 :=
  Dense.suffix (start := 8) (count := 8) q17_16 p17_8

private theorem p17_0 : Dense.pack (data.take 8) 8321 6 1 7 v17_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed17 : Dense.widePack data 8321 6 1 7 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q17_8 p17_0

end Erdos699.Peaks.Nine.P186
