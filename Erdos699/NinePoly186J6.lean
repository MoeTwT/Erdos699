module

public import Erdos699.NinePoly186Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Packed Taylor conditions for first coordinate 6
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.P186

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

open Erdos699.Seven.Jet

private noncomputable def v60_184 : Nat :=
  sevenBlock! data 8321 15 6 0 184 3 0

private theorem q60_184 : Dense.pack (data.drop 184) 8321 15 6 0 0 = v60_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v60_176 : Nat :=
  sevenBlock! data 8321 15 6 0 176 8 v60_184

private theorem p60_176 :
    Dense.pack ((data.drop 176).take 8) 8321 15 6 0 v60_184 = v60_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_176 : Dense.pack (data.drop 176) 8321 15 6 0 0 = v60_176 :=
  Dense.suffix (start := 176) (count := 8) q60_184 p60_176

private noncomputable def v60_168 : Nat :=
  sevenBlock! data 8321 15 6 0 168 8 v60_176

private theorem p60_168 :
    Dense.pack ((data.drop 168).take 8) 8321 15 6 0 v60_176 = v60_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_168 : Dense.pack (data.drop 168) 8321 15 6 0 0 = v60_168 :=
  Dense.suffix (start := 168) (count := 8) q60_176 p60_168

private noncomputable def v60_160 : Nat :=
  sevenBlock! data 8321 15 6 0 160 8 v60_168

private theorem p60_160 :
    Dense.pack ((data.drop 160).take 8) 8321 15 6 0 v60_168 = v60_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_160 : Dense.pack (data.drop 160) 8321 15 6 0 0 = v60_160 :=
  Dense.suffix (start := 160) (count := 8) q60_168 p60_160

private noncomputable def v60_152 : Nat :=
  sevenBlock! data 8321 15 6 0 152 8 v60_160

private theorem p60_152 :
    Dense.pack ((data.drop 152).take 8) 8321 15 6 0 v60_160 = v60_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_152 : Dense.pack (data.drop 152) 8321 15 6 0 0 = v60_152 :=
  Dense.suffix (start := 152) (count := 8) q60_160 p60_152

private noncomputable def v60_144 : Nat :=
  sevenBlock! data 8321 15 6 0 144 8 v60_152

private theorem p60_144 :
    Dense.pack ((data.drop 144).take 8) 8321 15 6 0 v60_152 = v60_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_144 : Dense.pack (data.drop 144) 8321 15 6 0 0 = v60_144 :=
  Dense.suffix (start := 144) (count := 8) q60_152 p60_144

private noncomputable def v60_136 : Nat :=
  sevenBlock! data 8321 15 6 0 136 8 v60_144

private theorem p60_136 :
    Dense.pack ((data.drop 136).take 8) 8321 15 6 0 v60_144 = v60_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_136 : Dense.pack (data.drop 136) 8321 15 6 0 0 = v60_136 :=
  Dense.suffix (start := 136) (count := 8) q60_144 p60_136

private noncomputable def v60_128 : Nat :=
  sevenBlock! data 8321 15 6 0 128 8 v60_136

private theorem p60_128 :
    Dense.pack ((data.drop 128).take 8) 8321 15 6 0 v60_136 = v60_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_128 : Dense.pack (data.drop 128) 8321 15 6 0 0 = v60_128 :=
  Dense.suffix (start := 128) (count := 8) q60_136 p60_128

private noncomputable def v60_120 : Nat :=
  sevenBlock! data 8321 15 6 0 120 8 v60_128

private theorem p60_120 :
    Dense.pack ((data.drop 120).take 8) 8321 15 6 0 v60_128 = v60_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_120 : Dense.pack (data.drop 120) 8321 15 6 0 0 = v60_120 :=
  Dense.suffix (start := 120) (count := 8) q60_128 p60_120

private noncomputable def v60_112 : Nat :=
  sevenBlock! data 8321 15 6 0 112 8 v60_120

private theorem p60_112 :
    Dense.pack ((data.drop 112).take 8) 8321 15 6 0 v60_120 = v60_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_112 : Dense.pack (data.drop 112) 8321 15 6 0 0 = v60_112 :=
  Dense.suffix (start := 112) (count := 8) q60_120 p60_112

private noncomputable def v60_104 : Nat :=
  sevenBlock! data 8321 15 6 0 104 8 v60_112

private theorem p60_104 :
    Dense.pack ((data.drop 104).take 8) 8321 15 6 0 v60_112 = v60_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_104 : Dense.pack (data.drop 104) 8321 15 6 0 0 = v60_104 :=
  Dense.suffix (start := 104) (count := 8) q60_112 p60_104

private noncomputable def v60_96 : Nat :=
  sevenBlock! data 8321 15 6 0 96 8 v60_104

private theorem p60_96 :
    Dense.pack ((data.drop 96).take 8) 8321 15 6 0 v60_104 = v60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_96 : Dense.pack (data.drop 96) 8321 15 6 0 0 = v60_96 :=
  Dense.suffix (start := 96) (count := 8) q60_104 p60_96

private noncomputable def v60_88 : Nat :=
  sevenBlock! data 8321 15 6 0 88 8 v60_96

private theorem p60_88 :
    Dense.pack ((data.drop 88).take 8) 8321 15 6 0 v60_96 = v60_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_88 : Dense.pack (data.drop 88) 8321 15 6 0 0 = v60_88 :=
  Dense.suffix (start := 88) (count := 8) q60_96 p60_88

private noncomputable def v60_80 : Nat :=
  sevenBlock! data 8321 15 6 0 80 8 v60_88

private theorem p60_80 :
    Dense.pack ((data.drop 80).take 8) 8321 15 6 0 v60_88 = v60_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_80 : Dense.pack (data.drop 80) 8321 15 6 0 0 = v60_80 :=
  Dense.suffix (start := 80) (count := 8) q60_88 p60_80

private noncomputable def v60_72 : Nat :=
  sevenBlock! data 8321 15 6 0 72 8 v60_80

private theorem p60_72 :
    Dense.pack ((data.drop 72).take 8) 8321 15 6 0 v60_80 = v60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_72 : Dense.pack (data.drop 72) 8321 15 6 0 0 = v60_72 :=
  Dense.suffix (start := 72) (count := 8) q60_80 p60_72

private noncomputable def v60_64 : Nat :=
  sevenBlock! data 8321 15 6 0 64 8 v60_72

private theorem p60_64 :
    Dense.pack ((data.drop 64).take 8) 8321 15 6 0 v60_72 = v60_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_64 : Dense.pack (data.drop 64) 8321 15 6 0 0 = v60_64 :=
  Dense.suffix (start := 64) (count := 8) q60_72 p60_64

private noncomputable def v60_56 : Nat :=
  sevenBlock! data 8321 15 6 0 56 8 v60_64

private theorem p60_56 :
    Dense.pack ((data.drop 56).take 8) 8321 15 6 0 v60_64 = v60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_56 : Dense.pack (data.drop 56) 8321 15 6 0 0 = v60_56 :=
  Dense.suffix (start := 56) (count := 8) q60_64 p60_56

private noncomputable def v60_48 : Nat :=
  sevenBlock! data 8321 15 6 0 48 8 v60_56

private theorem p60_48 :
    Dense.pack ((data.drop 48).take 8) 8321 15 6 0 v60_56 = v60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_48 : Dense.pack (data.drop 48) 8321 15 6 0 0 = v60_48 :=
  Dense.suffix (start := 48) (count := 8) q60_56 p60_48

private noncomputable def v60_40 : Nat :=
  sevenBlock! data 8321 15 6 0 40 8 v60_48

private theorem p60_40 :
    Dense.pack ((data.drop 40).take 8) 8321 15 6 0 v60_48 = v60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_40 : Dense.pack (data.drop 40) 8321 15 6 0 0 = v60_40 :=
  Dense.suffix (start := 40) (count := 8) q60_48 p60_40

private noncomputable def v60_32 : Nat :=
  sevenBlock! data 8321 15 6 0 32 8 v60_40

private theorem p60_32 :
    Dense.pack ((data.drop 32).take 8) 8321 15 6 0 v60_40 = v60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_32 : Dense.pack (data.drop 32) 8321 15 6 0 0 = v60_32 :=
  Dense.suffix (start := 32) (count := 8) q60_40 p60_32

private noncomputable def v60_24 : Nat :=
  sevenBlock! data 8321 15 6 0 24 8 v60_32

private theorem p60_24 :
    Dense.pack ((data.drop 24).take 8) 8321 15 6 0 v60_32 = v60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_24 : Dense.pack (data.drop 24) 8321 15 6 0 0 = v60_24 :=
  Dense.suffix (start := 24) (count := 8) q60_32 p60_24

private noncomputable def v60_16 : Nat :=
  sevenBlock! data 8321 15 6 0 16 8 v60_24

private theorem p60_16 :
    Dense.pack ((data.drop 16).take 8) 8321 15 6 0 v60_24 = v60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_16 : Dense.pack (data.drop 16) 8321 15 6 0 0 = v60_16 :=
  Dense.suffix (start := 16) (count := 8) q60_24 p60_16

private noncomputable def v60_8 : Nat :=
  sevenBlock! data 8321 15 6 0 8 8 v60_16

private theorem p60_8 :
    Dense.pack ((data.drop 8).take 8) 8321 15 6 0 v60_16 = v60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_8 : Dense.pack (data.drop 8) 8321 15 6 0 0 = v60_8 :=
  Dense.suffix (start := 8) (count := 8) q60_16 p60_8

private theorem p60_0 : Dense.pack (data.take 8) 8321 15 6 0 v60_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed60 : Dense.widePack data 8321 15 6 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q60_8 p60_0

private noncomputable def v61_184 : Nat :=
  sevenBlock! data 8321 18 6 1 184 3 0

private theorem q61_184 : Dense.pack (data.drop 184) 8321 18 6 1 0 = v61_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v61_176 : Nat :=
  sevenBlock! data 8321 18 6 1 176 8 v61_184

private theorem p61_176 :
    Dense.pack ((data.drop 176).take 8) 8321 18 6 1 v61_184 = v61_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_176 : Dense.pack (data.drop 176) 8321 18 6 1 0 = v61_176 :=
  Dense.suffix (start := 176) (count := 8) q61_184 p61_176

private noncomputable def v61_168 : Nat :=
  sevenBlock! data 8321 18 6 1 168 8 v61_176

private theorem p61_168 :
    Dense.pack ((data.drop 168).take 8) 8321 18 6 1 v61_176 = v61_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_168 : Dense.pack (data.drop 168) 8321 18 6 1 0 = v61_168 :=
  Dense.suffix (start := 168) (count := 8) q61_176 p61_168

private noncomputable def v61_160 : Nat :=
  sevenBlock! data 8321 18 6 1 160 8 v61_168

private theorem p61_160 :
    Dense.pack ((data.drop 160).take 8) 8321 18 6 1 v61_168 = v61_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_160 : Dense.pack (data.drop 160) 8321 18 6 1 0 = v61_160 :=
  Dense.suffix (start := 160) (count := 8) q61_168 p61_160

private noncomputable def v61_152 : Nat :=
  sevenBlock! data 8321 18 6 1 152 8 v61_160

private theorem p61_152 :
    Dense.pack ((data.drop 152).take 8) 8321 18 6 1 v61_160 = v61_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_152 : Dense.pack (data.drop 152) 8321 18 6 1 0 = v61_152 :=
  Dense.suffix (start := 152) (count := 8) q61_160 p61_152

private noncomputable def v61_144 : Nat :=
  sevenBlock! data 8321 18 6 1 144 8 v61_152

private theorem p61_144 :
    Dense.pack ((data.drop 144).take 8) 8321 18 6 1 v61_152 = v61_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_144 : Dense.pack (data.drop 144) 8321 18 6 1 0 = v61_144 :=
  Dense.suffix (start := 144) (count := 8) q61_152 p61_144

private noncomputable def v61_136 : Nat :=
  sevenBlock! data 8321 18 6 1 136 8 v61_144

private theorem p61_136 :
    Dense.pack ((data.drop 136).take 8) 8321 18 6 1 v61_144 = v61_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_136 : Dense.pack (data.drop 136) 8321 18 6 1 0 = v61_136 :=
  Dense.suffix (start := 136) (count := 8) q61_144 p61_136

private noncomputable def v61_128 : Nat :=
  sevenBlock! data 8321 18 6 1 128 8 v61_136

private theorem p61_128 :
    Dense.pack ((data.drop 128).take 8) 8321 18 6 1 v61_136 = v61_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_128 : Dense.pack (data.drop 128) 8321 18 6 1 0 = v61_128 :=
  Dense.suffix (start := 128) (count := 8) q61_136 p61_128

private noncomputable def v61_120 : Nat :=
  sevenBlock! data 8321 18 6 1 120 8 v61_128

private theorem p61_120 :
    Dense.pack ((data.drop 120).take 8) 8321 18 6 1 v61_128 = v61_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_120 : Dense.pack (data.drop 120) 8321 18 6 1 0 = v61_120 :=
  Dense.suffix (start := 120) (count := 8) q61_128 p61_120

private noncomputable def v61_112 : Nat :=
  sevenBlock! data 8321 18 6 1 112 8 v61_120

private theorem p61_112 :
    Dense.pack ((data.drop 112).take 8) 8321 18 6 1 v61_120 = v61_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_112 : Dense.pack (data.drop 112) 8321 18 6 1 0 = v61_112 :=
  Dense.suffix (start := 112) (count := 8) q61_120 p61_112

private noncomputable def v61_104 : Nat :=
  sevenBlock! data 8321 18 6 1 104 8 v61_112

private theorem p61_104 :
    Dense.pack ((data.drop 104).take 8) 8321 18 6 1 v61_112 = v61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_104 : Dense.pack (data.drop 104) 8321 18 6 1 0 = v61_104 :=
  Dense.suffix (start := 104) (count := 8) q61_112 p61_104

private noncomputable def v61_96 : Nat :=
  sevenBlock! data 8321 18 6 1 96 8 v61_104

private theorem p61_96 :
    Dense.pack ((data.drop 96).take 8) 8321 18 6 1 v61_104 = v61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_96 : Dense.pack (data.drop 96) 8321 18 6 1 0 = v61_96 :=
  Dense.suffix (start := 96) (count := 8) q61_104 p61_96

private noncomputable def v61_88 : Nat :=
  sevenBlock! data 8321 18 6 1 88 8 v61_96

private theorem p61_88 :
    Dense.pack ((data.drop 88).take 8) 8321 18 6 1 v61_96 = v61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_88 : Dense.pack (data.drop 88) 8321 18 6 1 0 = v61_88 :=
  Dense.suffix (start := 88) (count := 8) q61_96 p61_88

private noncomputable def v61_80 : Nat :=
  sevenBlock! data 8321 18 6 1 80 8 v61_88

private theorem p61_80 :
    Dense.pack ((data.drop 80).take 8) 8321 18 6 1 v61_88 = v61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_80 : Dense.pack (data.drop 80) 8321 18 6 1 0 = v61_80 :=
  Dense.suffix (start := 80) (count := 8) q61_88 p61_80

private noncomputable def v61_72 : Nat :=
  sevenBlock! data 8321 18 6 1 72 8 v61_80

private theorem p61_72 :
    Dense.pack ((data.drop 72).take 8) 8321 18 6 1 v61_80 = v61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_72 : Dense.pack (data.drop 72) 8321 18 6 1 0 = v61_72 :=
  Dense.suffix (start := 72) (count := 8) q61_80 p61_72

private noncomputable def v61_64 : Nat :=
  sevenBlock! data 8321 18 6 1 64 8 v61_72

private theorem p61_64 :
    Dense.pack ((data.drop 64).take 8) 8321 18 6 1 v61_72 = v61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_64 : Dense.pack (data.drop 64) 8321 18 6 1 0 = v61_64 :=
  Dense.suffix (start := 64) (count := 8) q61_72 p61_64

private noncomputable def v61_56 : Nat :=
  sevenBlock! data 8321 18 6 1 56 8 v61_64

private theorem p61_56 :
    Dense.pack ((data.drop 56).take 8) 8321 18 6 1 v61_64 = v61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_56 : Dense.pack (data.drop 56) 8321 18 6 1 0 = v61_56 :=
  Dense.suffix (start := 56) (count := 8) q61_64 p61_56

private noncomputable def v61_48 : Nat :=
  sevenBlock! data 8321 18 6 1 48 8 v61_56

private theorem p61_48 :
    Dense.pack ((data.drop 48).take 8) 8321 18 6 1 v61_56 = v61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_48 : Dense.pack (data.drop 48) 8321 18 6 1 0 = v61_48 :=
  Dense.suffix (start := 48) (count := 8) q61_56 p61_48

private noncomputable def v61_40 : Nat :=
  sevenBlock! data 8321 18 6 1 40 8 v61_48

private theorem p61_40 :
    Dense.pack ((data.drop 40).take 8) 8321 18 6 1 v61_48 = v61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_40 : Dense.pack (data.drop 40) 8321 18 6 1 0 = v61_40 :=
  Dense.suffix (start := 40) (count := 8) q61_48 p61_40

private noncomputable def v61_32 : Nat :=
  sevenBlock! data 8321 18 6 1 32 8 v61_40

private theorem p61_32 :
    Dense.pack ((data.drop 32).take 8) 8321 18 6 1 v61_40 = v61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_32 : Dense.pack (data.drop 32) 8321 18 6 1 0 = v61_32 :=
  Dense.suffix (start := 32) (count := 8) q61_40 p61_32

private noncomputable def v61_24 : Nat :=
  sevenBlock! data 8321 18 6 1 24 8 v61_32

private theorem p61_24 :
    Dense.pack ((data.drop 24).take 8) 8321 18 6 1 v61_32 = v61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_24 : Dense.pack (data.drop 24) 8321 18 6 1 0 = v61_24 :=
  Dense.suffix (start := 24) (count := 8) q61_32 p61_24

private noncomputable def v61_16 : Nat :=
  sevenBlock! data 8321 18 6 1 16 8 v61_24

private theorem p61_16 :
    Dense.pack ((data.drop 16).take 8) 8321 18 6 1 v61_24 = v61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_16 : Dense.pack (data.drop 16) 8321 18 6 1 0 = v61_16 :=
  Dense.suffix (start := 16) (count := 8) q61_24 p61_16

private noncomputable def v61_8 : Nat :=
  sevenBlock! data 8321 18 6 1 8 8 v61_16

private theorem p61_8 :
    Dense.pack ((data.drop 8).take 8) 8321 18 6 1 v61_16 = v61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_8 : Dense.pack (data.drop 8) 8321 18 6 1 0 = v61_8 :=
  Dense.suffix (start := 8) (count := 8) q61_16 p61_8

private theorem p61_0 : Dense.pack (data.take 8) 8321 18 6 1 v61_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed61 : Dense.widePack data 8321 18 6 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q61_8 p61_0

private noncomputable def v62_184 : Nat :=
  sevenBlock! data 8321 23 6 2 184 3 0

private theorem q62_184 : Dense.pack (data.drop 184) 8321 23 6 2 0 = v62_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v62_176 : Nat :=
  sevenBlock! data 8321 23 6 2 176 8 v62_184

private theorem p62_176 :
    Dense.pack ((data.drop 176).take 8) 8321 23 6 2 v62_184 = v62_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_176 : Dense.pack (data.drop 176) 8321 23 6 2 0 = v62_176 :=
  Dense.suffix (start := 176) (count := 8) q62_184 p62_176

private noncomputable def v62_168 : Nat :=
  sevenBlock! data 8321 23 6 2 168 8 v62_176

private theorem p62_168 :
    Dense.pack ((data.drop 168).take 8) 8321 23 6 2 v62_176 = v62_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_168 : Dense.pack (data.drop 168) 8321 23 6 2 0 = v62_168 :=
  Dense.suffix (start := 168) (count := 8) q62_176 p62_168

private noncomputable def v62_160 : Nat :=
  sevenBlock! data 8321 23 6 2 160 8 v62_168

private theorem p62_160 :
    Dense.pack ((data.drop 160).take 8) 8321 23 6 2 v62_168 = v62_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_160 : Dense.pack (data.drop 160) 8321 23 6 2 0 = v62_160 :=
  Dense.suffix (start := 160) (count := 8) q62_168 p62_160

private noncomputable def v62_152 : Nat :=
  sevenBlock! data 8321 23 6 2 152 8 v62_160

private theorem p62_152 :
    Dense.pack ((data.drop 152).take 8) 8321 23 6 2 v62_160 = v62_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_152 : Dense.pack (data.drop 152) 8321 23 6 2 0 = v62_152 :=
  Dense.suffix (start := 152) (count := 8) q62_160 p62_152

private noncomputable def v62_144 : Nat :=
  sevenBlock! data 8321 23 6 2 144 8 v62_152

private theorem p62_144 :
    Dense.pack ((data.drop 144).take 8) 8321 23 6 2 v62_152 = v62_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_144 : Dense.pack (data.drop 144) 8321 23 6 2 0 = v62_144 :=
  Dense.suffix (start := 144) (count := 8) q62_152 p62_144

private noncomputable def v62_136 : Nat :=
  sevenBlock! data 8321 23 6 2 136 8 v62_144

private theorem p62_136 :
    Dense.pack ((data.drop 136).take 8) 8321 23 6 2 v62_144 = v62_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_136 : Dense.pack (data.drop 136) 8321 23 6 2 0 = v62_136 :=
  Dense.suffix (start := 136) (count := 8) q62_144 p62_136

private noncomputable def v62_128 : Nat :=
  sevenBlock! data 8321 23 6 2 128 8 v62_136

private theorem p62_128 :
    Dense.pack ((data.drop 128).take 8) 8321 23 6 2 v62_136 = v62_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_128 : Dense.pack (data.drop 128) 8321 23 6 2 0 = v62_128 :=
  Dense.suffix (start := 128) (count := 8) q62_136 p62_128

private noncomputable def v62_120 : Nat :=
  sevenBlock! data 8321 23 6 2 120 8 v62_128

private theorem p62_120 :
    Dense.pack ((data.drop 120).take 8) 8321 23 6 2 v62_128 = v62_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_120 : Dense.pack (data.drop 120) 8321 23 6 2 0 = v62_120 :=
  Dense.suffix (start := 120) (count := 8) q62_128 p62_120

private noncomputable def v62_112 : Nat :=
  sevenBlock! data 8321 23 6 2 112 8 v62_120

private theorem p62_112 :
    Dense.pack ((data.drop 112).take 8) 8321 23 6 2 v62_120 = v62_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_112 : Dense.pack (data.drop 112) 8321 23 6 2 0 = v62_112 :=
  Dense.suffix (start := 112) (count := 8) q62_120 p62_112

private noncomputable def v62_104 : Nat :=
  sevenBlock! data 8321 23 6 2 104 8 v62_112

private theorem p62_104 :
    Dense.pack ((data.drop 104).take 8) 8321 23 6 2 v62_112 = v62_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_104 : Dense.pack (data.drop 104) 8321 23 6 2 0 = v62_104 :=
  Dense.suffix (start := 104) (count := 8) q62_112 p62_104

private noncomputable def v62_96 : Nat :=
  sevenBlock! data 8321 23 6 2 96 8 v62_104

private theorem p62_96 :
    Dense.pack ((data.drop 96).take 8) 8321 23 6 2 v62_104 = v62_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_96 : Dense.pack (data.drop 96) 8321 23 6 2 0 = v62_96 :=
  Dense.suffix (start := 96) (count := 8) q62_104 p62_96

private noncomputable def v62_88 : Nat :=
  sevenBlock! data 8321 23 6 2 88 8 v62_96

private theorem p62_88 :
    Dense.pack ((data.drop 88).take 8) 8321 23 6 2 v62_96 = v62_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_88 : Dense.pack (data.drop 88) 8321 23 6 2 0 = v62_88 :=
  Dense.suffix (start := 88) (count := 8) q62_96 p62_88

private noncomputable def v62_80 : Nat :=
  sevenBlock! data 8321 23 6 2 80 8 v62_88

private theorem p62_80 :
    Dense.pack ((data.drop 80).take 8) 8321 23 6 2 v62_88 = v62_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_80 : Dense.pack (data.drop 80) 8321 23 6 2 0 = v62_80 :=
  Dense.suffix (start := 80) (count := 8) q62_88 p62_80

private noncomputable def v62_72 : Nat :=
  sevenBlock! data 8321 23 6 2 72 8 v62_80

private theorem p62_72 :
    Dense.pack ((data.drop 72).take 8) 8321 23 6 2 v62_80 = v62_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_72 : Dense.pack (data.drop 72) 8321 23 6 2 0 = v62_72 :=
  Dense.suffix (start := 72) (count := 8) q62_80 p62_72

private noncomputable def v62_64 : Nat :=
  sevenBlock! data 8321 23 6 2 64 8 v62_72

private theorem p62_64 :
    Dense.pack ((data.drop 64).take 8) 8321 23 6 2 v62_72 = v62_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_64 : Dense.pack (data.drop 64) 8321 23 6 2 0 = v62_64 :=
  Dense.suffix (start := 64) (count := 8) q62_72 p62_64

private noncomputable def v62_56 : Nat :=
  sevenBlock! data 8321 23 6 2 56 8 v62_64

private theorem p62_56 :
    Dense.pack ((data.drop 56).take 8) 8321 23 6 2 v62_64 = v62_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_56 : Dense.pack (data.drop 56) 8321 23 6 2 0 = v62_56 :=
  Dense.suffix (start := 56) (count := 8) q62_64 p62_56

private noncomputable def v62_48 : Nat :=
  sevenBlock! data 8321 23 6 2 48 8 v62_56

private theorem p62_48 :
    Dense.pack ((data.drop 48).take 8) 8321 23 6 2 v62_56 = v62_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_48 : Dense.pack (data.drop 48) 8321 23 6 2 0 = v62_48 :=
  Dense.suffix (start := 48) (count := 8) q62_56 p62_48

private noncomputable def v62_40 : Nat :=
  sevenBlock! data 8321 23 6 2 40 8 v62_48

private theorem p62_40 :
    Dense.pack ((data.drop 40).take 8) 8321 23 6 2 v62_48 = v62_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_40 : Dense.pack (data.drop 40) 8321 23 6 2 0 = v62_40 :=
  Dense.suffix (start := 40) (count := 8) q62_48 p62_40

private noncomputable def v62_32 : Nat :=
  sevenBlock! data 8321 23 6 2 32 8 v62_40

private theorem p62_32 :
    Dense.pack ((data.drop 32).take 8) 8321 23 6 2 v62_40 = v62_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_32 : Dense.pack (data.drop 32) 8321 23 6 2 0 = v62_32 :=
  Dense.suffix (start := 32) (count := 8) q62_40 p62_32

private noncomputable def v62_24 : Nat :=
  sevenBlock! data 8321 23 6 2 24 8 v62_32

private theorem p62_24 :
    Dense.pack ((data.drop 24).take 8) 8321 23 6 2 v62_32 = v62_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_24 : Dense.pack (data.drop 24) 8321 23 6 2 0 = v62_24 :=
  Dense.suffix (start := 24) (count := 8) q62_32 p62_24

private noncomputable def v62_16 : Nat :=
  sevenBlock! data 8321 23 6 2 16 8 v62_24

private theorem p62_16 :
    Dense.pack ((data.drop 16).take 8) 8321 23 6 2 v62_24 = v62_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_16 : Dense.pack (data.drop 16) 8321 23 6 2 0 = v62_16 :=
  Dense.suffix (start := 16) (count := 8) q62_24 p62_16

private noncomputable def v62_8 : Nat :=
  sevenBlock! data 8321 23 6 2 8 8 v62_16

private theorem p62_8 :
    Dense.pack ((data.drop 8).take 8) 8321 23 6 2 v62_16 = v62_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q62_8 : Dense.pack (data.drop 8) 8321 23 6 2 0 = v62_8 :=
  Dense.suffix (start := 8) (count := 8) q62_16 p62_8

private theorem p62_0 : Dense.pack (data.take 8) 8321 23 6 2 v62_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed62 : Dense.widePack data 8321 23 6 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q62_8 p62_0

end Erdos699.Peaks.Nine.P186
