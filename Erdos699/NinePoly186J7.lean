module

public import Erdos699.NinePoly186Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Packed Taylor conditions for first coordinate 7
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.P186

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

open Erdos699.Seven.Jet

private noncomputable def v70_184 : Nat :=
  sevenBlock! data 8321 2 7 0 184 3 0

private theorem q70_184 : Dense.pack (data.drop 184) 8321 2 7 0 0 = v70_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v70_176 : Nat :=
  sevenBlock! data 8321 2 7 0 176 8 v70_184

private theorem p70_176 :
    Dense.pack ((data.drop 176).take 8) 8321 2 7 0 v70_184 = v70_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_176 : Dense.pack (data.drop 176) 8321 2 7 0 0 = v70_176 :=
  Dense.suffix (start := 176) (count := 8) q70_184 p70_176

private noncomputable def v70_168 : Nat :=
  sevenBlock! data 8321 2 7 0 168 8 v70_176

private theorem p70_168 :
    Dense.pack ((data.drop 168).take 8) 8321 2 7 0 v70_176 = v70_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_168 : Dense.pack (data.drop 168) 8321 2 7 0 0 = v70_168 :=
  Dense.suffix (start := 168) (count := 8) q70_176 p70_168

private noncomputable def v70_160 : Nat :=
  sevenBlock! data 8321 2 7 0 160 8 v70_168

private theorem p70_160 :
    Dense.pack ((data.drop 160).take 8) 8321 2 7 0 v70_168 = v70_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_160 : Dense.pack (data.drop 160) 8321 2 7 0 0 = v70_160 :=
  Dense.suffix (start := 160) (count := 8) q70_168 p70_160

private noncomputable def v70_152 : Nat :=
  sevenBlock! data 8321 2 7 0 152 8 v70_160

private theorem p70_152 :
    Dense.pack ((data.drop 152).take 8) 8321 2 7 0 v70_160 = v70_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_152 : Dense.pack (data.drop 152) 8321 2 7 0 0 = v70_152 :=
  Dense.suffix (start := 152) (count := 8) q70_160 p70_152

private noncomputable def v70_144 : Nat :=
  sevenBlock! data 8321 2 7 0 144 8 v70_152

private theorem p70_144 :
    Dense.pack ((data.drop 144).take 8) 8321 2 7 0 v70_152 = v70_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_144 : Dense.pack (data.drop 144) 8321 2 7 0 0 = v70_144 :=
  Dense.suffix (start := 144) (count := 8) q70_152 p70_144

private noncomputable def v70_136 : Nat :=
  sevenBlock! data 8321 2 7 0 136 8 v70_144

private theorem p70_136 :
    Dense.pack ((data.drop 136).take 8) 8321 2 7 0 v70_144 = v70_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_136 : Dense.pack (data.drop 136) 8321 2 7 0 0 = v70_136 :=
  Dense.suffix (start := 136) (count := 8) q70_144 p70_136

private noncomputable def v70_128 : Nat :=
  sevenBlock! data 8321 2 7 0 128 8 v70_136

private theorem p70_128 :
    Dense.pack ((data.drop 128).take 8) 8321 2 7 0 v70_136 = v70_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_128 : Dense.pack (data.drop 128) 8321 2 7 0 0 = v70_128 :=
  Dense.suffix (start := 128) (count := 8) q70_136 p70_128

private noncomputable def v70_120 : Nat :=
  sevenBlock! data 8321 2 7 0 120 8 v70_128

private theorem p70_120 :
    Dense.pack ((data.drop 120).take 8) 8321 2 7 0 v70_128 = v70_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_120 : Dense.pack (data.drop 120) 8321 2 7 0 0 = v70_120 :=
  Dense.suffix (start := 120) (count := 8) q70_128 p70_120

private noncomputable def v70_112 : Nat :=
  sevenBlock! data 8321 2 7 0 112 8 v70_120

private theorem p70_112 :
    Dense.pack ((data.drop 112).take 8) 8321 2 7 0 v70_120 = v70_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_112 : Dense.pack (data.drop 112) 8321 2 7 0 0 = v70_112 :=
  Dense.suffix (start := 112) (count := 8) q70_120 p70_112

private noncomputable def v70_104 : Nat :=
  sevenBlock! data 8321 2 7 0 104 8 v70_112

private theorem p70_104 :
    Dense.pack ((data.drop 104).take 8) 8321 2 7 0 v70_112 = v70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_104 : Dense.pack (data.drop 104) 8321 2 7 0 0 = v70_104 :=
  Dense.suffix (start := 104) (count := 8) q70_112 p70_104

private noncomputable def v70_96 : Nat :=
  sevenBlock! data 8321 2 7 0 96 8 v70_104

private theorem p70_96 :
    Dense.pack ((data.drop 96).take 8) 8321 2 7 0 v70_104 = v70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_96 : Dense.pack (data.drop 96) 8321 2 7 0 0 = v70_96 :=
  Dense.suffix (start := 96) (count := 8) q70_104 p70_96

private noncomputable def v70_88 : Nat :=
  sevenBlock! data 8321 2 7 0 88 8 v70_96

private theorem p70_88 :
    Dense.pack ((data.drop 88).take 8) 8321 2 7 0 v70_96 = v70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_88 : Dense.pack (data.drop 88) 8321 2 7 0 0 = v70_88 :=
  Dense.suffix (start := 88) (count := 8) q70_96 p70_88

private noncomputable def v70_80 : Nat :=
  sevenBlock! data 8321 2 7 0 80 8 v70_88

private theorem p70_80 :
    Dense.pack ((data.drop 80).take 8) 8321 2 7 0 v70_88 = v70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_80 : Dense.pack (data.drop 80) 8321 2 7 0 0 = v70_80 :=
  Dense.suffix (start := 80) (count := 8) q70_88 p70_80

private noncomputable def v70_72 : Nat :=
  sevenBlock! data 8321 2 7 0 72 8 v70_80

private theorem p70_72 :
    Dense.pack ((data.drop 72).take 8) 8321 2 7 0 v70_80 = v70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_72 : Dense.pack (data.drop 72) 8321 2 7 0 0 = v70_72 :=
  Dense.suffix (start := 72) (count := 8) q70_80 p70_72

private noncomputable def v70_64 : Nat :=
  sevenBlock! data 8321 2 7 0 64 8 v70_72

private theorem p70_64 :
    Dense.pack ((data.drop 64).take 8) 8321 2 7 0 v70_72 = v70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_64 : Dense.pack (data.drop 64) 8321 2 7 0 0 = v70_64 :=
  Dense.suffix (start := 64) (count := 8) q70_72 p70_64

private noncomputable def v70_56 : Nat :=
  sevenBlock! data 8321 2 7 0 56 8 v70_64

private theorem p70_56 :
    Dense.pack ((data.drop 56).take 8) 8321 2 7 0 v70_64 = v70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_56 : Dense.pack (data.drop 56) 8321 2 7 0 0 = v70_56 :=
  Dense.suffix (start := 56) (count := 8) q70_64 p70_56

private noncomputable def v70_48 : Nat :=
  sevenBlock! data 8321 2 7 0 48 8 v70_56

private theorem p70_48 :
    Dense.pack ((data.drop 48).take 8) 8321 2 7 0 v70_56 = v70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_48 : Dense.pack (data.drop 48) 8321 2 7 0 0 = v70_48 :=
  Dense.suffix (start := 48) (count := 8) q70_56 p70_48

private noncomputable def v70_40 : Nat :=
  sevenBlock! data 8321 2 7 0 40 8 v70_48

private theorem p70_40 :
    Dense.pack ((data.drop 40).take 8) 8321 2 7 0 v70_48 = v70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_40 : Dense.pack (data.drop 40) 8321 2 7 0 0 = v70_40 :=
  Dense.suffix (start := 40) (count := 8) q70_48 p70_40

private noncomputable def v70_32 : Nat :=
  sevenBlock! data 8321 2 7 0 32 8 v70_40

private theorem p70_32 :
    Dense.pack ((data.drop 32).take 8) 8321 2 7 0 v70_40 = v70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_32 : Dense.pack (data.drop 32) 8321 2 7 0 0 = v70_32 :=
  Dense.suffix (start := 32) (count := 8) q70_40 p70_32

private noncomputable def v70_24 : Nat :=
  sevenBlock! data 8321 2 7 0 24 8 v70_32

private theorem p70_24 :
    Dense.pack ((data.drop 24).take 8) 8321 2 7 0 v70_32 = v70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_24 : Dense.pack (data.drop 24) 8321 2 7 0 0 = v70_24 :=
  Dense.suffix (start := 24) (count := 8) q70_32 p70_24

private noncomputable def v70_16 : Nat :=
  sevenBlock! data 8321 2 7 0 16 8 v70_24

private theorem p70_16 :
    Dense.pack ((data.drop 16).take 8) 8321 2 7 0 v70_24 = v70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_16 : Dense.pack (data.drop 16) 8321 2 7 0 0 = v70_16 :=
  Dense.suffix (start := 16) (count := 8) q70_24 p70_16

private noncomputable def v70_8 : Nat :=
  sevenBlock! data 8321 2 7 0 8 8 v70_16

private theorem p70_8 :
    Dense.pack ((data.drop 8).take 8) 8321 2 7 0 v70_16 = v70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_8 : Dense.pack (data.drop 8) 8321 2 7 0 0 = v70_8 :=
  Dense.suffix (start := 8) (count := 8) q70_16 p70_8

private theorem p70_0 : Dense.pack (data.take 8) 8321 2 7 0 v70_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed70 : Dense.widePack data 8321 2 7 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q70_8 p70_0

private noncomputable def v71_184 : Nat :=
  sevenBlock! data 8321 6 7 1 184 3 0

private theorem q71_184 : Dense.pack (data.drop 184) 8321 6 7 1 0 = v71_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v71_176 : Nat :=
  sevenBlock! data 8321 6 7 1 176 8 v71_184

private theorem p71_176 :
    Dense.pack ((data.drop 176).take 8) 8321 6 7 1 v71_184 = v71_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_176 : Dense.pack (data.drop 176) 8321 6 7 1 0 = v71_176 :=
  Dense.suffix (start := 176) (count := 8) q71_184 p71_176

private noncomputable def v71_168 : Nat :=
  sevenBlock! data 8321 6 7 1 168 8 v71_176

private theorem p71_168 :
    Dense.pack ((data.drop 168).take 8) 8321 6 7 1 v71_176 = v71_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_168 : Dense.pack (data.drop 168) 8321 6 7 1 0 = v71_168 :=
  Dense.suffix (start := 168) (count := 8) q71_176 p71_168

private noncomputable def v71_160 : Nat :=
  sevenBlock! data 8321 6 7 1 160 8 v71_168

private theorem p71_160 :
    Dense.pack ((data.drop 160).take 8) 8321 6 7 1 v71_168 = v71_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_160 : Dense.pack (data.drop 160) 8321 6 7 1 0 = v71_160 :=
  Dense.suffix (start := 160) (count := 8) q71_168 p71_160

private noncomputable def v71_152 : Nat :=
  sevenBlock! data 8321 6 7 1 152 8 v71_160

private theorem p71_152 :
    Dense.pack ((data.drop 152).take 8) 8321 6 7 1 v71_160 = v71_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_152 : Dense.pack (data.drop 152) 8321 6 7 1 0 = v71_152 :=
  Dense.suffix (start := 152) (count := 8) q71_160 p71_152

private noncomputable def v71_144 : Nat :=
  sevenBlock! data 8321 6 7 1 144 8 v71_152

private theorem p71_144 :
    Dense.pack ((data.drop 144).take 8) 8321 6 7 1 v71_152 = v71_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_144 : Dense.pack (data.drop 144) 8321 6 7 1 0 = v71_144 :=
  Dense.suffix (start := 144) (count := 8) q71_152 p71_144

private noncomputable def v71_136 : Nat :=
  sevenBlock! data 8321 6 7 1 136 8 v71_144

private theorem p71_136 :
    Dense.pack ((data.drop 136).take 8) 8321 6 7 1 v71_144 = v71_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_136 : Dense.pack (data.drop 136) 8321 6 7 1 0 = v71_136 :=
  Dense.suffix (start := 136) (count := 8) q71_144 p71_136

private noncomputable def v71_128 : Nat :=
  sevenBlock! data 8321 6 7 1 128 8 v71_136

private theorem p71_128 :
    Dense.pack ((data.drop 128).take 8) 8321 6 7 1 v71_136 = v71_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_128 : Dense.pack (data.drop 128) 8321 6 7 1 0 = v71_128 :=
  Dense.suffix (start := 128) (count := 8) q71_136 p71_128

private noncomputable def v71_120 : Nat :=
  sevenBlock! data 8321 6 7 1 120 8 v71_128

private theorem p71_120 :
    Dense.pack ((data.drop 120).take 8) 8321 6 7 1 v71_128 = v71_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_120 : Dense.pack (data.drop 120) 8321 6 7 1 0 = v71_120 :=
  Dense.suffix (start := 120) (count := 8) q71_128 p71_120

private noncomputable def v71_112 : Nat :=
  sevenBlock! data 8321 6 7 1 112 8 v71_120

private theorem p71_112 :
    Dense.pack ((data.drop 112).take 8) 8321 6 7 1 v71_120 = v71_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_112 : Dense.pack (data.drop 112) 8321 6 7 1 0 = v71_112 :=
  Dense.suffix (start := 112) (count := 8) q71_120 p71_112

private noncomputable def v71_104 : Nat :=
  sevenBlock! data 8321 6 7 1 104 8 v71_112

private theorem p71_104 :
    Dense.pack ((data.drop 104).take 8) 8321 6 7 1 v71_112 = v71_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_104 : Dense.pack (data.drop 104) 8321 6 7 1 0 = v71_104 :=
  Dense.suffix (start := 104) (count := 8) q71_112 p71_104

private noncomputable def v71_96 : Nat :=
  sevenBlock! data 8321 6 7 1 96 8 v71_104

private theorem p71_96 :
    Dense.pack ((data.drop 96).take 8) 8321 6 7 1 v71_104 = v71_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_96 : Dense.pack (data.drop 96) 8321 6 7 1 0 = v71_96 :=
  Dense.suffix (start := 96) (count := 8) q71_104 p71_96

private noncomputable def v71_88 : Nat :=
  sevenBlock! data 8321 6 7 1 88 8 v71_96

private theorem p71_88 :
    Dense.pack ((data.drop 88).take 8) 8321 6 7 1 v71_96 = v71_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_88 : Dense.pack (data.drop 88) 8321 6 7 1 0 = v71_88 :=
  Dense.suffix (start := 88) (count := 8) q71_96 p71_88

private noncomputable def v71_80 : Nat :=
  sevenBlock! data 8321 6 7 1 80 8 v71_88

private theorem p71_80 :
    Dense.pack ((data.drop 80).take 8) 8321 6 7 1 v71_88 = v71_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_80 : Dense.pack (data.drop 80) 8321 6 7 1 0 = v71_80 :=
  Dense.suffix (start := 80) (count := 8) q71_88 p71_80

private noncomputable def v71_72 : Nat :=
  sevenBlock! data 8321 6 7 1 72 8 v71_80

private theorem p71_72 :
    Dense.pack ((data.drop 72).take 8) 8321 6 7 1 v71_80 = v71_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_72 : Dense.pack (data.drop 72) 8321 6 7 1 0 = v71_72 :=
  Dense.suffix (start := 72) (count := 8) q71_80 p71_72

private noncomputable def v71_64 : Nat :=
  sevenBlock! data 8321 6 7 1 64 8 v71_72

private theorem p71_64 :
    Dense.pack ((data.drop 64).take 8) 8321 6 7 1 v71_72 = v71_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_64 : Dense.pack (data.drop 64) 8321 6 7 1 0 = v71_64 :=
  Dense.suffix (start := 64) (count := 8) q71_72 p71_64

private noncomputable def v71_56 : Nat :=
  sevenBlock! data 8321 6 7 1 56 8 v71_64

private theorem p71_56 :
    Dense.pack ((data.drop 56).take 8) 8321 6 7 1 v71_64 = v71_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_56 : Dense.pack (data.drop 56) 8321 6 7 1 0 = v71_56 :=
  Dense.suffix (start := 56) (count := 8) q71_64 p71_56

private noncomputable def v71_48 : Nat :=
  sevenBlock! data 8321 6 7 1 48 8 v71_56

private theorem p71_48 :
    Dense.pack ((data.drop 48).take 8) 8321 6 7 1 v71_56 = v71_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_48 : Dense.pack (data.drop 48) 8321 6 7 1 0 = v71_48 :=
  Dense.suffix (start := 48) (count := 8) q71_56 p71_48

private noncomputable def v71_40 : Nat :=
  sevenBlock! data 8321 6 7 1 40 8 v71_48

private theorem p71_40 :
    Dense.pack ((data.drop 40).take 8) 8321 6 7 1 v71_48 = v71_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_40 : Dense.pack (data.drop 40) 8321 6 7 1 0 = v71_40 :=
  Dense.suffix (start := 40) (count := 8) q71_48 p71_40

private noncomputable def v71_32 : Nat :=
  sevenBlock! data 8321 6 7 1 32 8 v71_40

private theorem p71_32 :
    Dense.pack ((data.drop 32).take 8) 8321 6 7 1 v71_40 = v71_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_32 : Dense.pack (data.drop 32) 8321 6 7 1 0 = v71_32 :=
  Dense.suffix (start := 32) (count := 8) q71_40 p71_32

private noncomputable def v71_24 : Nat :=
  sevenBlock! data 8321 6 7 1 24 8 v71_32

private theorem p71_24 :
    Dense.pack ((data.drop 24).take 8) 8321 6 7 1 v71_32 = v71_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_24 : Dense.pack (data.drop 24) 8321 6 7 1 0 = v71_24 :=
  Dense.suffix (start := 24) (count := 8) q71_32 p71_24

private noncomputable def v71_16 : Nat :=
  sevenBlock! data 8321 6 7 1 16 8 v71_24

private theorem p71_16 :
    Dense.pack ((data.drop 16).take 8) 8321 6 7 1 v71_24 = v71_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_16 : Dense.pack (data.drop 16) 8321 6 7 1 0 = v71_16 :=
  Dense.suffix (start := 16) (count := 8) q71_24 p71_16

private noncomputable def v71_8 : Nat :=
  sevenBlock! data 8321 6 7 1 8 8 v71_16

private theorem p71_8 :
    Dense.pack ((data.drop 8).take 8) 8321 6 7 1 v71_16 = v71_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q71_8 : Dense.pack (data.drop 8) 8321 6 7 1 0 = v71_8 :=
  Dense.suffix (start := 8) (count := 8) q71_16 p71_8

private theorem p71_0 : Dense.pack (data.take 8) 8321 6 7 1 v71_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed71 : Dense.widePack data 8321 6 7 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q71_8 p71_0

end Erdos699.Peaks.Nine.P186
