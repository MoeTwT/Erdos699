module

public import Erdos699.EightPoly3150AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 1
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL10_168 : Nat :=
  sevenBlock! L 4312 13 1 0 168 5 0

private theorem qL10_168 : Dense.pack (L.drop 168) 4312 13 1 0 0 = vL10_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL10_160 : Nat :=
  sevenBlock! L 4312 13 1 0 160 8 vL10_168

private theorem pL10_160 :
    Dense.pack ((L.drop 160).take 8) 4312 13 1 0 vL10_168 = vL10_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_160 : Dense.pack (L.drop 160) 4312 13 1 0 0 = vL10_160 :=
  Dense.suffix (start := 160) (count := 8) qL10_168 pL10_160

private noncomputable def vL10_152 : Nat :=
  sevenBlock! L 4312 13 1 0 152 8 vL10_160

private theorem pL10_152 :
    Dense.pack ((L.drop 152).take 8) 4312 13 1 0 vL10_160 = vL10_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_152 : Dense.pack (L.drop 152) 4312 13 1 0 0 = vL10_152 :=
  Dense.suffix (start := 152) (count := 8) qL10_160 pL10_152

private noncomputable def vL10_144 : Nat :=
  sevenBlock! L 4312 13 1 0 144 8 vL10_152

private theorem pL10_144 :
    Dense.pack ((L.drop 144).take 8) 4312 13 1 0 vL10_152 = vL10_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_144 : Dense.pack (L.drop 144) 4312 13 1 0 0 = vL10_144 :=
  Dense.suffix (start := 144) (count := 8) qL10_152 pL10_144

private noncomputable def vL10_136 : Nat :=
  sevenBlock! L 4312 13 1 0 136 8 vL10_144

private theorem pL10_136 :
    Dense.pack ((L.drop 136).take 8) 4312 13 1 0 vL10_144 = vL10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_136 : Dense.pack (L.drop 136) 4312 13 1 0 0 = vL10_136 :=
  Dense.suffix (start := 136) (count := 8) qL10_144 pL10_136

private noncomputable def vL10_128 : Nat :=
  sevenBlock! L 4312 13 1 0 128 8 vL10_136

private theorem pL10_128 :
    Dense.pack ((L.drop 128).take 8) 4312 13 1 0 vL10_136 = vL10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_128 : Dense.pack (L.drop 128) 4312 13 1 0 0 = vL10_128 :=
  Dense.suffix (start := 128) (count := 8) qL10_136 pL10_128

private noncomputable def vL10_120 : Nat :=
  sevenBlock! L 4312 13 1 0 120 8 vL10_128

private theorem pL10_120 :
    Dense.pack ((L.drop 120).take 8) 4312 13 1 0 vL10_128 = vL10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_120 : Dense.pack (L.drop 120) 4312 13 1 0 0 = vL10_120 :=
  Dense.suffix (start := 120) (count := 8) qL10_128 pL10_120

private noncomputable def vL10_112 : Nat :=
  sevenBlock! L 4312 13 1 0 112 8 vL10_120

private theorem pL10_112 :
    Dense.pack ((L.drop 112).take 8) 4312 13 1 0 vL10_120 = vL10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_112 : Dense.pack (L.drop 112) 4312 13 1 0 0 = vL10_112 :=
  Dense.suffix (start := 112) (count := 8) qL10_120 pL10_112

private noncomputable def vL10_104 : Nat :=
  sevenBlock! L 4312 13 1 0 104 8 vL10_112

private theorem pL10_104 :
    Dense.pack ((L.drop 104).take 8) 4312 13 1 0 vL10_112 = vL10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_104 : Dense.pack (L.drop 104) 4312 13 1 0 0 = vL10_104 :=
  Dense.suffix (start := 104) (count := 8) qL10_112 pL10_104

private noncomputable def vL10_96 : Nat :=
  sevenBlock! L 4312 13 1 0 96 8 vL10_104

private theorem pL10_96 :
    Dense.pack ((L.drop 96).take 8) 4312 13 1 0 vL10_104 = vL10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_96 : Dense.pack (L.drop 96) 4312 13 1 0 0 = vL10_96 :=
  Dense.suffix (start := 96) (count := 8) qL10_104 pL10_96

private noncomputable def vL10_88 : Nat :=
  sevenBlock! L 4312 13 1 0 88 8 vL10_96

private theorem pL10_88 :
    Dense.pack ((L.drop 88).take 8) 4312 13 1 0 vL10_96 = vL10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_88 : Dense.pack (L.drop 88) 4312 13 1 0 0 = vL10_88 :=
  Dense.suffix (start := 88) (count := 8) qL10_96 pL10_88

private noncomputable def vL10_80 : Nat :=
  sevenBlock! L 4312 13 1 0 80 8 vL10_88

private theorem pL10_80 :
    Dense.pack ((L.drop 80).take 8) 4312 13 1 0 vL10_88 = vL10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_80 : Dense.pack (L.drop 80) 4312 13 1 0 0 = vL10_80 :=
  Dense.suffix (start := 80) (count := 8) qL10_88 pL10_80

private noncomputable def vL10_72 : Nat :=
  sevenBlock! L 4312 13 1 0 72 8 vL10_80

private theorem pL10_72 :
    Dense.pack ((L.drop 72).take 8) 4312 13 1 0 vL10_80 = vL10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_72 : Dense.pack (L.drop 72) 4312 13 1 0 0 = vL10_72 :=
  Dense.suffix (start := 72) (count := 8) qL10_80 pL10_72

private noncomputable def vL10_64 : Nat :=
  sevenBlock! L 4312 13 1 0 64 8 vL10_72

private theorem pL10_64 :
    Dense.pack ((L.drop 64).take 8) 4312 13 1 0 vL10_72 = vL10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_64 : Dense.pack (L.drop 64) 4312 13 1 0 0 = vL10_64 :=
  Dense.suffix (start := 64) (count := 8) qL10_72 pL10_64

private noncomputable def vL10_56 : Nat :=
  sevenBlock! L 4312 13 1 0 56 8 vL10_64

private theorem pL10_56 :
    Dense.pack ((L.drop 56).take 8) 4312 13 1 0 vL10_64 = vL10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_56 : Dense.pack (L.drop 56) 4312 13 1 0 0 = vL10_56 :=
  Dense.suffix (start := 56) (count := 8) qL10_64 pL10_56

private noncomputable def vL10_48 : Nat :=
  sevenBlock! L 4312 13 1 0 48 8 vL10_56

private theorem pL10_48 :
    Dense.pack ((L.drop 48).take 8) 4312 13 1 0 vL10_56 = vL10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_48 : Dense.pack (L.drop 48) 4312 13 1 0 0 = vL10_48 :=
  Dense.suffix (start := 48) (count := 8) qL10_56 pL10_48

private noncomputable def vL10_40 : Nat :=
  sevenBlock! L 4312 13 1 0 40 8 vL10_48

private theorem pL10_40 :
    Dense.pack ((L.drop 40).take 8) 4312 13 1 0 vL10_48 = vL10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_40 : Dense.pack (L.drop 40) 4312 13 1 0 0 = vL10_40 :=
  Dense.suffix (start := 40) (count := 8) qL10_48 pL10_40

private noncomputable def vL10_32 : Nat :=
  sevenBlock! L 4312 13 1 0 32 8 vL10_40

private theorem pL10_32 :
    Dense.pack ((L.drop 32).take 8) 4312 13 1 0 vL10_40 = vL10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_32 : Dense.pack (L.drop 32) 4312 13 1 0 0 = vL10_32 :=
  Dense.suffix (start := 32) (count := 8) qL10_40 pL10_32

private noncomputable def vL10_24 : Nat :=
  sevenBlock! L 4312 13 1 0 24 8 vL10_32

private theorem pL10_24 :
    Dense.pack ((L.drop 24).take 8) 4312 13 1 0 vL10_32 = vL10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_24 : Dense.pack (L.drop 24) 4312 13 1 0 0 = vL10_24 :=
  Dense.suffix (start := 24) (count := 8) qL10_32 pL10_24

private noncomputable def vL10_16 : Nat :=
  sevenBlock! L 4312 13 1 0 16 8 vL10_24

private theorem pL10_16 :
    Dense.pack ((L.drop 16).take 8) 4312 13 1 0 vL10_24 = vL10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_16 : Dense.pack (L.drop 16) 4312 13 1 0 0 = vL10_16 :=
  Dense.suffix (start := 16) (count := 8) qL10_24 pL10_16

private noncomputable def vL10_8 : Nat :=
  sevenBlock! L 4312 13 1 0 8 8 vL10_16

private theorem pL10_8 :
    Dense.pack ((L.drop 8).take 8) 4312 13 1 0 vL10_16 = vL10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_8 : Dense.pack (L.drop 8) 4312 13 1 0 0 = vL10_8 :=
  Dense.suffix (start := 8) (count := 8) qL10_16 pL10_8

private noncomputable def vL10_0 : Nat :=
  sevenBlock! L 4312 13 1 0 0 8 vL10_8

private theorem pL10_0 : Dense.pack (L.take 8) 4312 13 1 0 vL10_8 = vL10_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_0 : Dense.pack L 4312 13 1 0 0 = vL10_0 :=
  Dense.first (count := 8) qL10_8 pL10_0

private noncomputable def vR10_168 : Nat :=
  sevenBlock! R 4312 13 1 0 168 5 0

private theorem qR10_168 : Dense.pack (R.drop 168) 4312 13 1 0 0 = vR10_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR10_160 : Nat :=
  sevenBlock! R 4312 13 1 0 160 8 vR10_168

private theorem pR10_160 :
    Dense.pack ((R.drop 160).take 8) 4312 13 1 0 vR10_168 = vR10_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_160 : Dense.pack (R.drop 160) 4312 13 1 0 0 = vR10_160 :=
  Dense.suffix (start := 160) (count := 8) qR10_168 pR10_160

private noncomputable def vR10_152 : Nat :=
  sevenBlock! R 4312 13 1 0 152 8 vR10_160

private theorem pR10_152 :
    Dense.pack ((R.drop 152).take 8) 4312 13 1 0 vR10_160 = vR10_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_152 : Dense.pack (R.drop 152) 4312 13 1 0 0 = vR10_152 :=
  Dense.suffix (start := 152) (count := 8) qR10_160 pR10_152

private noncomputable def vR10_144 : Nat :=
  sevenBlock! R 4312 13 1 0 144 8 vR10_152

private theorem pR10_144 :
    Dense.pack ((R.drop 144).take 8) 4312 13 1 0 vR10_152 = vR10_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_144 : Dense.pack (R.drop 144) 4312 13 1 0 0 = vR10_144 :=
  Dense.suffix (start := 144) (count := 8) qR10_152 pR10_144

private noncomputable def vR10_136 : Nat :=
  sevenBlock! R 4312 13 1 0 136 8 vR10_144

private theorem pR10_136 :
    Dense.pack ((R.drop 136).take 8) 4312 13 1 0 vR10_144 = vR10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_136 : Dense.pack (R.drop 136) 4312 13 1 0 0 = vR10_136 :=
  Dense.suffix (start := 136) (count := 8) qR10_144 pR10_136

private noncomputable def vR10_128 : Nat :=
  sevenBlock! R 4312 13 1 0 128 8 vR10_136

private theorem pR10_128 :
    Dense.pack ((R.drop 128).take 8) 4312 13 1 0 vR10_136 = vR10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_128 : Dense.pack (R.drop 128) 4312 13 1 0 0 = vR10_128 :=
  Dense.suffix (start := 128) (count := 8) qR10_136 pR10_128

private noncomputable def vR10_120 : Nat :=
  sevenBlock! R 4312 13 1 0 120 8 vR10_128

private theorem pR10_120 :
    Dense.pack ((R.drop 120).take 8) 4312 13 1 0 vR10_128 = vR10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_120 : Dense.pack (R.drop 120) 4312 13 1 0 0 = vR10_120 :=
  Dense.suffix (start := 120) (count := 8) qR10_128 pR10_120

private noncomputable def vR10_112 : Nat :=
  sevenBlock! R 4312 13 1 0 112 8 vR10_120

private theorem pR10_112 :
    Dense.pack ((R.drop 112).take 8) 4312 13 1 0 vR10_120 = vR10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_112 : Dense.pack (R.drop 112) 4312 13 1 0 0 = vR10_112 :=
  Dense.suffix (start := 112) (count := 8) qR10_120 pR10_112

private noncomputable def vR10_104 : Nat :=
  sevenBlock! R 4312 13 1 0 104 8 vR10_112

private theorem pR10_104 :
    Dense.pack ((R.drop 104).take 8) 4312 13 1 0 vR10_112 = vR10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_104 : Dense.pack (R.drop 104) 4312 13 1 0 0 = vR10_104 :=
  Dense.suffix (start := 104) (count := 8) qR10_112 pR10_104

private noncomputable def vR10_96 : Nat :=
  sevenBlock! R 4312 13 1 0 96 8 vR10_104

private theorem pR10_96 :
    Dense.pack ((R.drop 96).take 8) 4312 13 1 0 vR10_104 = vR10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_96 : Dense.pack (R.drop 96) 4312 13 1 0 0 = vR10_96 :=
  Dense.suffix (start := 96) (count := 8) qR10_104 pR10_96

private noncomputable def vR10_88 : Nat :=
  sevenBlock! R 4312 13 1 0 88 8 vR10_96

private theorem pR10_88 :
    Dense.pack ((R.drop 88).take 8) 4312 13 1 0 vR10_96 = vR10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_88 : Dense.pack (R.drop 88) 4312 13 1 0 0 = vR10_88 :=
  Dense.suffix (start := 88) (count := 8) qR10_96 pR10_88

private noncomputable def vR10_80 : Nat :=
  sevenBlock! R 4312 13 1 0 80 8 vR10_88

private theorem pR10_80 :
    Dense.pack ((R.drop 80).take 8) 4312 13 1 0 vR10_88 = vR10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_80 : Dense.pack (R.drop 80) 4312 13 1 0 0 = vR10_80 :=
  Dense.suffix (start := 80) (count := 8) qR10_88 pR10_80

private noncomputable def vR10_72 : Nat :=
  sevenBlock! R 4312 13 1 0 72 8 vR10_80

private theorem pR10_72 :
    Dense.pack ((R.drop 72).take 8) 4312 13 1 0 vR10_80 = vR10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_72 : Dense.pack (R.drop 72) 4312 13 1 0 0 = vR10_72 :=
  Dense.suffix (start := 72) (count := 8) qR10_80 pR10_72

private noncomputable def vR10_64 : Nat :=
  sevenBlock! R 4312 13 1 0 64 8 vR10_72

private theorem pR10_64 :
    Dense.pack ((R.drop 64).take 8) 4312 13 1 0 vR10_72 = vR10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_64 : Dense.pack (R.drop 64) 4312 13 1 0 0 = vR10_64 :=
  Dense.suffix (start := 64) (count := 8) qR10_72 pR10_64

private noncomputable def vR10_56 : Nat :=
  sevenBlock! R 4312 13 1 0 56 8 vR10_64

private theorem pR10_56 :
    Dense.pack ((R.drop 56).take 8) 4312 13 1 0 vR10_64 = vR10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_56 : Dense.pack (R.drop 56) 4312 13 1 0 0 = vR10_56 :=
  Dense.suffix (start := 56) (count := 8) qR10_64 pR10_56

private noncomputable def vR10_48 : Nat :=
  sevenBlock! R 4312 13 1 0 48 8 vR10_56

private theorem pR10_48 :
    Dense.pack ((R.drop 48).take 8) 4312 13 1 0 vR10_56 = vR10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_48 : Dense.pack (R.drop 48) 4312 13 1 0 0 = vR10_48 :=
  Dense.suffix (start := 48) (count := 8) qR10_56 pR10_48

private noncomputable def vR10_40 : Nat :=
  sevenBlock! R 4312 13 1 0 40 8 vR10_48

private theorem pR10_40 :
    Dense.pack ((R.drop 40).take 8) 4312 13 1 0 vR10_48 = vR10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_40 : Dense.pack (R.drop 40) 4312 13 1 0 0 = vR10_40 :=
  Dense.suffix (start := 40) (count := 8) qR10_48 pR10_40

private noncomputable def vR10_32 : Nat :=
  sevenBlock! R 4312 13 1 0 32 8 vR10_40

private theorem pR10_32 :
    Dense.pack ((R.drop 32).take 8) 4312 13 1 0 vR10_40 = vR10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_32 : Dense.pack (R.drop 32) 4312 13 1 0 0 = vR10_32 :=
  Dense.suffix (start := 32) (count := 8) qR10_40 pR10_32

private noncomputable def vR10_24 : Nat :=
  sevenBlock! R 4312 13 1 0 24 8 vR10_32

private theorem pR10_24 :
    Dense.pack ((R.drop 24).take 8) 4312 13 1 0 vR10_32 = vR10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_24 : Dense.pack (R.drop 24) 4312 13 1 0 0 = vR10_24 :=
  Dense.suffix (start := 24) (count := 8) qR10_32 pR10_24

private noncomputable def vR10_16 : Nat :=
  sevenBlock! R 4312 13 1 0 16 8 vR10_24

private theorem pR10_16 :
    Dense.pack ((R.drop 16).take 8) 4312 13 1 0 vR10_24 = vR10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_16 : Dense.pack (R.drop 16) 4312 13 1 0 0 = vR10_16 :=
  Dense.suffix (start := 16) (count := 8) qR10_24 pR10_16

private noncomputable def vR10_8 : Nat :=
  sevenBlock! R 4312 13 1 0 8 8 vR10_16

private theorem pR10_8 :
    Dense.pack ((R.drop 8).take 8) 4312 13 1 0 vR10_16 = vR10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_8 : Dense.pack (R.drop 8) 4312 13 1 0 0 = vR10_8 :=
  Dense.suffix (start := 8) (count := 8) qR10_16 pR10_8

private theorem pR10_0 : Dense.pack (R.take 8) 4312 13 1 0 vR10_8 = vL10_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_0 : Dense.pack R 4312 13 1 0 0 = vL10_0 :=
  Dense.first (count := 8) qR10_8 pR10_0

theorem joinedA10 : Dense.widePack L 4312 13 1 0 0 = Dense.widePack R 4312 13 1 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL10_0.trans qR10_0.symm

private noncomputable def vL11_168 : Nat :=
  sevenBlock! L 4312 56 1 1 168 5 0

private theorem qL11_168 : Dense.pack (L.drop 168) 4312 56 1 1 0 = vL11_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL11_160 : Nat :=
  sevenBlock! L 4312 56 1 1 160 8 vL11_168

private theorem pL11_160 :
    Dense.pack ((L.drop 160).take 8) 4312 56 1 1 vL11_168 = vL11_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_160 : Dense.pack (L.drop 160) 4312 56 1 1 0 = vL11_160 :=
  Dense.suffix (start := 160) (count := 8) qL11_168 pL11_160

private noncomputable def vL11_152 : Nat :=
  sevenBlock! L 4312 56 1 1 152 8 vL11_160

private theorem pL11_152 :
    Dense.pack ((L.drop 152).take 8) 4312 56 1 1 vL11_160 = vL11_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_152 : Dense.pack (L.drop 152) 4312 56 1 1 0 = vL11_152 :=
  Dense.suffix (start := 152) (count := 8) qL11_160 pL11_152

private noncomputable def vL11_144 : Nat :=
  sevenBlock! L 4312 56 1 1 144 8 vL11_152

private theorem pL11_144 :
    Dense.pack ((L.drop 144).take 8) 4312 56 1 1 vL11_152 = vL11_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_144 : Dense.pack (L.drop 144) 4312 56 1 1 0 = vL11_144 :=
  Dense.suffix (start := 144) (count := 8) qL11_152 pL11_144

private noncomputable def vL11_136 : Nat :=
  sevenBlock! L 4312 56 1 1 136 8 vL11_144

private theorem pL11_136 :
    Dense.pack ((L.drop 136).take 8) 4312 56 1 1 vL11_144 = vL11_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_136 : Dense.pack (L.drop 136) 4312 56 1 1 0 = vL11_136 :=
  Dense.suffix (start := 136) (count := 8) qL11_144 pL11_136

private noncomputable def vL11_128 : Nat :=
  sevenBlock! L 4312 56 1 1 128 8 vL11_136

private theorem pL11_128 :
    Dense.pack ((L.drop 128).take 8) 4312 56 1 1 vL11_136 = vL11_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_128 : Dense.pack (L.drop 128) 4312 56 1 1 0 = vL11_128 :=
  Dense.suffix (start := 128) (count := 8) qL11_136 pL11_128

private noncomputable def vL11_120 : Nat :=
  sevenBlock! L 4312 56 1 1 120 8 vL11_128

private theorem pL11_120 :
    Dense.pack ((L.drop 120).take 8) 4312 56 1 1 vL11_128 = vL11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_120 : Dense.pack (L.drop 120) 4312 56 1 1 0 = vL11_120 :=
  Dense.suffix (start := 120) (count := 8) qL11_128 pL11_120

private noncomputable def vL11_112 : Nat :=
  sevenBlock! L 4312 56 1 1 112 8 vL11_120

private theorem pL11_112 :
    Dense.pack ((L.drop 112).take 8) 4312 56 1 1 vL11_120 = vL11_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_112 : Dense.pack (L.drop 112) 4312 56 1 1 0 = vL11_112 :=
  Dense.suffix (start := 112) (count := 8) qL11_120 pL11_112

private noncomputable def vL11_104 : Nat :=
  sevenBlock! L 4312 56 1 1 104 8 vL11_112

private theorem pL11_104 :
    Dense.pack ((L.drop 104).take 8) 4312 56 1 1 vL11_112 = vL11_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_104 : Dense.pack (L.drop 104) 4312 56 1 1 0 = vL11_104 :=
  Dense.suffix (start := 104) (count := 8) qL11_112 pL11_104

private noncomputable def vL11_96 : Nat :=
  sevenBlock! L 4312 56 1 1 96 8 vL11_104

private theorem pL11_96 :
    Dense.pack ((L.drop 96).take 8) 4312 56 1 1 vL11_104 = vL11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_96 : Dense.pack (L.drop 96) 4312 56 1 1 0 = vL11_96 :=
  Dense.suffix (start := 96) (count := 8) qL11_104 pL11_96

private noncomputable def vL11_88 : Nat :=
  sevenBlock! L 4312 56 1 1 88 8 vL11_96

private theorem pL11_88 :
    Dense.pack ((L.drop 88).take 8) 4312 56 1 1 vL11_96 = vL11_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_88 : Dense.pack (L.drop 88) 4312 56 1 1 0 = vL11_88 :=
  Dense.suffix (start := 88) (count := 8) qL11_96 pL11_88

private noncomputable def vL11_80 : Nat :=
  sevenBlock! L 4312 56 1 1 80 8 vL11_88

private theorem pL11_80 :
    Dense.pack ((L.drop 80).take 8) 4312 56 1 1 vL11_88 = vL11_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_80 : Dense.pack (L.drop 80) 4312 56 1 1 0 = vL11_80 :=
  Dense.suffix (start := 80) (count := 8) qL11_88 pL11_80

private noncomputable def vL11_72 : Nat :=
  sevenBlock! L 4312 56 1 1 72 8 vL11_80

private theorem pL11_72 :
    Dense.pack ((L.drop 72).take 8) 4312 56 1 1 vL11_80 = vL11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_72 : Dense.pack (L.drop 72) 4312 56 1 1 0 = vL11_72 :=
  Dense.suffix (start := 72) (count := 8) qL11_80 pL11_72

private noncomputable def vL11_64 : Nat :=
  sevenBlock! L 4312 56 1 1 64 8 vL11_72

private theorem pL11_64 :
    Dense.pack ((L.drop 64).take 8) 4312 56 1 1 vL11_72 = vL11_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_64 : Dense.pack (L.drop 64) 4312 56 1 1 0 = vL11_64 :=
  Dense.suffix (start := 64) (count := 8) qL11_72 pL11_64

private noncomputable def vL11_56 : Nat :=
  sevenBlock! L 4312 56 1 1 56 8 vL11_64

private theorem pL11_56 :
    Dense.pack ((L.drop 56).take 8) 4312 56 1 1 vL11_64 = vL11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_56 : Dense.pack (L.drop 56) 4312 56 1 1 0 = vL11_56 :=
  Dense.suffix (start := 56) (count := 8) qL11_64 pL11_56

private noncomputable def vL11_48 : Nat :=
  sevenBlock! L 4312 56 1 1 48 8 vL11_56

private theorem pL11_48 :
    Dense.pack ((L.drop 48).take 8) 4312 56 1 1 vL11_56 = vL11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_48 : Dense.pack (L.drop 48) 4312 56 1 1 0 = vL11_48 :=
  Dense.suffix (start := 48) (count := 8) qL11_56 pL11_48

private noncomputable def vL11_40 : Nat :=
  sevenBlock! L 4312 56 1 1 40 8 vL11_48

private theorem pL11_40 :
    Dense.pack ((L.drop 40).take 8) 4312 56 1 1 vL11_48 = vL11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_40 : Dense.pack (L.drop 40) 4312 56 1 1 0 = vL11_40 :=
  Dense.suffix (start := 40) (count := 8) qL11_48 pL11_40

private noncomputable def vL11_32 : Nat :=
  sevenBlock! L 4312 56 1 1 32 8 vL11_40

private theorem pL11_32 :
    Dense.pack ((L.drop 32).take 8) 4312 56 1 1 vL11_40 = vL11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_32 : Dense.pack (L.drop 32) 4312 56 1 1 0 = vL11_32 :=
  Dense.suffix (start := 32) (count := 8) qL11_40 pL11_32

private noncomputable def vL11_24 : Nat :=
  sevenBlock! L 4312 56 1 1 24 8 vL11_32

private theorem pL11_24 :
    Dense.pack ((L.drop 24).take 8) 4312 56 1 1 vL11_32 = vL11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_24 : Dense.pack (L.drop 24) 4312 56 1 1 0 = vL11_24 :=
  Dense.suffix (start := 24) (count := 8) qL11_32 pL11_24

private noncomputable def vL11_16 : Nat :=
  sevenBlock! L 4312 56 1 1 16 8 vL11_24

private theorem pL11_16 :
    Dense.pack ((L.drop 16).take 8) 4312 56 1 1 vL11_24 = vL11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_16 : Dense.pack (L.drop 16) 4312 56 1 1 0 = vL11_16 :=
  Dense.suffix (start := 16) (count := 8) qL11_24 pL11_16

private noncomputable def vL11_8 : Nat :=
  sevenBlock! L 4312 56 1 1 8 8 vL11_16

private theorem pL11_8 :
    Dense.pack ((L.drop 8).take 8) 4312 56 1 1 vL11_16 = vL11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_8 : Dense.pack (L.drop 8) 4312 56 1 1 0 = vL11_8 :=
  Dense.suffix (start := 8) (count := 8) qL11_16 pL11_8

private noncomputable def vL11_0 : Nat :=
  sevenBlock! L 4312 56 1 1 0 8 vL11_8

private theorem pL11_0 : Dense.pack (L.take 8) 4312 56 1 1 vL11_8 = vL11_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_0 : Dense.pack L 4312 56 1 1 0 = vL11_0 :=
  Dense.first (count := 8) qL11_8 pL11_0

private noncomputable def vR11_168 : Nat :=
  sevenBlock! R 4312 56 1 1 168 5 0

private theorem qR11_168 : Dense.pack (R.drop 168) 4312 56 1 1 0 = vR11_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR11_160 : Nat :=
  sevenBlock! R 4312 56 1 1 160 8 vR11_168

private theorem pR11_160 :
    Dense.pack ((R.drop 160).take 8) 4312 56 1 1 vR11_168 = vR11_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_160 : Dense.pack (R.drop 160) 4312 56 1 1 0 = vR11_160 :=
  Dense.suffix (start := 160) (count := 8) qR11_168 pR11_160

private noncomputable def vR11_152 : Nat :=
  sevenBlock! R 4312 56 1 1 152 8 vR11_160

private theorem pR11_152 :
    Dense.pack ((R.drop 152).take 8) 4312 56 1 1 vR11_160 = vR11_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_152 : Dense.pack (R.drop 152) 4312 56 1 1 0 = vR11_152 :=
  Dense.suffix (start := 152) (count := 8) qR11_160 pR11_152

private noncomputable def vR11_144 : Nat :=
  sevenBlock! R 4312 56 1 1 144 8 vR11_152

private theorem pR11_144 :
    Dense.pack ((R.drop 144).take 8) 4312 56 1 1 vR11_152 = vR11_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_144 : Dense.pack (R.drop 144) 4312 56 1 1 0 = vR11_144 :=
  Dense.suffix (start := 144) (count := 8) qR11_152 pR11_144

private noncomputable def vR11_136 : Nat :=
  sevenBlock! R 4312 56 1 1 136 8 vR11_144

private theorem pR11_136 :
    Dense.pack ((R.drop 136).take 8) 4312 56 1 1 vR11_144 = vR11_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_136 : Dense.pack (R.drop 136) 4312 56 1 1 0 = vR11_136 :=
  Dense.suffix (start := 136) (count := 8) qR11_144 pR11_136

private noncomputable def vR11_128 : Nat :=
  sevenBlock! R 4312 56 1 1 128 8 vR11_136

private theorem pR11_128 :
    Dense.pack ((R.drop 128).take 8) 4312 56 1 1 vR11_136 = vR11_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_128 : Dense.pack (R.drop 128) 4312 56 1 1 0 = vR11_128 :=
  Dense.suffix (start := 128) (count := 8) qR11_136 pR11_128

private noncomputable def vR11_120 : Nat :=
  sevenBlock! R 4312 56 1 1 120 8 vR11_128

private theorem pR11_120 :
    Dense.pack ((R.drop 120).take 8) 4312 56 1 1 vR11_128 = vR11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_120 : Dense.pack (R.drop 120) 4312 56 1 1 0 = vR11_120 :=
  Dense.suffix (start := 120) (count := 8) qR11_128 pR11_120

private noncomputable def vR11_112 : Nat :=
  sevenBlock! R 4312 56 1 1 112 8 vR11_120

private theorem pR11_112 :
    Dense.pack ((R.drop 112).take 8) 4312 56 1 1 vR11_120 = vR11_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_112 : Dense.pack (R.drop 112) 4312 56 1 1 0 = vR11_112 :=
  Dense.suffix (start := 112) (count := 8) qR11_120 pR11_112

private noncomputable def vR11_104 : Nat :=
  sevenBlock! R 4312 56 1 1 104 8 vR11_112

private theorem pR11_104 :
    Dense.pack ((R.drop 104).take 8) 4312 56 1 1 vR11_112 = vR11_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_104 : Dense.pack (R.drop 104) 4312 56 1 1 0 = vR11_104 :=
  Dense.suffix (start := 104) (count := 8) qR11_112 pR11_104

private noncomputable def vR11_96 : Nat :=
  sevenBlock! R 4312 56 1 1 96 8 vR11_104

private theorem pR11_96 :
    Dense.pack ((R.drop 96).take 8) 4312 56 1 1 vR11_104 = vR11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_96 : Dense.pack (R.drop 96) 4312 56 1 1 0 = vR11_96 :=
  Dense.suffix (start := 96) (count := 8) qR11_104 pR11_96

private noncomputable def vR11_88 : Nat :=
  sevenBlock! R 4312 56 1 1 88 8 vR11_96

private theorem pR11_88 :
    Dense.pack ((R.drop 88).take 8) 4312 56 1 1 vR11_96 = vR11_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_88 : Dense.pack (R.drop 88) 4312 56 1 1 0 = vR11_88 :=
  Dense.suffix (start := 88) (count := 8) qR11_96 pR11_88

private noncomputable def vR11_80 : Nat :=
  sevenBlock! R 4312 56 1 1 80 8 vR11_88

private theorem pR11_80 :
    Dense.pack ((R.drop 80).take 8) 4312 56 1 1 vR11_88 = vR11_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_80 : Dense.pack (R.drop 80) 4312 56 1 1 0 = vR11_80 :=
  Dense.suffix (start := 80) (count := 8) qR11_88 pR11_80

private noncomputable def vR11_72 : Nat :=
  sevenBlock! R 4312 56 1 1 72 8 vR11_80

private theorem pR11_72 :
    Dense.pack ((R.drop 72).take 8) 4312 56 1 1 vR11_80 = vR11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_72 : Dense.pack (R.drop 72) 4312 56 1 1 0 = vR11_72 :=
  Dense.suffix (start := 72) (count := 8) qR11_80 pR11_72

private noncomputable def vR11_64 : Nat :=
  sevenBlock! R 4312 56 1 1 64 8 vR11_72

private theorem pR11_64 :
    Dense.pack ((R.drop 64).take 8) 4312 56 1 1 vR11_72 = vR11_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_64 : Dense.pack (R.drop 64) 4312 56 1 1 0 = vR11_64 :=
  Dense.suffix (start := 64) (count := 8) qR11_72 pR11_64

private noncomputable def vR11_56 : Nat :=
  sevenBlock! R 4312 56 1 1 56 8 vR11_64

private theorem pR11_56 :
    Dense.pack ((R.drop 56).take 8) 4312 56 1 1 vR11_64 = vR11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_56 : Dense.pack (R.drop 56) 4312 56 1 1 0 = vR11_56 :=
  Dense.suffix (start := 56) (count := 8) qR11_64 pR11_56

private noncomputable def vR11_48 : Nat :=
  sevenBlock! R 4312 56 1 1 48 8 vR11_56

private theorem pR11_48 :
    Dense.pack ((R.drop 48).take 8) 4312 56 1 1 vR11_56 = vR11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_48 : Dense.pack (R.drop 48) 4312 56 1 1 0 = vR11_48 :=
  Dense.suffix (start := 48) (count := 8) qR11_56 pR11_48

private noncomputable def vR11_40 : Nat :=
  sevenBlock! R 4312 56 1 1 40 8 vR11_48

private theorem pR11_40 :
    Dense.pack ((R.drop 40).take 8) 4312 56 1 1 vR11_48 = vR11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_40 : Dense.pack (R.drop 40) 4312 56 1 1 0 = vR11_40 :=
  Dense.suffix (start := 40) (count := 8) qR11_48 pR11_40

private noncomputable def vR11_32 : Nat :=
  sevenBlock! R 4312 56 1 1 32 8 vR11_40

private theorem pR11_32 :
    Dense.pack ((R.drop 32).take 8) 4312 56 1 1 vR11_40 = vR11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_32 : Dense.pack (R.drop 32) 4312 56 1 1 0 = vR11_32 :=
  Dense.suffix (start := 32) (count := 8) qR11_40 pR11_32

private noncomputable def vR11_24 : Nat :=
  sevenBlock! R 4312 56 1 1 24 8 vR11_32

private theorem pR11_24 :
    Dense.pack ((R.drop 24).take 8) 4312 56 1 1 vR11_32 = vR11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_24 : Dense.pack (R.drop 24) 4312 56 1 1 0 = vR11_24 :=
  Dense.suffix (start := 24) (count := 8) qR11_32 pR11_24

private noncomputable def vR11_16 : Nat :=
  sevenBlock! R 4312 56 1 1 16 8 vR11_24

private theorem pR11_16 :
    Dense.pack ((R.drop 16).take 8) 4312 56 1 1 vR11_24 = vR11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_16 : Dense.pack (R.drop 16) 4312 56 1 1 0 = vR11_16 :=
  Dense.suffix (start := 16) (count := 8) qR11_24 pR11_16

private noncomputable def vR11_8 : Nat :=
  sevenBlock! R 4312 56 1 1 8 8 vR11_16

private theorem pR11_8 :
    Dense.pack ((R.drop 8).take 8) 4312 56 1 1 vR11_16 = vR11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_8 : Dense.pack (R.drop 8) 4312 56 1 1 0 = vR11_8 :=
  Dense.suffix (start := 8) (count := 8) qR11_16 pR11_8

private theorem pR11_0 : Dense.pack (R.take 8) 4312 56 1 1 vR11_8 = vL11_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_0 : Dense.pack R 4312 56 1 1 0 = vL11_0 :=
  Dense.first (count := 8) qR11_8 pR11_0

theorem joinedA11 : Dense.widePack L 4312 56 1 1 0 = Dense.widePack R 4312 56 1 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL11_0.trans qR11_0.symm

private noncomputable def vL12_168 : Nat :=
  sevenBlock! L 4312 13 1 2 168 5 0

private theorem qL12_168 : Dense.pack (L.drop 168) 4312 13 1 2 0 = vL12_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL12_160 : Nat :=
  sevenBlock! L 4312 13 1 2 160 8 vL12_168

private theorem pL12_160 :
    Dense.pack ((L.drop 160).take 8) 4312 13 1 2 vL12_168 = vL12_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_160 : Dense.pack (L.drop 160) 4312 13 1 2 0 = vL12_160 :=
  Dense.suffix (start := 160) (count := 8) qL12_168 pL12_160

private noncomputable def vL12_152 : Nat :=
  sevenBlock! L 4312 13 1 2 152 8 vL12_160

private theorem pL12_152 :
    Dense.pack ((L.drop 152).take 8) 4312 13 1 2 vL12_160 = vL12_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_152 : Dense.pack (L.drop 152) 4312 13 1 2 0 = vL12_152 :=
  Dense.suffix (start := 152) (count := 8) qL12_160 pL12_152

private noncomputable def vL12_144 : Nat :=
  sevenBlock! L 4312 13 1 2 144 8 vL12_152

private theorem pL12_144 :
    Dense.pack ((L.drop 144).take 8) 4312 13 1 2 vL12_152 = vL12_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_144 : Dense.pack (L.drop 144) 4312 13 1 2 0 = vL12_144 :=
  Dense.suffix (start := 144) (count := 8) qL12_152 pL12_144

private noncomputable def vL12_136 : Nat :=
  sevenBlock! L 4312 13 1 2 136 8 vL12_144

private theorem pL12_136 :
    Dense.pack ((L.drop 136).take 8) 4312 13 1 2 vL12_144 = vL12_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_136 : Dense.pack (L.drop 136) 4312 13 1 2 0 = vL12_136 :=
  Dense.suffix (start := 136) (count := 8) qL12_144 pL12_136

private noncomputable def vL12_128 : Nat :=
  sevenBlock! L 4312 13 1 2 128 8 vL12_136

private theorem pL12_128 :
    Dense.pack ((L.drop 128).take 8) 4312 13 1 2 vL12_136 = vL12_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_128 : Dense.pack (L.drop 128) 4312 13 1 2 0 = vL12_128 :=
  Dense.suffix (start := 128) (count := 8) qL12_136 pL12_128

private noncomputable def vL12_120 : Nat :=
  sevenBlock! L 4312 13 1 2 120 8 vL12_128

private theorem pL12_120 :
    Dense.pack ((L.drop 120).take 8) 4312 13 1 2 vL12_128 = vL12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_120 : Dense.pack (L.drop 120) 4312 13 1 2 0 = vL12_120 :=
  Dense.suffix (start := 120) (count := 8) qL12_128 pL12_120

private noncomputable def vL12_112 : Nat :=
  sevenBlock! L 4312 13 1 2 112 8 vL12_120

private theorem pL12_112 :
    Dense.pack ((L.drop 112).take 8) 4312 13 1 2 vL12_120 = vL12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_112 : Dense.pack (L.drop 112) 4312 13 1 2 0 = vL12_112 :=
  Dense.suffix (start := 112) (count := 8) qL12_120 pL12_112

private noncomputable def vL12_104 : Nat :=
  sevenBlock! L 4312 13 1 2 104 8 vL12_112

private theorem pL12_104 :
    Dense.pack ((L.drop 104).take 8) 4312 13 1 2 vL12_112 = vL12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_104 : Dense.pack (L.drop 104) 4312 13 1 2 0 = vL12_104 :=
  Dense.suffix (start := 104) (count := 8) qL12_112 pL12_104

private noncomputable def vL12_96 : Nat :=
  sevenBlock! L 4312 13 1 2 96 8 vL12_104

private theorem pL12_96 :
    Dense.pack ((L.drop 96).take 8) 4312 13 1 2 vL12_104 = vL12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_96 : Dense.pack (L.drop 96) 4312 13 1 2 0 = vL12_96 :=
  Dense.suffix (start := 96) (count := 8) qL12_104 pL12_96

private noncomputable def vL12_88 : Nat :=
  sevenBlock! L 4312 13 1 2 88 8 vL12_96

private theorem pL12_88 :
    Dense.pack ((L.drop 88).take 8) 4312 13 1 2 vL12_96 = vL12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_88 : Dense.pack (L.drop 88) 4312 13 1 2 0 = vL12_88 :=
  Dense.suffix (start := 88) (count := 8) qL12_96 pL12_88

private noncomputable def vL12_80 : Nat :=
  sevenBlock! L 4312 13 1 2 80 8 vL12_88

private theorem pL12_80 :
    Dense.pack ((L.drop 80).take 8) 4312 13 1 2 vL12_88 = vL12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_80 : Dense.pack (L.drop 80) 4312 13 1 2 0 = vL12_80 :=
  Dense.suffix (start := 80) (count := 8) qL12_88 pL12_80

private noncomputable def vL12_72 : Nat :=
  sevenBlock! L 4312 13 1 2 72 8 vL12_80

private theorem pL12_72 :
    Dense.pack ((L.drop 72).take 8) 4312 13 1 2 vL12_80 = vL12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_72 : Dense.pack (L.drop 72) 4312 13 1 2 0 = vL12_72 :=
  Dense.suffix (start := 72) (count := 8) qL12_80 pL12_72

private noncomputable def vL12_64 : Nat :=
  sevenBlock! L 4312 13 1 2 64 8 vL12_72

private theorem pL12_64 :
    Dense.pack ((L.drop 64).take 8) 4312 13 1 2 vL12_72 = vL12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_64 : Dense.pack (L.drop 64) 4312 13 1 2 0 = vL12_64 :=
  Dense.suffix (start := 64) (count := 8) qL12_72 pL12_64

private noncomputable def vL12_56 : Nat :=
  sevenBlock! L 4312 13 1 2 56 8 vL12_64

private theorem pL12_56 :
    Dense.pack ((L.drop 56).take 8) 4312 13 1 2 vL12_64 = vL12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_56 : Dense.pack (L.drop 56) 4312 13 1 2 0 = vL12_56 :=
  Dense.suffix (start := 56) (count := 8) qL12_64 pL12_56

private noncomputable def vL12_48 : Nat :=
  sevenBlock! L 4312 13 1 2 48 8 vL12_56

private theorem pL12_48 :
    Dense.pack ((L.drop 48).take 8) 4312 13 1 2 vL12_56 = vL12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_48 : Dense.pack (L.drop 48) 4312 13 1 2 0 = vL12_48 :=
  Dense.suffix (start := 48) (count := 8) qL12_56 pL12_48

private noncomputable def vL12_40 : Nat :=
  sevenBlock! L 4312 13 1 2 40 8 vL12_48

private theorem pL12_40 :
    Dense.pack ((L.drop 40).take 8) 4312 13 1 2 vL12_48 = vL12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_40 : Dense.pack (L.drop 40) 4312 13 1 2 0 = vL12_40 :=
  Dense.suffix (start := 40) (count := 8) qL12_48 pL12_40

private noncomputable def vL12_32 : Nat :=
  sevenBlock! L 4312 13 1 2 32 8 vL12_40

private theorem pL12_32 :
    Dense.pack ((L.drop 32).take 8) 4312 13 1 2 vL12_40 = vL12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_32 : Dense.pack (L.drop 32) 4312 13 1 2 0 = vL12_32 :=
  Dense.suffix (start := 32) (count := 8) qL12_40 pL12_32

private noncomputable def vL12_24 : Nat :=
  sevenBlock! L 4312 13 1 2 24 8 vL12_32

private theorem pL12_24 :
    Dense.pack ((L.drop 24).take 8) 4312 13 1 2 vL12_32 = vL12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_24 : Dense.pack (L.drop 24) 4312 13 1 2 0 = vL12_24 :=
  Dense.suffix (start := 24) (count := 8) qL12_32 pL12_24

private noncomputable def vL12_16 : Nat :=
  sevenBlock! L 4312 13 1 2 16 8 vL12_24

private theorem pL12_16 :
    Dense.pack ((L.drop 16).take 8) 4312 13 1 2 vL12_24 = vL12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_16 : Dense.pack (L.drop 16) 4312 13 1 2 0 = vL12_16 :=
  Dense.suffix (start := 16) (count := 8) qL12_24 pL12_16

private noncomputable def vL12_8 : Nat :=
  sevenBlock! L 4312 13 1 2 8 8 vL12_16

private theorem pL12_8 :
    Dense.pack ((L.drop 8).take 8) 4312 13 1 2 vL12_16 = vL12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_8 : Dense.pack (L.drop 8) 4312 13 1 2 0 = vL12_8 :=
  Dense.suffix (start := 8) (count := 8) qL12_16 pL12_8

private noncomputable def vL12_0 : Nat :=
  sevenBlock! L 4312 13 1 2 0 8 vL12_8

private theorem pL12_0 : Dense.pack (L.take 8) 4312 13 1 2 vL12_8 = vL12_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_0 : Dense.pack L 4312 13 1 2 0 = vL12_0 :=
  Dense.first (count := 8) qL12_8 pL12_0

private noncomputable def vR12_168 : Nat :=
  sevenBlock! R 4312 13 1 2 168 5 0

private theorem qR12_168 : Dense.pack (R.drop 168) 4312 13 1 2 0 = vR12_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR12_160 : Nat :=
  sevenBlock! R 4312 13 1 2 160 8 vR12_168

private theorem pR12_160 :
    Dense.pack ((R.drop 160).take 8) 4312 13 1 2 vR12_168 = vR12_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_160 : Dense.pack (R.drop 160) 4312 13 1 2 0 = vR12_160 :=
  Dense.suffix (start := 160) (count := 8) qR12_168 pR12_160

private noncomputable def vR12_152 : Nat :=
  sevenBlock! R 4312 13 1 2 152 8 vR12_160

private theorem pR12_152 :
    Dense.pack ((R.drop 152).take 8) 4312 13 1 2 vR12_160 = vR12_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_152 : Dense.pack (R.drop 152) 4312 13 1 2 0 = vR12_152 :=
  Dense.suffix (start := 152) (count := 8) qR12_160 pR12_152

private noncomputable def vR12_144 : Nat :=
  sevenBlock! R 4312 13 1 2 144 8 vR12_152

private theorem pR12_144 :
    Dense.pack ((R.drop 144).take 8) 4312 13 1 2 vR12_152 = vR12_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_144 : Dense.pack (R.drop 144) 4312 13 1 2 0 = vR12_144 :=
  Dense.suffix (start := 144) (count := 8) qR12_152 pR12_144

private noncomputable def vR12_136 : Nat :=
  sevenBlock! R 4312 13 1 2 136 8 vR12_144

private theorem pR12_136 :
    Dense.pack ((R.drop 136).take 8) 4312 13 1 2 vR12_144 = vR12_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_136 : Dense.pack (R.drop 136) 4312 13 1 2 0 = vR12_136 :=
  Dense.suffix (start := 136) (count := 8) qR12_144 pR12_136

private noncomputable def vR12_128 : Nat :=
  sevenBlock! R 4312 13 1 2 128 8 vR12_136

private theorem pR12_128 :
    Dense.pack ((R.drop 128).take 8) 4312 13 1 2 vR12_136 = vR12_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_128 : Dense.pack (R.drop 128) 4312 13 1 2 0 = vR12_128 :=
  Dense.suffix (start := 128) (count := 8) qR12_136 pR12_128

private noncomputable def vR12_120 : Nat :=
  sevenBlock! R 4312 13 1 2 120 8 vR12_128

private theorem pR12_120 :
    Dense.pack ((R.drop 120).take 8) 4312 13 1 2 vR12_128 = vR12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_120 : Dense.pack (R.drop 120) 4312 13 1 2 0 = vR12_120 :=
  Dense.suffix (start := 120) (count := 8) qR12_128 pR12_120

private noncomputable def vR12_112 : Nat :=
  sevenBlock! R 4312 13 1 2 112 8 vR12_120

private theorem pR12_112 :
    Dense.pack ((R.drop 112).take 8) 4312 13 1 2 vR12_120 = vR12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_112 : Dense.pack (R.drop 112) 4312 13 1 2 0 = vR12_112 :=
  Dense.suffix (start := 112) (count := 8) qR12_120 pR12_112

private noncomputable def vR12_104 : Nat :=
  sevenBlock! R 4312 13 1 2 104 8 vR12_112

private theorem pR12_104 :
    Dense.pack ((R.drop 104).take 8) 4312 13 1 2 vR12_112 = vR12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_104 : Dense.pack (R.drop 104) 4312 13 1 2 0 = vR12_104 :=
  Dense.suffix (start := 104) (count := 8) qR12_112 pR12_104

private noncomputable def vR12_96 : Nat :=
  sevenBlock! R 4312 13 1 2 96 8 vR12_104

private theorem pR12_96 :
    Dense.pack ((R.drop 96).take 8) 4312 13 1 2 vR12_104 = vR12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_96 : Dense.pack (R.drop 96) 4312 13 1 2 0 = vR12_96 :=
  Dense.suffix (start := 96) (count := 8) qR12_104 pR12_96

private noncomputable def vR12_88 : Nat :=
  sevenBlock! R 4312 13 1 2 88 8 vR12_96

private theorem pR12_88 :
    Dense.pack ((R.drop 88).take 8) 4312 13 1 2 vR12_96 = vR12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_88 : Dense.pack (R.drop 88) 4312 13 1 2 0 = vR12_88 :=
  Dense.suffix (start := 88) (count := 8) qR12_96 pR12_88

private noncomputable def vR12_80 : Nat :=
  sevenBlock! R 4312 13 1 2 80 8 vR12_88

private theorem pR12_80 :
    Dense.pack ((R.drop 80).take 8) 4312 13 1 2 vR12_88 = vR12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_80 : Dense.pack (R.drop 80) 4312 13 1 2 0 = vR12_80 :=
  Dense.suffix (start := 80) (count := 8) qR12_88 pR12_80

private noncomputable def vR12_72 : Nat :=
  sevenBlock! R 4312 13 1 2 72 8 vR12_80

private theorem pR12_72 :
    Dense.pack ((R.drop 72).take 8) 4312 13 1 2 vR12_80 = vR12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_72 : Dense.pack (R.drop 72) 4312 13 1 2 0 = vR12_72 :=
  Dense.suffix (start := 72) (count := 8) qR12_80 pR12_72

private noncomputable def vR12_64 : Nat :=
  sevenBlock! R 4312 13 1 2 64 8 vR12_72

private theorem pR12_64 :
    Dense.pack ((R.drop 64).take 8) 4312 13 1 2 vR12_72 = vR12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_64 : Dense.pack (R.drop 64) 4312 13 1 2 0 = vR12_64 :=
  Dense.suffix (start := 64) (count := 8) qR12_72 pR12_64

private noncomputable def vR12_56 : Nat :=
  sevenBlock! R 4312 13 1 2 56 8 vR12_64

private theorem pR12_56 :
    Dense.pack ((R.drop 56).take 8) 4312 13 1 2 vR12_64 = vR12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_56 : Dense.pack (R.drop 56) 4312 13 1 2 0 = vR12_56 :=
  Dense.suffix (start := 56) (count := 8) qR12_64 pR12_56

private noncomputable def vR12_48 : Nat :=
  sevenBlock! R 4312 13 1 2 48 8 vR12_56

private theorem pR12_48 :
    Dense.pack ((R.drop 48).take 8) 4312 13 1 2 vR12_56 = vR12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_48 : Dense.pack (R.drop 48) 4312 13 1 2 0 = vR12_48 :=
  Dense.suffix (start := 48) (count := 8) qR12_56 pR12_48

private noncomputable def vR12_40 : Nat :=
  sevenBlock! R 4312 13 1 2 40 8 vR12_48

private theorem pR12_40 :
    Dense.pack ((R.drop 40).take 8) 4312 13 1 2 vR12_48 = vR12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_40 : Dense.pack (R.drop 40) 4312 13 1 2 0 = vR12_40 :=
  Dense.suffix (start := 40) (count := 8) qR12_48 pR12_40

private noncomputable def vR12_32 : Nat :=
  sevenBlock! R 4312 13 1 2 32 8 vR12_40

private theorem pR12_32 :
    Dense.pack ((R.drop 32).take 8) 4312 13 1 2 vR12_40 = vR12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_32 : Dense.pack (R.drop 32) 4312 13 1 2 0 = vR12_32 :=
  Dense.suffix (start := 32) (count := 8) qR12_40 pR12_32

private noncomputable def vR12_24 : Nat :=
  sevenBlock! R 4312 13 1 2 24 8 vR12_32

private theorem pR12_24 :
    Dense.pack ((R.drop 24).take 8) 4312 13 1 2 vR12_32 = vR12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_24 : Dense.pack (R.drop 24) 4312 13 1 2 0 = vR12_24 :=
  Dense.suffix (start := 24) (count := 8) qR12_32 pR12_24

private noncomputable def vR12_16 : Nat :=
  sevenBlock! R 4312 13 1 2 16 8 vR12_24

private theorem pR12_16 :
    Dense.pack ((R.drop 16).take 8) 4312 13 1 2 vR12_24 = vR12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_16 : Dense.pack (R.drop 16) 4312 13 1 2 0 = vR12_16 :=
  Dense.suffix (start := 16) (count := 8) qR12_24 pR12_16

private noncomputable def vR12_8 : Nat :=
  sevenBlock! R 4312 13 1 2 8 8 vR12_16

private theorem pR12_8 :
    Dense.pack ((R.drop 8).take 8) 4312 13 1 2 vR12_16 = vR12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_8 : Dense.pack (R.drop 8) 4312 13 1 2 0 = vR12_8 :=
  Dense.suffix (start := 8) (count := 8) qR12_16 pR12_8

private theorem pR12_0 : Dense.pack (R.take 8) 4312 13 1 2 vR12_8 = vL12_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_0 : Dense.pack R 4312 13 1 2 0 = vL12_0 :=
  Dense.first (count := 8) qR12_8 pR12_0

theorem joinedA12 : Dense.widePack L 4312 13 1 2 0 = Dense.widePack R 4312 13 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL12_0.trans qR12_0.symm

private noncomputable def vL13_168 : Nat :=
  sevenBlock! L 4312 37 1 3 168 5 0

private theorem qL13_168 : Dense.pack (L.drop 168) 4312 37 1 3 0 = vL13_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL13_160 : Nat :=
  sevenBlock! L 4312 37 1 3 160 8 vL13_168

private theorem pL13_160 :
    Dense.pack ((L.drop 160).take 8) 4312 37 1 3 vL13_168 = vL13_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_160 : Dense.pack (L.drop 160) 4312 37 1 3 0 = vL13_160 :=
  Dense.suffix (start := 160) (count := 8) qL13_168 pL13_160

private noncomputable def vL13_152 : Nat :=
  sevenBlock! L 4312 37 1 3 152 8 vL13_160

private theorem pL13_152 :
    Dense.pack ((L.drop 152).take 8) 4312 37 1 3 vL13_160 = vL13_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_152 : Dense.pack (L.drop 152) 4312 37 1 3 0 = vL13_152 :=
  Dense.suffix (start := 152) (count := 8) qL13_160 pL13_152

private noncomputable def vL13_144 : Nat :=
  sevenBlock! L 4312 37 1 3 144 8 vL13_152

private theorem pL13_144 :
    Dense.pack ((L.drop 144).take 8) 4312 37 1 3 vL13_152 = vL13_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_144 : Dense.pack (L.drop 144) 4312 37 1 3 0 = vL13_144 :=
  Dense.suffix (start := 144) (count := 8) qL13_152 pL13_144

private noncomputable def vL13_136 : Nat :=
  sevenBlock! L 4312 37 1 3 136 8 vL13_144

private theorem pL13_136 :
    Dense.pack ((L.drop 136).take 8) 4312 37 1 3 vL13_144 = vL13_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_136 : Dense.pack (L.drop 136) 4312 37 1 3 0 = vL13_136 :=
  Dense.suffix (start := 136) (count := 8) qL13_144 pL13_136

private noncomputable def vL13_128 : Nat :=
  sevenBlock! L 4312 37 1 3 128 8 vL13_136

private theorem pL13_128 :
    Dense.pack ((L.drop 128).take 8) 4312 37 1 3 vL13_136 = vL13_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_128 : Dense.pack (L.drop 128) 4312 37 1 3 0 = vL13_128 :=
  Dense.suffix (start := 128) (count := 8) qL13_136 pL13_128

private noncomputable def vL13_120 : Nat :=
  sevenBlock! L 4312 37 1 3 120 8 vL13_128

private theorem pL13_120 :
    Dense.pack ((L.drop 120).take 8) 4312 37 1 3 vL13_128 = vL13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_120 : Dense.pack (L.drop 120) 4312 37 1 3 0 = vL13_120 :=
  Dense.suffix (start := 120) (count := 8) qL13_128 pL13_120

private noncomputable def vL13_112 : Nat :=
  sevenBlock! L 4312 37 1 3 112 8 vL13_120

private theorem pL13_112 :
    Dense.pack ((L.drop 112).take 8) 4312 37 1 3 vL13_120 = vL13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_112 : Dense.pack (L.drop 112) 4312 37 1 3 0 = vL13_112 :=
  Dense.suffix (start := 112) (count := 8) qL13_120 pL13_112

private noncomputable def vL13_104 : Nat :=
  sevenBlock! L 4312 37 1 3 104 8 vL13_112

private theorem pL13_104 :
    Dense.pack ((L.drop 104).take 8) 4312 37 1 3 vL13_112 = vL13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_104 : Dense.pack (L.drop 104) 4312 37 1 3 0 = vL13_104 :=
  Dense.suffix (start := 104) (count := 8) qL13_112 pL13_104

private noncomputable def vL13_96 : Nat :=
  sevenBlock! L 4312 37 1 3 96 8 vL13_104

private theorem pL13_96 :
    Dense.pack ((L.drop 96).take 8) 4312 37 1 3 vL13_104 = vL13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_96 : Dense.pack (L.drop 96) 4312 37 1 3 0 = vL13_96 :=
  Dense.suffix (start := 96) (count := 8) qL13_104 pL13_96

private noncomputable def vL13_88 : Nat :=
  sevenBlock! L 4312 37 1 3 88 8 vL13_96

private theorem pL13_88 :
    Dense.pack ((L.drop 88).take 8) 4312 37 1 3 vL13_96 = vL13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_88 : Dense.pack (L.drop 88) 4312 37 1 3 0 = vL13_88 :=
  Dense.suffix (start := 88) (count := 8) qL13_96 pL13_88

private noncomputable def vL13_80 : Nat :=
  sevenBlock! L 4312 37 1 3 80 8 vL13_88

private theorem pL13_80 :
    Dense.pack ((L.drop 80).take 8) 4312 37 1 3 vL13_88 = vL13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_80 : Dense.pack (L.drop 80) 4312 37 1 3 0 = vL13_80 :=
  Dense.suffix (start := 80) (count := 8) qL13_88 pL13_80

private noncomputable def vL13_72 : Nat :=
  sevenBlock! L 4312 37 1 3 72 8 vL13_80

private theorem pL13_72 :
    Dense.pack ((L.drop 72).take 8) 4312 37 1 3 vL13_80 = vL13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_72 : Dense.pack (L.drop 72) 4312 37 1 3 0 = vL13_72 :=
  Dense.suffix (start := 72) (count := 8) qL13_80 pL13_72

private noncomputable def vL13_64 : Nat :=
  sevenBlock! L 4312 37 1 3 64 8 vL13_72

private theorem pL13_64 :
    Dense.pack ((L.drop 64).take 8) 4312 37 1 3 vL13_72 = vL13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_64 : Dense.pack (L.drop 64) 4312 37 1 3 0 = vL13_64 :=
  Dense.suffix (start := 64) (count := 8) qL13_72 pL13_64

private noncomputable def vL13_56 : Nat :=
  sevenBlock! L 4312 37 1 3 56 8 vL13_64

private theorem pL13_56 :
    Dense.pack ((L.drop 56).take 8) 4312 37 1 3 vL13_64 = vL13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_56 : Dense.pack (L.drop 56) 4312 37 1 3 0 = vL13_56 :=
  Dense.suffix (start := 56) (count := 8) qL13_64 pL13_56

private noncomputable def vL13_48 : Nat :=
  sevenBlock! L 4312 37 1 3 48 8 vL13_56

private theorem pL13_48 :
    Dense.pack ((L.drop 48).take 8) 4312 37 1 3 vL13_56 = vL13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_48 : Dense.pack (L.drop 48) 4312 37 1 3 0 = vL13_48 :=
  Dense.suffix (start := 48) (count := 8) qL13_56 pL13_48

private noncomputable def vL13_40 : Nat :=
  sevenBlock! L 4312 37 1 3 40 8 vL13_48

private theorem pL13_40 :
    Dense.pack ((L.drop 40).take 8) 4312 37 1 3 vL13_48 = vL13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_40 : Dense.pack (L.drop 40) 4312 37 1 3 0 = vL13_40 :=
  Dense.suffix (start := 40) (count := 8) qL13_48 pL13_40

private noncomputable def vL13_32 : Nat :=
  sevenBlock! L 4312 37 1 3 32 8 vL13_40

private theorem pL13_32 :
    Dense.pack ((L.drop 32).take 8) 4312 37 1 3 vL13_40 = vL13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_32 : Dense.pack (L.drop 32) 4312 37 1 3 0 = vL13_32 :=
  Dense.suffix (start := 32) (count := 8) qL13_40 pL13_32

private noncomputable def vL13_24 : Nat :=
  sevenBlock! L 4312 37 1 3 24 8 vL13_32

private theorem pL13_24 :
    Dense.pack ((L.drop 24).take 8) 4312 37 1 3 vL13_32 = vL13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_24 : Dense.pack (L.drop 24) 4312 37 1 3 0 = vL13_24 :=
  Dense.suffix (start := 24) (count := 8) qL13_32 pL13_24

private noncomputable def vL13_16 : Nat :=
  sevenBlock! L 4312 37 1 3 16 8 vL13_24

private theorem pL13_16 :
    Dense.pack ((L.drop 16).take 8) 4312 37 1 3 vL13_24 = vL13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_16 : Dense.pack (L.drop 16) 4312 37 1 3 0 = vL13_16 :=
  Dense.suffix (start := 16) (count := 8) qL13_24 pL13_16

private noncomputable def vL13_8 : Nat :=
  sevenBlock! L 4312 37 1 3 8 8 vL13_16

private theorem pL13_8 :
    Dense.pack ((L.drop 8).take 8) 4312 37 1 3 vL13_16 = vL13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_8 : Dense.pack (L.drop 8) 4312 37 1 3 0 = vL13_8 :=
  Dense.suffix (start := 8) (count := 8) qL13_16 pL13_8

private noncomputable def vL13_0 : Nat :=
  sevenBlock! L 4312 37 1 3 0 8 vL13_8

private theorem pL13_0 : Dense.pack (L.take 8) 4312 37 1 3 vL13_8 = vL13_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_0 : Dense.pack L 4312 37 1 3 0 = vL13_0 :=
  Dense.first (count := 8) qL13_8 pL13_0

private noncomputable def vR13_168 : Nat :=
  sevenBlock! R 4312 37 1 3 168 5 0

private theorem qR13_168 : Dense.pack (R.drop 168) 4312 37 1 3 0 = vR13_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR13_160 : Nat :=
  sevenBlock! R 4312 37 1 3 160 8 vR13_168

private theorem pR13_160 :
    Dense.pack ((R.drop 160).take 8) 4312 37 1 3 vR13_168 = vR13_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_160 : Dense.pack (R.drop 160) 4312 37 1 3 0 = vR13_160 :=
  Dense.suffix (start := 160) (count := 8) qR13_168 pR13_160

private noncomputable def vR13_152 : Nat :=
  sevenBlock! R 4312 37 1 3 152 8 vR13_160

private theorem pR13_152 :
    Dense.pack ((R.drop 152).take 8) 4312 37 1 3 vR13_160 = vR13_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_152 : Dense.pack (R.drop 152) 4312 37 1 3 0 = vR13_152 :=
  Dense.suffix (start := 152) (count := 8) qR13_160 pR13_152

private noncomputable def vR13_144 : Nat :=
  sevenBlock! R 4312 37 1 3 144 8 vR13_152

private theorem pR13_144 :
    Dense.pack ((R.drop 144).take 8) 4312 37 1 3 vR13_152 = vR13_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_144 : Dense.pack (R.drop 144) 4312 37 1 3 0 = vR13_144 :=
  Dense.suffix (start := 144) (count := 8) qR13_152 pR13_144

private noncomputable def vR13_136 : Nat :=
  sevenBlock! R 4312 37 1 3 136 8 vR13_144

private theorem pR13_136 :
    Dense.pack ((R.drop 136).take 8) 4312 37 1 3 vR13_144 = vR13_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_136 : Dense.pack (R.drop 136) 4312 37 1 3 0 = vR13_136 :=
  Dense.suffix (start := 136) (count := 8) qR13_144 pR13_136

private noncomputable def vR13_128 : Nat :=
  sevenBlock! R 4312 37 1 3 128 8 vR13_136

private theorem pR13_128 :
    Dense.pack ((R.drop 128).take 8) 4312 37 1 3 vR13_136 = vR13_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_128 : Dense.pack (R.drop 128) 4312 37 1 3 0 = vR13_128 :=
  Dense.suffix (start := 128) (count := 8) qR13_136 pR13_128

private noncomputable def vR13_120 : Nat :=
  sevenBlock! R 4312 37 1 3 120 8 vR13_128

private theorem pR13_120 :
    Dense.pack ((R.drop 120).take 8) 4312 37 1 3 vR13_128 = vR13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_120 : Dense.pack (R.drop 120) 4312 37 1 3 0 = vR13_120 :=
  Dense.suffix (start := 120) (count := 8) qR13_128 pR13_120

private noncomputable def vR13_112 : Nat :=
  sevenBlock! R 4312 37 1 3 112 8 vR13_120

private theorem pR13_112 :
    Dense.pack ((R.drop 112).take 8) 4312 37 1 3 vR13_120 = vR13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_112 : Dense.pack (R.drop 112) 4312 37 1 3 0 = vR13_112 :=
  Dense.suffix (start := 112) (count := 8) qR13_120 pR13_112

private noncomputable def vR13_104 : Nat :=
  sevenBlock! R 4312 37 1 3 104 8 vR13_112

private theorem pR13_104 :
    Dense.pack ((R.drop 104).take 8) 4312 37 1 3 vR13_112 = vR13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_104 : Dense.pack (R.drop 104) 4312 37 1 3 0 = vR13_104 :=
  Dense.suffix (start := 104) (count := 8) qR13_112 pR13_104

private noncomputable def vR13_96 : Nat :=
  sevenBlock! R 4312 37 1 3 96 8 vR13_104

private theorem pR13_96 :
    Dense.pack ((R.drop 96).take 8) 4312 37 1 3 vR13_104 = vR13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_96 : Dense.pack (R.drop 96) 4312 37 1 3 0 = vR13_96 :=
  Dense.suffix (start := 96) (count := 8) qR13_104 pR13_96

private noncomputable def vR13_88 : Nat :=
  sevenBlock! R 4312 37 1 3 88 8 vR13_96

private theorem pR13_88 :
    Dense.pack ((R.drop 88).take 8) 4312 37 1 3 vR13_96 = vR13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_88 : Dense.pack (R.drop 88) 4312 37 1 3 0 = vR13_88 :=
  Dense.suffix (start := 88) (count := 8) qR13_96 pR13_88

private noncomputable def vR13_80 : Nat :=
  sevenBlock! R 4312 37 1 3 80 8 vR13_88

private theorem pR13_80 :
    Dense.pack ((R.drop 80).take 8) 4312 37 1 3 vR13_88 = vR13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_80 : Dense.pack (R.drop 80) 4312 37 1 3 0 = vR13_80 :=
  Dense.suffix (start := 80) (count := 8) qR13_88 pR13_80

private noncomputable def vR13_72 : Nat :=
  sevenBlock! R 4312 37 1 3 72 8 vR13_80

private theorem pR13_72 :
    Dense.pack ((R.drop 72).take 8) 4312 37 1 3 vR13_80 = vR13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_72 : Dense.pack (R.drop 72) 4312 37 1 3 0 = vR13_72 :=
  Dense.suffix (start := 72) (count := 8) qR13_80 pR13_72

private noncomputable def vR13_64 : Nat :=
  sevenBlock! R 4312 37 1 3 64 8 vR13_72

private theorem pR13_64 :
    Dense.pack ((R.drop 64).take 8) 4312 37 1 3 vR13_72 = vR13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_64 : Dense.pack (R.drop 64) 4312 37 1 3 0 = vR13_64 :=
  Dense.suffix (start := 64) (count := 8) qR13_72 pR13_64

private noncomputable def vR13_56 : Nat :=
  sevenBlock! R 4312 37 1 3 56 8 vR13_64

private theorem pR13_56 :
    Dense.pack ((R.drop 56).take 8) 4312 37 1 3 vR13_64 = vR13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_56 : Dense.pack (R.drop 56) 4312 37 1 3 0 = vR13_56 :=
  Dense.suffix (start := 56) (count := 8) qR13_64 pR13_56

private noncomputable def vR13_48 : Nat :=
  sevenBlock! R 4312 37 1 3 48 8 vR13_56

private theorem pR13_48 :
    Dense.pack ((R.drop 48).take 8) 4312 37 1 3 vR13_56 = vR13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_48 : Dense.pack (R.drop 48) 4312 37 1 3 0 = vR13_48 :=
  Dense.suffix (start := 48) (count := 8) qR13_56 pR13_48

private noncomputable def vR13_40 : Nat :=
  sevenBlock! R 4312 37 1 3 40 8 vR13_48

private theorem pR13_40 :
    Dense.pack ((R.drop 40).take 8) 4312 37 1 3 vR13_48 = vR13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_40 : Dense.pack (R.drop 40) 4312 37 1 3 0 = vR13_40 :=
  Dense.suffix (start := 40) (count := 8) qR13_48 pR13_40

private noncomputable def vR13_32 : Nat :=
  sevenBlock! R 4312 37 1 3 32 8 vR13_40

private theorem pR13_32 :
    Dense.pack ((R.drop 32).take 8) 4312 37 1 3 vR13_40 = vR13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_32 : Dense.pack (R.drop 32) 4312 37 1 3 0 = vR13_32 :=
  Dense.suffix (start := 32) (count := 8) qR13_40 pR13_32

private noncomputable def vR13_24 : Nat :=
  sevenBlock! R 4312 37 1 3 24 8 vR13_32

private theorem pR13_24 :
    Dense.pack ((R.drop 24).take 8) 4312 37 1 3 vR13_32 = vR13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_24 : Dense.pack (R.drop 24) 4312 37 1 3 0 = vR13_24 :=
  Dense.suffix (start := 24) (count := 8) qR13_32 pR13_24

private noncomputable def vR13_16 : Nat :=
  sevenBlock! R 4312 37 1 3 16 8 vR13_24

private theorem pR13_16 :
    Dense.pack ((R.drop 16).take 8) 4312 37 1 3 vR13_24 = vR13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_16 : Dense.pack (R.drop 16) 4312 37 1 3 0 = vR13_16 :=
  Dense.suffix (start := 16) (count := 8) qR13_24 pR13_16

private noncomputable def vR13_8 : Nat :=
  sevenBlock! R 4312 37 1 3 8 8 vR13_16

private theorem pR13_8 :
    Dense.pack ((R.drop 8).take 8) 4312 37 1 3 vR13_16 = vR13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_8 : Dense.pack (R.drop 8) 4312 37 1 3 0 = vR13_8 :=
  Dense.suffix (start := 8) (count := 8) qR13_16 pR13_8

private theorem pR13_0 : Dense.pack (R.take 8) 4312 37 1 3 vR13_8 = vL13_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_0 : Dense.pack R 4312 37 1 3 0 = vL13_0 :=
  Dense.first (count := 8) qR13_8 pR13_0

theorem joinedA13 : Dense.widePack L 4312 37 1 3 0 = Dense.widePack R 4312 37 1 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL13_0.trans qR13_0.symm

private noncomputable def vL14_168 : Nat :=
  sevenBlock! L 4312 15 1 4 168 5 0

private theorem qL14_168 : Dense.pack (L.drop 168) 4312 15 1 4 0 = vL14_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL14_160 : Nat :=
  sevenBlock! L 4312 15 1 4 160 8 vL14_168

private theorem pL14_160 :
    Dense.pack ((L.drop 160).take 8) 4312 15 1 4 vL14_168 = vL14_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_160 : Dense.pack (L.drop 160) 4312 15 1 4 0 = vL14_160 :=
  Dense.suffix (start := 160) (count := 8) qL14_168 pL14_160

private noncomputable def vL14_152 : Nat :=
  sevenBlock! L 4312 15 1 4 152 8 vL14_160

private theorem pL14_152 :
    Dense.pack ((L.drop 152).take 8) 4312 15 1 4 vL14_160 = vL14_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_152 : Dense.pack (L.drop 152) 4312 15 1 4 0 = vL14_152 :=
  Dense.suffix (start := 152) (count := 8) qL14_160 pL14_152

private noncomputable def vL14_144 : Nat :=
  sevenBlock! L 4312 15 1 4 144 8 vL14_152

private theorem pL14_144 :
    Dense.pack ((L.drop 144).take 8) 4312 15 1 4 vL14_152 = vL14_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_144 : Dense.pack (L.drop 144) 4312 15 1 4 0 = vL14_144 :=
  Dense.suffix (start := 144) (count := 8) qL14_152 pL14_144

private noncomputable def vL14_136 : Nat :=
  sevenBlock! L 4312 15 1 4 136 8 vL14_144

private theorem pL14_136 :
    Dense.pack ((L.drop 136).take 8) 4312 15 1 4 vL14_144 = vL14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_136 : Dense.pack (L.drop 136) 4312 15 1 4 0 = vL14_136 :=
  Dense.suffix (start := 136) (count := 8) qL14_144 pL14_136

private noncomputable def vL14_128 : Nat :=
  sevenBlock! L 4312 15 1 4 128 8 vL14_136

private theorem pL14_128 :
    Dense.pack ((L.drop 128).take 8) 4312 15 1 4 vL14_136 = vL14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_128 : Dense.pack (L.drop 128) 4312 15 1 4 0 = vL14_128 :=
  Dense.suffix (start := 128) (count := 8) qL14_136 pL14_128

private noncomputable def vL14_120 : Nat :=
  sevenBlock! L 4312 15 1 4 120 8 vL14_128

private theorem pL14_120 :
    Dense.pack ((L.drop 120).take 8) 4312 15 1 4 vL14_128 = vL14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_120 : Dense.pack (L.drop 120) 4312 15 1 4 0 = vL14_120 :=
  Dense.suffix (start := 120) (count := 8) qL14_128 pL14_120

private noncomputable def vL14_112 : Nat :=
  sevenBlock! L 4312 15 1 4 112 8 vL14_120

private theorem pL14_112 :
    Dense.pack ((L.drop 112).take 8) 4312 15 1 4 vL14_120 = vL14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_112 : Dense.pack (L.drop 112) 4312 15 1 4 0 = vL14_112 :=
  Dense.suffix (start := 112) (count := 8) qL14_120 pL14_112

private noncomputable def vL14_104 : Nat :=
  sevenBlock! L 4312 15 1 4 104 8 vL14_112

private theorem pL14_104 :
    Dense.pack ((L.drop 104).take 8) 4312 15 1 4 vL14_112 = vL14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_104 : Dense.pack (L.drop 104) 4312 15 1 4 0 = vL14_104 :=
  Dense.suffix (start := 104) (count := 8) qL14_112 pL14_104

private noncomputable def vL14_96 : Nat :=
  sevenBlock! L 4312 15 1 4 96 8 vL14_104

private theorem pL14_96 :
    Dense.pack ((L.drop 96).take 8) 4312 15 1 4 vL14_104 = vL14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_96 : Dense.pack (L.drop 96) 4312 15 1 4 0 = vL14_96 :=
  Dense.suffix (start := 96) (count := 8) qL14_104 pL14_96

private noncomputable def vL14_88 : Nat :=
  sevenBlock! L 4312 15 1 4 88 8 vL14_96

private theorem pL14_88 :
    Dense.pack ((L.drop 88).take 8) 4312 15 1 4 vL14_96 = vL14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_88 : Dense.pack (L.drop 88) 4312 15 1 4 0 = vL14_88 :=
  Dense.suffix (start := 88) (count := 8) qL14_96 pL14_88

private noncomputable def vL14_80 : Nat :=
  sevenBlock! L 4312 15 1 4 80 8 vL14_88

private theorem pL14_80 :
    Dense.pack ((L.drop 80).take 8) 4312 15 1 4 vL14_88 = vL14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_80 : Dense.pack (L.drop 80) 4312 15 1 4 0 = vL14_80 :=
  Dense.suffix (start := 80) (count := 8) qL14_88 pL14_80

private noncomputable def vL14_72 : Nat :=
  sevenBlock! L 4312 15 1 4 72 8 vL14_80

private theorem pL14_72 :
    Dense.pack ((L.drop 72).take 8) 4312 15 1 4 vL14_80 = vL14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_72 : Dense.pack (L.drop 72) 4312 15 1 4 0 = vL14_72 :=
  Dense.suffix (start := 72) (count := 8) qL14_80 pL14_72

private noncomputable def vL14_64 : Nat :=
  sevenBlock! L 4312 15 1 4 64 8 vL14_72

private theorem pL14_64 :
    Dense.pack ((L.drop 64).take 8) 4312 15 1 4 vL14_72 = vL14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_64 : Dense.pack (L.drop 64) 4312 15 1 4 0 = vL14_64 :=
  Dense.suffix (start := 64) (count := 8) qL14_72 pL14_64

private noncomputable def vL14_56 : Nat :=
  sevenBlock! L 4312 15 1 4 56 8 vL14_64

private theorem pL14_56 :
    Dense.pack ((L.drop 56).take 8) 4312 15 1 4 vL14_64 = vL14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_56 : Dense.pack (L.drop 56) 4312 15 1 4 0 = vL14_56 :=
  Dense.suffix (start := 56) (count := 8) qL14_64 pL14_56

private noncomputable def vL14_48 : Nat :=
  sevenBlock! L 4312 15 1 4 48 8 vL14_56

private theorem pL14_48 :
    Dense.pack ((L.drop 48).take 8) 4312 15 1 4 vL14_56 = vL14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_48 : Dense.pack (L.drop 48) 4312 15 1 4 0 = vL14_48 :=
  Dense.suffix (start := 48) (count := 8) qL14_56 pL14_48

private noncomputable def vL14_40 : Nat :=
  sevenBlock! L 4312 15 1 4 40 8 vL14_48

private theorem pL14_40 :
    Dense.pack ((L.drop 40).take 8) 4312 15 1 4 vL14_48 = vL14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_40 : Dense.pack (L.drop 40) 4312 15 1 4 0 = vL14_40 :=
  Dense.suffix (start := 40) (count := 8) qL14_48 pL14_40

private noncomputable def vL14_32 : Nat :=
  sevenBlock! L 4312 15 1 4 32 8 vL14_40

private theorem pL14_32 :
    Dense.pack ((L.drop 32).take 8) 4312 15 1 4 vL14_40 = vL14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_32 : Dense.pack (L.drop 32) 4312 15 1 4 0 = vL14_32 :=
  Dense.suffix (start := 32) (count := 8) qL14_40 pL14_32

private noncomputable def vL14_24 : Nat :=
  sevenBlock! L 4312 15 1 4 24 8 vL14_32

private theorem pL14_24 :
    Dense.pack ((L.drop 24).take 8) 4312 15 1 4 vL14_32 = vL14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_24 : Dense.pack (L.drop 24) 4312 15 1 4 0 = vL14_24 :=
  Dense.suffix (start := 24) (count := 8) qL14_32 pL14_24

private noncomputable def vL14_16 : Nat :=
  sevenBlock! L 4312 15 1 4 16 8 vL14_24

private theorem pL14_16 :
    Dense.pack ((L.drop 16).take 8) 4312 15 1 4 vL14_24 = vL14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_16 : Dense.pack (L.drop 16) 4312 15 1 4 0 = vL14_16 :=
  Dense.suffix (start := 16) (count := 8) qL14_24 pL14_16

private noncomputable def vL14_8 : Nat :=
  sevenBlock! L 4312 15 1 4 8 8 vL14_16

private theorem pL14_8 :
    Dense.pack ((L.drop 8).take 8) 4312 15 1 4 vL14_16 = vL14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_8 : Dense.pack (L.drop 8) 4312 15 1 4 0 = vL14_8 :=
  Dense.suffix (start := 8) (count := 8) qL14_16 pL14_8

private noncomputable def vL14_0 : Nat :=
  sevenBlock! L 4312 15 1 4 0 8 vL14_8

private theorem pL14_0 : Dense.pack (L.take 8) 4312 15 1 4 vL14_8 = vL14_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_0 : Dense.pack L 4312 15 1 4 0 = vL14_0 :=
  Dense.first (count := 8) qL14_8 pL14_0

private noncomputable def vR14_168 : Nat :=
  sevenBlock! R 4312 15 1 4 168 5 0

private theorem qR14_168 : Dense.pack (R.drop 168) 4312 15 1 4 0 = vR14_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR14_160 : Nat :=
  sevenBlock! R 4312 15 1 4 160 8 vR14_168

private theorem pR14_160 :
    Dense.pack ((R.drop 160).take 8) 4312 15 1 4 vR14_168 = vR14_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_160 : Dense.pack (R.drop 160) 4312 15 1 4 0 = vR14_160 :=
  Dense.suffix (start := 160) (count := 8) qR14_168 pR14_160

private noncomputable def vR14_152 : Nat :=
  sevenBlock! R 4312 15 1 4 152 8 vR14_160

private theorem pR14_152 :
    Dense.pack ((R.drop 152).take 8) 4312 15 1 4 vR14_160 = vR14_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_152 : Dense.pack (R.drop 152) 4312 15 1 4 0 = vR14_152 :=
  Dense.suffix (start := 152) (count := 8) qR14_160 pR14_152

private noncomputable def vR14_144 : Nat :=
  sevenBlock! R 4312 15 1 4 144 8 vR14_152

private theorem pR14_144 :
    Dense.pack ((R.drop 144).take 8) 4312 15 1 4 vR14_152 = vR14_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_144 : Dense.pack (R.drop 144) 4312 15 1 4 0 = vR14_144 :=
  Dense.suffix (start := 144) (count := 8) qR14_152 pR14_144

private noncomputable def vR14_136 : Nat :=
  sevenBlock! R 4312 15 1 4 136 8 vR14_144

private theorem pR14_136 :
    Dense.pack ((R.drop 136).take 8) 4312 15 1 4 vR14_144 = vR14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_136 : Dense.pack (R.drop 136) 4312 15 1 4 0 = vR14_136 :=
  Dense.suffix (start := 136) (count := 8) qR14_144 pR14_136

private noncomputable def vR14_128 : Nat :=
  sevenBlock! R 4312 15 1 4 128 8 vR14_136

private theorem pR14_128 :
    Dense.pack ((R.drop 128).take 8) 4312 15 1 4 vR14_136 = vR14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_128 : Dense.pack (R.drop 128) 4312 15 1 4 0 = vR14_128 :=
  Dense.suffix (start := 128) (count := 8) qR14_136 pR14_128

private noncomputable def vR14_120 : Nat :=
  sevenBlock! R 4312 15 1 4 120 8 vR14_128

private theorem pR14_120 :
    Dense.pack ((R.drop 120).take 8) 4312 15 1 4 vR14_128 = vR14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_120 : Dense.pack (R.drop 120) 4312 15 1 4 0 = vR14_120 :=
  Dense.suffix (start := 120) (count := 8) qR14_128 pR14_120

private noncomputable def vR14_112 : Nat :=
  sevenBlock! R 4312 15 1 4 112 8 vR14_120

private theorem pR14_112 :
    Dense.pack ((R.drop 112).take 8) 4312 15 1 4 vR14_120 = vR14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_112 : Dense.pack (R.drop 112) 4312 15 1 4 0 = vR14_112 :=
  Dense.suffix (start := 112) (count := 8) qR14_120 pR14_112

private noncomputable def vR14_104 : Nat :=
  sevenBlock! R 4312 15 1 4 104 8 vR14_112

private theorem pR14_104 :
    Dense.pack ((R.drop 104).take 8) 4312 15 1 4 vR14_112 = vR14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_104 : Dense.pack (R.drop 104) 4312 15 1 4 0 = vR14_104 :=
  Dense.suffix (start := 104) (count := 8) qR14_112 pR14_104

private noncomputable def vR14_96 : Nat :=
  sevenBlock! R 4312 15 1 4 96 8 vR14_104

private theorem pR14_96 :
    Dense.pack ((R.drop 96).take 8) 4312 15 1 4 vR14_104 = vR14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_96 : Dense.pack (R.drop 96) 4312 15 1 4 0 = vR14_96 :=
  Dense.suffix (start := 96) (count := 8) qR14_104 pR14_96

private noncomputable def vR14_88 : Nat :=
  sevenBlock! R 4312 15 1 4 88 8 vR14_96

private theorem pR14_88 :
    Dense.pack ((R.drop 88).take 8) 4312 15 1 4 vR14_96 = vR14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_88 : Dense.pack (R.drop 88) 4312 15 1 4 0 = vR14_88 :=
  Dense.suffix (start := 88) (count := 8) qR14_96 pR14_88

private noncomputable def vR14_80 : Nat :=
  sevenBlock! R 4312 15 1 4 80 8 vR14_88

private theorem pR14_80 :
    Dense.pack ((R.drop 80).take 8) 4312 15 1 4 vR14_88 = vR14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_80 : Dense.pack (R.drop 80) 4312 15 1 4 0 = vR14_80 :=
  Dense.suffix (start := 80) (count := 8) qR14_88 pR14_80

private noncomputable def vR14_72 : Nat :=
  sevenBlock! R 4312 15 1 4 72 8 vR14_80

private theorem pR14_72 :
    Dense.pack ((R.drop 72).take 8) 4312 15 1 4 vR14_80 = vR14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_72 : Dense.pack (R.drop 72) 4312 15 1 4 0 = vR14_72 :=
  Dense.suffix (start := 72) (count := 8) qR14_80 pR14_72

private noncomputable def vR14_64 : Nat :=
  sevenBlock! R 4312 15 1 4 64 8 vR14_72

private theorem pR14_64 :
    Dense.pack ((R.drop 64).take 8) 4312 15 1 4 vR14_72 = vR14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_64 : Dense.pack (R.drop 64) 4312 15 1 4 0 = vR14_64 :=
  Dense.suffix (start := 64) (count := 8) qR14_72 pR14_64

private noncomputable def vR14_56 : Nat :=
  sevenBlock! R 4312 15 1 4 56 8 vR14_64

private theorem pR14_56 :
    Dense.pack ((R.drop 56).take 8) 4312 15 1 4 vR14_64 = vR14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_56 : Dense.pack (R.drop 56) 4312 15 1 4 0 = vR14_56 :=
  Dense.suffix (start := 56) (count := 8) qR14_64 pR14_56

private noncomputable def vR14_48 : Nat :=
  sevenBlock! R 4312 15 1 4 48 8 vR14_56

private theorem pR14_48 :
    Dense.pack ((R.drop 48).take 8) 4312 15 1 4 vR14_56 = vR14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_48 : Dense.pack (R.drop 48) 4312 15 1 4 0 = vR14_48 :=
  Dense.suffix (start := 48) (count := 8) qR14_56 pR14_48

private noncomputable def vR14_40 : Nat :=
  sevenBlock! R 4312 15 1 4 40 8 vR14_48

private theorem pR14_40 :
    Dense.pack ((R.drop 40).take 8) 4312 15 1 4 vR14_48 = vR14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_40 : Dense.pack (R.drop 40) 4312 15 1 4 0 = vR14_40 :=
  Dense.suffix (start := 40) (count := 8) qR14_48 pR14_40

private noncomputable def vR14_32 : Nat :=
  sevenBlock! R 4312 15 1 4 32 8 vR14_40

private theorem pR14_32 :
    Dense.pack ((R.drop 32).take 8) 4312 15 1 4 vR14_40 = vR14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_32 : Dense.pack (R.drop 32) 4312 15 1 4 0 = vR14_32 :=
  Dense.suffix (start := 32) (count := 8) qR14_40 pR14_32

private noncomputable def vR14_24 : Nat :=
  sevenBlock! R 4312 15 1 4 24 8 vR14_32

private theorem pR14_24 :
    Dense.pack ((R.drop 24).take 8) 4312 15 1 4 vR14_32 = vR14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_24 : Dense.pack (R.drop 24) 4312 15 1 4 0 = vR14_24 :=
  Dense.suffix (start := 24) (count := 8) qR14_32 pR14_24

private noncomputable def vR14_16 : Nat :=
  sevenBlock! R 4312 15 1 4 16 8 vR14_24

private theorem pR14_16 :
    Dense.pack ((R.drop 16).take 8) 4312 15 1 4 vR14_24 = vR14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_16 : Dense.pack (R.drop 16) 4312 15 1 4 0 = vR14_16 :=
  Dense.suffix (start := 16) (count := 8) qR14_24 pR14_16

private noncomputable def vR14_8 : Nat :=
  sevenBlock! R 4312 15 1 4 8 8 vR14_16

private theorem pR14_8 :
    Dense.pack ((R.drop 8).take 8) 4312 15 1 4 vR14_16 = vR14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_8 : Dense.pack (R.drop 8) 4312 15 1 4 0 = vR14_8 :=
  Dense.suffix (start := 8) (count := 8) qR14_16 pR14_8

private theorem pR14_0 : Dense.pack (R.take 8) 4312 15 1 4 vR14_8 = vL14_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_0 : Dense.pack R 4312 15 1 4 0 = vL14_0 :=
  Dense.first (count := 8) qR14_8 pR14_0

theorem joinedA14 : Dense.widePack L 4312 15 1 4 0 = Dense.widePack R 4312 15 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL14_0.trans qR14_0.symm

private noncomputable def vL15_168 : Nat :=
  sevenBlock! L 4312 20 1 5 168 5 0

private theorem qL15_168 : Dense.pack (L.drop 168) 4312 20 1 5 0 = vL15_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL15_160 : Nat :=
  sevenBlock! L 4312 20 1 5 160 8 vL15_168

private theorem pL15_160 :
    Dense.pack ((L.drop 160).take 8) 4312 20 1 5 vL15_168 = vL15_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_160 : Dense.pack (L.drop 160) 4312 20 1 5 0 = vL15_160 :=
  Dense.suffix (start := 160) (count := 8) qL15_168 pL15_160

private noncomputable def vL15_152 : Nat :=
  sevenBlock! L 4312 20 1 5 152 8 vL15_160

private theorem pL15_152 :
    Dense.pack ((L.drop 152).take 8) 4312 20 1 5 vL15_160 = vL15_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_152 : Dense.pack (L.drop 152) 4312 20 1 5 0 = vL15_152 :=
  Dense.suffix (start := 152) (count := 8) qL15_160 pL15_152

private noncomputable def vL15_144 : Nat :=
  sevenBlock! L 4312 20 1 5 144 8 vL15_152

private theorem pL15_144 :
    Dense.pack ((L.drop 144).take 8) 4312 20 1 5 vL15_152 = vL15_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_144 : Dense.pack (L.drop 144) 4312 20 1 5 0 = vL15_144 :=
  Dense.suffix (start := 144) (count := 8) qL15_152 pL15_144

private noncomputable def vL15_136 : Nat :=
  sevenBlock! L 4312 20 1 5 136 8 vL15_144

private theorem pL15_136 :
    Dense.pack ((L.drop 136).take 8) 4312 20 1 5 vL15_144 = vL15_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_136 : Dense.pack (L.drop 136) 4312 20 1 5 0 = vL15_136 :=
  Dense.suffix (start := 136) (count := 8) qL15_144 pL15_136

private noncomputable def vL15_128 : Nat :=
  sevenBlock! L 4312 20 1 5 128 8 vL15_136

private theorem pL15_128 :
    Dense.pack ((L.drop 128).take 8) 4312 20 1 5 vL15_136 = vL15_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_128 : Dense.pack (L.drop 128) 4312 20 1 5 0 = vL15_128 :=
  Dense.suffix (start := 128) (count := 8) qL15_136 pL15_128

private noncomputable def vL15_120 : Nat :=
  sevenBlock! L 4312 20 1 5 120 8 vL15_128

private theorem pL15_120 :
    Dense.pack ((L.drop 120).take 8) 4312 20 1 5 vL15_128 = vL15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_120 : Dense.pack (L.drop 120) 4312 20 1 5 0 = vL15_120 :=
  Dense.suffix (start := 120) (count := 8) qL15_128 pL15_120

private noncomputable def vL15_112 : Nat :=
  sevenBlock! L 4312 20 1 5 112 8 vL15_120

private theorem pL15_112 :
    Dense.pack ((L.drop 112).take 8) 4312 20 1 5 vL15_120 = vL15_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_112 : Dense.pack (L.drop 112) 4312 20 1 5 0 = vL15_112 :=
  Dense.suffix (start := 112) (count := 8) qL15_120 pL15_112

private noncomputable def vL15_104 : Nat :=
  sevenBlock! L 4312 20 1 5 104 8 vL15_112

private theorem pL15_104 :
    Dense.pack ((L.drop 104).take 8) 4312 20 1 5 vL15_112 = vL15_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_104 : Dense.pack (L.drop 104) 4312 20 1 5 0 = vL15_104 :=
  Dense.suffix (start := 104) (count := 8) qL15_112 pL15_104

private noncomputable def vL15_96 : Nat :=
  sevenBlock! L 4312 20 1 5 96 8 vL15_104

private theorem pL15_96 :
    Dense.pack ((L.drop 96).take 8) 4312 20 1 5 vL15_104 = vL15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_96 : Dense.pack (L.drop 96) 4312 20 1 5 0 = vL15_96 :=
  Dense.suffix (start := 96) (count := 8) qL15_104 pL15_96

private noncomputable def vL15_88 : Nat :=
  sevenBlock! L 4312 20 1 5 88 8 vL15_96

private theorem pL15_88 :
    Dense.pack ((L.drop 88).take 8) 4312 20 1 5 vL15_96 = vL15_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_88 : Dense.pack (L.drop 88) 4312 20 1 5 0 = vL15_88 :=
  Dense.suffix (start := 88) (count := 8) qL15_96 pL15_88

private noncomputable def vL15_80 : Nat :=
  sevenBlock! L 4312 20 1 5 80 8 vL15_88

private theorem pL15_80 :
    Dense.pack ((L.drop 80).take 8) 4312 20 1 5 vL15_88 = vL15_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_80 : Dense.pack (L.drop 80) 4312 20 1 5 0 = vL15_80 :=
  Dense.suffix (start := 80) (count := 8) qL15_88 pL15_80

private noncomputable def vL15_72 : Nat :=
  sevenBlock! L 4312 20 1 5 72 8 vL15_80

private theorem pL15_72 :
    Dense.pack ((L.drop 72).take 8) 4312 20 1 5 vL15_80 = vL15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_72 : Dense.pack (L.drop 72) 4312 20 1 5 0 = vL15_72 :=
  Dense.suffix (start := 72) (count := 8) qL15_80 pL15_72

private noncomputable def vL15_64 : Nat :=
  sevenBlock! L 4312 20 1 5 64 8 vL15_72

private theorem pL15_64 :
    Dense.pack ((L.drop 64).take 8) 4312 20 1 5 vL15_72 = vL15_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_64 : Dense.pack (L.drop 64) 4312 20 1 5 0 = vL15_64 :=
  Dense.suffix (start := 64) (count := 8) qL15_72 pL15_64

private noncomputable def vL15_56 : Nat :=
  sevenBlock! L 4312 20 1 5 56 8 vL15_64

private theorem pL15_56 :
    Dense.pack ((L.drop 56).take 8) 4312 20 1 5 vL15_64 = vL15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_56 : Dense.pack (L.drop 56) 4312 20 1 5 0 = vL15_56 :=
  Dense.suffix (start := 56) (count := 8) qL15_64 pL15_56

private noncomputable def vL15_48 : Nat :=
  sevenBlock! L 4312 20 1 5 48 8 vL15_56

private theorem pL15_48 :
    Dense.pack ((L.drop 48).take 8) 4312 20 1 5 vL15_56 = vL15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_48 : Dense.pack (L.drop 48) 4312 20 1 5 0 = vL15_48 :=
  Dense.suffix (start := 48) (count := 8) qL15_56 pL15_48

private noncomputable def vL15_40 : Nat :=
  sevenBlock! L 4312 20 1 5 40 8 vL15_48

private theorem pL15_40 :
    Dense.pack ((L.drop 40).take 8) 4312 20 1 5 vL15_48 = vL15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_40 : Dense.pack (L.drop 40) 4312 20 1 5 0 = vL15_40 :=
  Dense.suffix (start := 40) (count := 8) qL15_48 pL15_40

private noncomputable def vL15_32 : Nat :=
  sevenBlock! L 4312 20 1 5 32 8 vL15_40

private theorem pL15_32 :
    Dense.pack ((L.drop 32).take 8) 4312 20 1 5 vL15_40 = vL15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_32 : Dense.pack (L.drop 32) 4312 20 1 5 0 = vL15_32 :=
  Dense.suffix (start := 32) (count := 8) qL15_40 pL15_32

private noncomputable def vL15_24 : Nat :=
  sevenBlock! L 4312 20 1 5 24 8 vL15_32

private theorem pL15_24 :
    Dense.pack ((L.drop 24).take 8) 4312 20 1 5 vL15_32 = vL15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_24 : Dense.pack (L.drop 24) 4312 20 1 5 0 = vL15_24 :=
  Dense.suffix (start := 24) (count := 8) qL15_32 pL15_24

private noncomputable def vL15_16 : Nat :=
  sevenBlock! L 4312 20 1 5 16 8 vL15_24

private theorem pL15_16 :
    Dense.pack ((L.drop 16).take 8) 4312 20 1 5 vL15_24 = vL15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_16 : Dense.pack (L.drop 16) 4312 20 1 5 0 = vL15_16 :=
  Dense.suffix (start := 16) (count := 8) qL15_24 pL15_16

private noncomputable def vL15_8 : Nat :=
  sevenBlock! L 4312 20 1 5 8 8 vL15_16

private theorem pL15_8 :
    Dense.pack ((L.drop 8).take 8) 4312 20 1 5 vL15_16 = vL15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_8 : Dense.pack (L.drop 8) 4312 20 1 5 0 = vL15_8 :=
  Dense.suffix (start := 8) (count := 8) qL15_16 pL15_8

private noncomputable def vL15_0 : Nat :=
  sevenBlock! L 4312 20 1 5 0 8 vL15_8

private theorem pL15_0 : Dense.pack (L.take 8) 4312 20 1 5 vL15_8 = vL15_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_0 : Dense.pack L 4312 20 1 5 0 = vL15_0 :=
  Dense.first (count := 8) qL15_8 pL15_0

private noncomputable def vR15_168 : Nat :=
  sevenBlock! R 4312 20 1 5 168 5 0

private theorem qR15_168 : Dense.pack (R.drop 168) 4312 20 1 5 0 = vR15_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR15_160 : Nat :=
  sevenBlock! R 4312 20 1 5 160 8 vR15_168

private theorem pR15_160 :
    Dense.pack ((R.drop 160).take 8) 4312 20 1 5 vR15_168 = vR15_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_160 : Dense.pack (R.drop 160) 4312 20 1 5 0 = vR15_160 :=
  Dense.suffix (start := 160) (count := 8) qR15_168 pR15_160

private noncomputable def vR15_152 : Nat :=
  sevenBlock! R 4312 20 1 5 152 8 vR15_160

private theorem pR15_152 :
    Dense.pack ((R.drop 152).take 8) 4312 20 1 5 vR15_160 = vR15_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_152 : Dense.pack (R.drop 152) 4312 20 1 5 0 = vR15_152 :=
  Dense.suffix (start := 152) (count := 8) qR15_160 pR15_152

private noncomputable def vR15_144 : Nat :=
  sevenBlock! R 4312 20 1 5 144 8 vR15_152

private theorem pR15_144 :
    Dense.pack ((R.drop 144).take 8) 4312 20 1 5 vR15_152 = vR15_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_144 : Dense.pack (R.drop 144) 4312 20 1 5 0 = vR15_144 :=
  Dense.suffix (start := 144) (count := 8) qR15_152 pR15_144

private noncomputable def vR15_136 : Nat :=
  sevenBlock! R 4312 20 1 5 136 8 vR15_144

private theorem pR15_136 :
    Dense.pack ((R.drop 136).take 8) 4312 20 1 5 vR15_144 = vR15_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_136 : Dense.pack (R.drop 136) 4312 20 1 5 0 = vR15_136 :=
  Dense.suffix (start := 136) (count := 8) qR15_144 pR15_136

private noncomputable def vR15_128 : Nat :=
  sevenBlock! R 4312 20 1 5 128 8 vR15_136

private theorem pR15_128 :
    Dense.pack ((R.drop 128).take 8) 4312 20 1 5 vR15_136 = vR15_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_128 : Dense.pack (R.drop 128) 4312 20 1 5 0 = vR15_128 :=
  Dense.suffix (start := 128) (count := 8) qR15_136 pR15_128

private noncomputable def vR15_120 : Nat :=
  sevenBlock! R 4312 20 1 5 120 8 vR15_128

private theorem pR15_120 :
    Dense.pack ((R.drop 120).take 8) 4312 20 1 5 vR15_128 = vR15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_120 : Dense.pack (R.drop 120) 4312 20 1 5 0 = vR15_120 :=
  Dense.suffix (start := 120) (count := 8) qR15_128 pR15_120

private noncomputable def vR15_112 : Nat :=
  sevenBlock! R 4312 20 1 5 112 8 vR15_120

private theorem pR15_112 :
    Dense.pack ((R.drop 112).take 8) 4312 20 1 5 vR15_120 = vR15_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_112 : Dense.pack (R.drop 112) 4312 20 1 5 0 = vR15_112 :=
  Dense.suffix (start := 112) (count := 8) qR15_120 pR15_112

private noncomputable def vR15_104 : Nat :=
  sevenBlock! R 4312 20 1 5 104 8 vR15_112

private theorem pR15_104 :
    Dense.pack ((R.drop 104).take 8) 4312 20 1 5 vR15_112 = vR15_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_104 : Dense.pack (R.drop 104) 4312 20 1 5 0 = vR15_104 :=
  Dense.suffix (start := 104) (count := 8) qR15_112 pR15_104

private noncomputable def vR15_96 : Nat :=
  sevenBlock! R 4312 20 1 5 96 8 vR15_104

private theorem pR15_96 :
    Dense.pack ((R.drop 96).take 8) 4312 20 1 5 vR15_104 = vR15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_96 : Dense.pack (R.drop 96) 4312 20 1 5 0 = vR15_96 :=
  Dense.suffix (start := 96) (count := 8) qR15_104 pR15_96

private noncomputable def vR15_88 : Nat :=
  sevenBlock! R 4312 20 1 5 88 8 vR15_96

private theorem pR15_88 :
    Dense.pack ((R.drop 88).take 8) 4312 20 1 5 vR15_96 = vR15_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_88 : Dense.pack (R.drop 88) 4312 20 1 5 0 = vR15_88 :=
  Dense.suffix (start := 88) (count := 8) qR15_96 pR15_88

private noncomputable def vR15_80 : Nat :=
  sevenBlock! R 4312 20 1 5 80 8 vR15_88

private theorem pR15_80 :
    Dense.pack ((R.drop 80).take 8) 4312 20 1 5 vR15_88 = vR15_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_80 : Dense.pack (R.drop 80) 4312 20 1 5 0 = vR15_80 :=
  Dense.suffix (start := 80) (count := 8) qR15_88 pR15_80

private noncomputable def vR15_72 : Nat :=
  sevenBlock! R 4312 20 1 5 72 8 vR15_80

private theorem pR15_72 :
    Dense.pack ((R.drop 72).take 8) 4312 20 1 5 vR15_80 = vR15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_72 : Dense.pack (R.drop 72) 4312 20 1 5 0 = vR15_72 :=
  Dense.suffix (start := 72) (count := 8) qR15_80 pR15_72

private noncomputable def vR15_64 : Nat :=
  sevenBlock! R 4312 20 1 5 64 8 vR15_72

private theorem pR15_64 :
    Dense.pack ((R.drop 64).take 8) 4312 20 1 5 vR15_72 = vR15_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_64 : Dense.pack (R.drop 64) 4312 20 1 5 0 = vR15_64 :=
  Dense.suffix (start := 64) (count := 8) qR15_72 pR15_64

private noncomputable def vR15_56 : Nat :=
  sevenBlock! R 4312 20 1 5 56 8 vR15_64

private theorem pR15_56 :
    Dense.pack ((R.drop 56).take 8) 4312 20 1 5 vR15_64 = vR15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_56 : Dense.pack (R.drop 56) 4312 20 1 5 0 = vR15_56 :=
  Dense.suffix (start := 56) (count := 8) qR15_64 pR15_56

private noncomputable def vR15_48 : Nat :=
  sevenBlock! R 4312 20 1 5 48 8 vR15_56

private theorem pR15_48 :
    Dense.pack ((R.drop 48).take 8) 4312 20 1 5 vR15_56 = vR15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_48 : Dense.pack (R.drop 48) 4312 20 1 5 0 = vR15_48 :=
  Dense.suffix (start := 48) (count := 8) qR15_56 pR15_48

private noncomputable def vR15_40 : Nat :=
  sevenBlock! R 4312 20 1 5 40 8 vR15_48

private theorem pR15_40 :
    Dense.pack ((R.drop 40).take 8) 4312 20 1 5 vR15_48 = vR15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_40 : Dense.pack (R.drop 40) 4312 20 1 5 0 = vR15_40 :=
  Dense.suffix (start := 40) (count := 8) qR15_48 pR15_40

private noncomputable def vR15_32 : Nat :=
  sevenBlock! R 4312 20 1 5 32 8 vR15_40

private theorem pR15_32 :
    Dense.pack ((R.drop 32).take 8) 4312 20 1 5 vR15_40 = vR15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_32 : Dense.pack (R.drop 32) 4312 20 1 5 0 = vR15_32 :=
  Dense.suffix (start := 32) (count := 8) qR15_40 pR15_32

private noncomputable def vR15_24 : Nat :=
  sevenBlock! R 4312 20 1 5 24 8 vR15_32

private theorem pR15_24 :
    Dense.pack ((R.drop 24).take 8) 4312 20 1 5 vR15_32 = vR15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_24 : Dense.pack (R.drop 24) 4312 20 1 5 0 = vR15_24 :=
  Dense.suffix (start := 24) (count := 8) qR15_32 pR15_24

private noncomputable def vR15_16 : Nat :=
  sevenBlock! R 4312 20 1 5 16 8 vR15_24

private theorem pR15_16 :
    Dense.pack ((R.drop 16).take 8) 4312 20 1 5 vR15_24 = vR15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_16 : Dense.pack (R.drop 16) 4312 20 1 5 0 = vR15_16 :=
  Dense.suffix (start := 16) (count := 8) qR15_24 pR15_16

private noncomputable def vR15_8 : Nat :=
  sevenBlock! R 4312 20 1 5 8 8 vR15_16

private theorem pR15_8 :
    Dense.pack ((R.drop 8).take 8) 4312 20 1 5 vR15_16 = vR15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_8 : Dense.pack (R.drop 8) 4312 20 1 5 0 = vR15_8 :=
  Dense.suffix (start := 8) (count := 8) qR15_16 pR15_8

private theorem pR15_0 : Dense.pack (R.take 8) 4312 20 1 5 vR15_8 = vL15_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_0 : Dense.pack R 4312 20 1 5 0 = vL15_0 :=
  Dense.first (count := 8) qR15_8 pR15_0

theorem joinedA15 : Dense.widePack L 4312 20 1 5 0 = Dense.widePack R 4312 20 1 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL15_0.trans qR15_0.symm

private noncomputable def vL16_168 : Nat :=
  sevenBlock! L 4312 13 1 6 168 5 0

private theorem qL16_168 : Dense.pack (L.drop 168) 4312 13 1 6 0 = vL16_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL16_160 : Nat :=
  sevenBlock! L 4312 13 1 6 160 8 vL16_168

private theorem pL16_160 :
    Dense.pack ((L.drop 160).take 8) 4312 13 1 6 vL16_168 = vL16_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_160 : Dense.pack (L.drop 160) 4312 13 1 6 0 = vL16_160 :=
  Dense.suffix (start := 160) (count := 8) qL16_168 pL16_160

private noncomputable def vL16_152 : Nat :=
  sevenBlock! L 4312 13 1 6 152 8 vL16_160

private theorem pL16_152 :
    Dense.pack ((L.drop 152).take 8) 4312 13 1 6 vL16_160 = vL16_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_152 : Dense.pack (L.drop 152) 4312 13 1 6 0 = vL16_152 :=
  Dense.suffix (start := 152) (count := 8) qL16_160 pL16_152

private noncomputable def vL16_144 : Nat :=
  sevenBlock! L 4312 13 1 6 144 8 vL16_152

private theorem pL16_144 :
    Dense.pack ((L.drop 144).take 8) 4312 13 1 6 vL16_152 = vL16_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_144 : Dense.pack (L.drop 144) 4312 13 1 6 0 = vL16_144 :=
  Dense.suffix (start := 144) (count := 8) qL16_152 pL16_144

private noncomputable def vL16_136 : Nat :=
  sevenBlock! L 4312 13 1 6 136 8 vL16_144

private theorem pL16_136 :
    Dense.pack ((L.drop 136).take 8) 4312 13 1 6 vL16_144 = vL16_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_136 : Dense.pack (L.drop 136) 4312 13 1 6 0 = vL16_136 :=
  Dense.suffix (start := 136) (count := 8) qL16_144 pL16_136

private noncomputable def vL16_128 : Nat :=
  sevenBlock! L 4312 13 1 6 128 8 vL16_136

private theorem pL16_128 :
    Dense.pack ((L.drop 128).take 8) 4312 13 1 6 vL16_136 = vL16_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_128 : Dense.pack (L.drop 128) 4312 13 1 6 0 = vL16_128 :=
  Dense.suffix (start := 128) (count := 8) qL16_136 pL16_128

private noncomputable def vL16_120 : Nat :=
  sevenBlock! L 4312 13 1 6 120 8 vL16_128

private theorem pL16_120 :
    Dense.pack ((L.drop 120).take 8) 4312 13 1 6 vL16_128 = vL16_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_120 : Dense.pack (L.drop 120) 4312 13 1 6 0 = vL16_120 :=
  Dense.suffix (start := 120) (count := 8) qL16_128 pL16_120

private noncomputable def vL16_112 : Nat :=
  sevenBlock! L 4312 13 1 6 112 8 vL16_120

private theorem pL16_112 :
    Dense.pack ((L.drop 112).take 8) 4312 13 1 6 vL16_120 = vL16_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_112 : Dense.pack (L.drop 112) 4312 13 1 6 0 = vL16_112 :=
  Dense.suffix (start := 112) (count := 8) qL16_120 pL16_112

private noncomputable def vL16_104 : Nat :=
  sevenBlock! L 4312 13 1 6 104 8 vL16_112

private theorem pL16_104 :
    Dense.pack ((L.drop 104).take 8) 4312 13 1 6 vL16_112 = vL16_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_104 : Dense.pack (L.drop 104) 4312 13 1 6 0 = vL16_104 :=
  Dense.suffix (start := 104) (count := 8) qL16_112 pL16_104

private noncomputable def vL16_96 : Nat :=
  sevenBlock! L 4312 13 1 6 96 8 vL16_104

private theorem pL16_96 :
    Dense.pack ((L.drop 96).take 8) 4312 13 1 6 vL16_104 = vL16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_96 : Dense.pack (L.drop 96) 4312 13 1 6 0 = vL16_96 :=
  Dense.suffix (start := 96) (count := 8) qL16_104 pL16_96

private noncomputable def vL16_88 : Nat :=
  sevenBlock! L 4312 13 1 6 88 8 vL16_96

private theorem pL16_88 :
    Dense.pack ((L.drop 88).take 8) 4312 13 1 6 vL16_96 = vL16_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_88 : Dense.pack (L.drop 88) 4312 13 1 6 0 = vL16_88 :=
  Dense.suffix (start := 88) (count := 8) qL16_96 pL16_88

private noncomputable def vL16_80 : Nat :=
  sevenBlock! L 4312 13 1 6 80 8 vL16_88

private theorem pL16_80 :
    Dense.pack ((L.drop 80).take 8) 4312 13 1 6 vL16_88 = vL16_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_80 : Dense.pack (L.drop 80) 4312 13 1 6 0 = vL16_80 :=
  Dense.suffix (start := 80) (count := 8) qL16_88 pL16_80

private noncomputable def vL16_72 : Nat :=
  sevenBlock! L 4312 13 1 6 72 8 vL16_80

private theorem pL16_72 :
    Dense.pack ((L.drop 72).take 8) 4312 13 1 6 vL16_80 = vL16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_72 : Dense.pack (L.drop 72) 4312 13 1 6 0 = vL16_72 :=
  Dense.suffix (start := 72) (count := 8) qL16_80 pL16_72

private noncomputable def vL16_64 : Nat :=
  sevenBlock! L 4312 13 1 6 64 8 vL16_72

private theorem pL16_64 :
    Dense.pack ((L.drop 64).take 8) 4312 13 1 6 vL16_72 = vL16_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_64 : Dense.pack (L.drop 64) 4312 13 1 6 0 = vL16_64 :=
  Dense.suffix (start := 64) (count := 8) qL16_72 pL16_64

private noncomputable def vL16_56 : Nat :=
  sevenBlock! L 4312 13 1 6 56 8 vL16_64

private theorem pL16_56 :
    Dense.pack ((L.drop 56).take 8) 4312 13 1 6 vL16_64 = vL16_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_56 : Dense.pack (L.drop 56) 4312 13 1 6 0 = vL16_56 :=
  Dense.suffix (start := 56) (count := 8) qL16_64 pL16_56

private noncomputable def vL16_48 : Nat :=
  sevenBlock! L 4312 13 1 6 48 8 vL16_56

private theorem pL16_48 :
    Dense.pack ((L.drop 48).take 8) 4312 13 1 6 vL16_56 = vL16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_48 : Dense.pack (L.drop 48) 4312 13 1 6 0 = vL16_48 :=
  Dense.suffix (start := 48) (count := 8) qL16_56 pL16_48

private noncomputable def vL16_40 : Nat :=
  sevenBlock! L 4312 13 1 6 40 8 vL16_48

private theorem pL16_40 :
    Dense.pack ((L.drop 40).take 8) 4312 13 1 6 vL16_48 = vL16_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_40 : Dense.pack (L.drop 40) 4312 13 1 6 0 = vL16_40 :=
  Dense.suffix (start := 40) (count := 8) qL16_48 pL16_40

private noncomputable def vL16_32 : Nat :=
  sevenBlock! L 4312 13 1 6 32 8 vL16_40

private theorem pL16_32 :
    Dense.pack ((L.drop 32).take 8) 4312 13 1 6 vL16_40 = vL16_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_32 : Dense.pack (L.drop 32) 4312 13 1 6 0 = vL16_32 :=
  Dense.suffix (start := 32) (count := 8) qL16_40 pL16_32

private noncomputable def vL16_24 : Nat :=
  sevenBlock! L 4312 13 1 6 24 8 vL16_32

private theorem pL16_24 :
    Dense.pack ((L.drop 24).take 8) 4312 13 1 6 vL16_32 = vL16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_24 : Dense.pack (L.drop 24) 4312 13 1 6 0 = vL16_24 :=
  Dense.suffix (start := 24) (count := 8) qL16_32 pL16_24

private noncomputable def vL16_16 : Nat :=
  sevenBlock! L 4312 13 1 6 16 8 vL16_24

private theorem pL16_16 :
    Dense.pack ((L.drop 16).take 8) 4312 13 1 6 vL16_24 = vL16_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_16 : Dense.pack (L.drop 16) 4312 13 1 6 0 = vL16_16 :=
  Dense.suffix (start := 16) (count := 8) qL16_24 pL16_16

private noncomputable def vL16_8 : Nat :=
  sevenBlock! L 4312 13 1 6 8 8 vL16_16

private theorem pL16_8 :
    Dense.pack ((L.drop 8).take 8) 4312 13 1 6 vL16_16 = vL16_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_8 : Dense.pack (L.drop 8) 4312 13 1 6 0 = vL16_8 :=
  Dense.suffix (start := 8) (count := 8) qL16_16 pL16_8

private noncomputable def vL16_0 : Nat :=
  sevenBlock! L 4312 13 1 6 0 8 vL16_8

private theorem pL16_0 : Dense.pack (L.take 8) 4312 13 1 6 vL16_8 = vL16_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_0 : Dense.pack L 4312 13 1 6 0 = vL16_0 :=
  Dense.first (count := 8) qL16_8 pL16_0

private noncomputable def vR16_168 : Nat :=
  sevenBlock! R 4312 13 1 6 168 5 0

private theorem qR16_168 : Dense.pack (R.drop 168) 4312 13 1 6 0 = vR16_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR16_160 : Nat :=
  sevenBlock! R 4312 13 1 6 160 8 vR16_168

private theorem pR16_160 :
    Dense.pack ((R.drop 160).take 8) 4312 13 1 6 vR16_168 = vR16_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_160 : Dense.pack (R.drop 160) 4312 13 1 6 0 = vR16_160 :=
  Dense.suffix (start := 160) (count := 8) qR16_168 pR16_160

private noncomputable def vR16_152 : Nat :=
  sevenBlock! R 4312 13 1 6 152 8 vR16_160

private theorem pR16_152 :
    Dense.pack ((R.drop 152).take 8) 4312 13 1 6 vR16_160 = vR16_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_152 : Dense.pack (R.drop 152) 4312 13 1 6 0 = vR16_152 :=
  Dense.suffix (start := 152) (count := 8) qR16_160 pR16_152

private noncomputable def vR16_144 : Nat :=
  sevenBlock! R 4312 13 1 6 144 8 vR16_152

private theorem pR16_144 :
    Dense.pack ((R.drop 144).take 8) 4312 13 1 6 vR16_152 = vR16_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_144 : Dense.pack (R.drop 144) 4312 13 1 6 0 = vR16_144 :=
  Dense.suffix (start := 144) (count := 8) qR16_152 pR16_144

private noncomputable def vR16_136 : Nat :=
  sevenBlock! R 4312 13 1 6 136 8 vR16_144

private theorem pR16_136 :
    Dense.pack ((R.drop 136).take 8) 4312 13 1 6 vR16_144 = vR16_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_136 : Dense.pack (R.drop 136) 4312 13 1 6 0 = vR16_136 :=
  Dense.suffix (start := 136) (count := 8) qR16_144 pR16_136

private noncomputable def vR16_128 : Nat :=
  sevenBlock! R 4312 13 1 6 128 8 vR16_136

private theorem pR16_128 :
    Dense.pack ((R.drop 128).take 8) 4312 13 1 6 vR16_136 = vR16_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_128 : Dense.pack (R.drop 128) 4312 13 1 6 0 = vR16_128 :=
  Dense.suffix (start := 128) (count := 8) qR16_136 pR16_128

private noncomputable def vR16_120 : Nat :=
  sevenBlock! R 4312 13 1 6 120 8 vR16_128

private theorem pR16_120 :
    Dense.pack ((R.drop 120).take 8) 4312 13 1 6 vR16_128 = vR16_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_120 : Dense.pack (R.drop 120) 4312 13 1 6 0 = vR16_120 :=
  Dense.suffix (start := 120) (count := 8) qR16_128 pR16_120

private noncomputable def vR16_112 : Nat :=
  sevenBlock! R 4312 13 1 6 112 8 vR16_120

private theorem pR16_112 :
    Dense.pack ((R.drop 112).take 8) 4312 13 1 6 vR16_120 = vR16_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_112 : Dense.pack (R.drop 112) 4312 13 1 6 0 = vR16_112 :=
  Dense.suffix (start := 112) (count := 8) qR16_120 pR16_112

private noncomputable def vR16_104 : Nat :=
  sevenBlock! R 4312 13 1 6 104 8 vR16_112

private theorem pR16_104 :
    Dense.pack ((R.drop 104).take 8) 4312 13 1 6 vR16_112 = vR16_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_104 : Dense.pack (R.drop 104) 4312 13 1 6 0 = vR16_104 :=
  Dense.suffix (start := 104) (count := 8) qR16_112 pR16_104

private noncomputable def vR16_96 : Nat :=
  sevenBlock! R 4312 13 1 6 96 8 vR16_104

private theorem pR16_96 :
    Dense.pack ((R.drop 96).take 8) 4312 13 1 6 vR16_104 = vR16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_96 : Dense.pack (R.drop 96) 4312 13 1 6 0 = vR16_96 :=
  Dense.suffix (start := 96) (count := 8) qR16_104 pR16_96

private noncomputable def vR16_88 : Nat :=
  sevenBlock! R 4312 13 1 6 88 8 vR16_96

private theorem pR16_88 :
    Dense.pack ((R.drop 88).take 8) 4312 13 1 6 vR16_96 = vR16_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_88 : Dense.pack (R.drop 88) 4312 13 1 6 0 = vR16_88 :=
  Dense.suffix (start := 88) (count := 8) qR16_96 pR16_88

private noncomputable def vR16_80 : Nat :=
  sevenBlock! R 4312 13 1 6 80 8 vR16_88

private theorem pR16_80 :
    Dense.pack ((R.drop 80).take 8) 4312 13 1 6 vR16_88 = vR16_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_80 : Dense.pack (R.drop 80) 4312 13 1 6 0 = vR16_80 :=
  Dense.suffix (start := 80) (count := 8) qR16_88 pR16_80

private noncomputable def vR16_72 : Nat :=
  sevenBlock! R 4312 13 1 6 72 8 vR16_80

private theorem pR16_72 :
    Dense.pack ((R.drop 72).take 8) 4312 13 1 6 vR16_80 = vR16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_72 : Dense.pack (R.drop 72) 4312 13 1 6 0 = vR16_72 :=
  Dense.suffix (start := 72) (count := 8) qR16_80 pR16_72

private noncomputable def vR16_64 : Nat :=
  sevenBlock! R 4312 13 1 6 64 8 vR16_72

private theorem pR16_64 :
    Dense.pack ((R.drop 64).take 8) 4312 13 1 6 vR16_72 = vR16_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_64 : Dense.pack (R.drop 64) 4312 13 1 6 0 = vR16_64 :=
  Dense.suffix (start := 64) (count := 8) qR16_72 pR16_64

private noncomputable def vR16_56 : Nat :=
  sevenBlock! R 4312 13 1 6 56 8 vR16_64

private theorem pR16_56 :
    Dense.pack ((R.drop 56).take 8) 4312 13 1 6 vR16_64 = vR16_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_56 : Dense.pack (R.drop 56) 4312 13 1 6 0 = vR16_56 :=
  Dense.suffix (start := 56) (count := 8) qR16_64 pR16_56

private noncomputable def vR16_48 : Nat :=
  sevenBlock! R 4312 13 1 6 48 8 vR16_56

private theorem pR16_48 :
    Dense.pack ((R.drop 48).take 8) 4312 13 1 6 vR16_56 = vR16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_48 : Dense.pack (R.drop 48) 4312 13 1 6 0 = vR16_48 :=
  Dense.suffix (start := 48) (count := 8) qR16_56 pR16_48

private noncomputable def vR16_40 : Nat :=
  sevenBlock! R 4312 13 1 6 40 8 vR16_48

private theorem pR16_40 :
    Dense.pack ((R.drop 40).take 8) 4312 13 1 6 vR16_48 = vR16_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_40 : Dense.pack (R.drop 40) 4312 13 1 6 0 = vR16_40 :=
  Dense.suffix (start := 40) (count := 8) qR16_48 pR16_40

private noncomputable def vR16_32 : Nat :=
  sevenBlock! R 4312 13 1 6 32 8 vR16_40

private theorem pR16_32 :
    Dense.pack ((R.drop 32).take 8) 4312 13 1 6 vR16_40 = vR16_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_32 : Dense.pack (R.drop 32) 4312 13 1 6 0 = vR16_32 :=
  Dense.suffix (start := 32) (count := 8) qR16_40 pR16_32

private noncomputable def vR16_24 : Nat :=
  sevenBlock! R 4312 13 1 6 24 8 vR16_32

private theorem pR16_24 :
    Dense.pack ((R.drop 24).take 8) 4312 13 1 6 vR16_32 = vR16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_24 : Dense.pack (R.drop 24) 4312 13 1 6 0 = vR16_24 :=
  Dense.suffix (start := 24) (count := 8) qR16_32 pR16_24

private noncomputable def vR16_16 : Nat :=
  sevenBlock! R 4312 13 1 6 16 8 vR16_24

private theorem pR16_16 :
    Dense.pack ((R.drop 16).take 8) 4312 13 1 6 vR16_24 = vR16_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_16 : Dense.pack (R.drop 16) 4312 13 1 6 0 = vR16_16 :=
  Dense.suffix (start := 16) (count := 8) qR16_24 pR16_16

private noncomputable def vR16_8 : Nat :=
  sevenBlock! R 4312 13 1 6 8 8 vR16_16

private theorem pR16_8 :
    Dense.pack ((R.drop 8).take 8) 4312 13 1 6 vR16_16 = vR16_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_8 : Dense.pack (R.drop 8) 4312 13 1 6 0 = vR16_8 :=
  Dense.suffix (start := 8) (count := 8) qR16_16 pR16_8

private theorem pR16_0 : Dense.pack (R.take 8) 4312 13 1 6 vR16_8 = vL16_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_0 : Dense.pack R 4312 13 1 6 0 = vL16_0 :=
  Dense.first (count := 8) qR16_8 pR16_0

theorem joinedA16 : Dense.widePack L 4312 13 1 6 0 = Dense.widePack R 4312 13 1 6 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL16_0.trans qR16_0.symm

end Erdos699.Peaks.Eight.P3150Case172
