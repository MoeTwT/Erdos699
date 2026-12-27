module

public import Erdos699.EightOrd0431Poly178AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for the smaller multiplicities of form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.P178
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL10_176 : Nat :=
  sevenBlock! L 10031 29 1 0 176 3 0

private theorem qL10_176 : Dense.pack (L.drop 176) 10031 29 1 0 0 = vL10_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL10_168 : Nat :=
  sevenBlock! L 10031 29 1 0 168 8 vL10_176

private theorem pL10_168 :
    Dense.pack ((L.drop 168).take 8) 10031 29 1 0 vL10_176 = vL10_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_168 : Dense.pack (L.drop 168) 10031 29 1 0 0 = vL10_168 :=
  Dense.suffix (start := 168) (count := 8) qL10_176 pL10_168

private noncomputable def vL10_160 : Nat :=
  sevenBlock! L 10031 29 1 0 160 8 vL10_168

private theorem pL10_160 :
    Dense.pack ((L.drop 160).take 8) 10031 29 1 0 vL10_168 = vL10_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_160 : Dense.pack (L.drop 160) 10031 29 1 0 0 = vL10_160 :=
  Dense.suffix (start := 160) (count := 8) qL10_168 pL10_160

private noncomputable def vL10_152 : Nat :=
  sevenBlock! L 10031 29 1 0 152 8 vL10_160

private theorem pL10_152 :
    Dense.pack ((L.drop 152).take 8) 10031 29 1 0 vL10_160 = vL10_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_152 : Dense.pack (L.drop 152) 10031 29 1 0 0 = vL10_152 :=
  Dense.suffix (start := 152) (count := 8) qL10_160 pL10_152

private noncomputable def vL10_144 : Nat :=
  sevenBlock! L 10031 29 1 0 144 8 vL10_152

private theorem pL10_144 :
    Dense.pack ((L.drop 144).take 8) 10031 29 1 0 vL10_152 = vL10_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_144 : Dense.pack (L.drop 144) 10031 29 1 0 0 = vL10_144 :=
  Dense.suffix (start := 144) (count := 8) qL10_152 pL10_144

private noncomputable def vL10_136 : Nat :=
  sevenBlock! L 10031 29 1 0 136 8 vL10_144

private theorem pL10_136 :
    Dense.pack ((L.drop 136).take 8) 10031 29 1 0 vL10_144 = vL10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_136 : Dense.pack (L.drop 136) 10031 29 1 0 0 = vL10_136 :=
  Dense.suffix (start := 136) (count := 8) qL10_144 pL10_136

private noncomputable def vL10_128 : Nat :=
  sevenBlock! L 10031 29 1 0 128 8 vL10_136

private theorem pL10_128 :
    Dense.pack ((L.drop 128).take 8) 10031 29 1 0 vL10_136 = vL10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_128 : Dense.pack (L.drop 128) 10031 29 1 0 0 = vL10_128 :=
  Dense.suffix (start := 128) (count := 8) qL10_136 pL10_128

private noncomputable def vL10_120 : Nat :=
  sevenBlock! L 10031 29 1 0 120 8 vL10_128

private theorem pL10_120 :
    Dense.pack ((L.drop 120).take 8) 10031 29 1 0 vL10_128 = vL10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_120 : Dense.pack (L.drop 120) 10031 29 1 0 0 = vL10_120 :=
  Dense.suffix (start := 120) (count := 8) qL10_128 pL10_120

private noncomputable def vL10_112 : Nat :=
  sevenBlock! L 10031 29 1 0 112 8 vL10_120

private theorem pL10_112 :
    Dense.pack ((L.drop 112).take 8) 10031 29 1 0 vL10_120 = vL10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_112 : Dense.pack (L.drop 112) 10031 29 1 0 0 = vL10_112 :=
  Dense.suffix (start := 112) (count := 8) qL10_120 pL10_112

private noncomputable def vL10_104 : Nat :=
  sevenBlock! L 10031 29 1 0 104 8 vL10_112

private theorem pL10_104 :
    Dense.pack ((L.drop 104).take 8) 10031 29 1 0 vL10_112 = vL10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_104 : Dense.pack (L.drop 104) 10031 29 1 0 0 = vL10_104 :=
  Dense.suffix (start := 104) (count := 8) qL10_112 pL10_104

private noncomputable def vL10_96 : Nat :=
  sevenBlock! L 10031 29 1 0 96 8 vL10_104

private theorem pL10_96 :
    Dense.pack ((L.drop 96).take 8) 10031 29 1 0 vL10_104 = vL10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_96 : Dense.pack (L.drop 96) 10031 29 1 0 0 = vL10_96 :=
  Dense.suffix (start := 96) (count := 8) qL10_104 pL10_96

private noncomputable def vL10_88 : Nat :=
  sevenBlock! L 10031 29 1 0 88 8 vL10_96

private theorem pL10_88 :
    Dense.pack ((L.drop 88).take 8) 10031 29 1 0 vL10_96 = vL10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_88 : Dense.pack (L.drop 88) 10031 29 1 0 0 = vL10_88 :=
  Dense.suffix (start := 88) (count := 8) qL10_96 pL10_88

private noncomputable def vL10_80 : Nat :=
  sevenBlock! L 10031 29 1 0 80 8 vL10_88

private theorem pL10_80 :
    Dense.pack ((L.drop 80).take 8) 10031 29 1 0 vL10_88 = vL10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_80 : Dense.pack (L.drop 80) 10031 29 1 0 0 = vL10_80 :=
  Dense.suffix (start := 80) (count := 8) qL10_88 pL10_80

private noncomputable def vL10_72 : Nat :=
  sevenBlock! L 10031 29 1 0 72 8 vL10_80

private theorem pL10_72 :
    Dense.pack ((L.drop 72).take 8) 10031 29 1 0 vL10_80 = vL10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_72 : Dense.pack (L.drop 72) 10031 29 1 0 0 = vL10_72 :=
  Dense.suffix (start := 72) (count := 8) qL10_80 pL10_72

private noncomputable def vL10_64 : Nat :=
  sevenBlock! L 10031 29 1 0 64 8 vL10_72

private theorem pL10_64 :
    Dense.pack ((L.drop 64).take 8) 10031 29 1 0 vL10_72 = vL10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_64 : Dense.pack (L.drop 64) 10031 29 1 0 0 = vL10_64 :=
  Dense.suffix (start := 64) (count := 8) qL10_72 pL10_64

private noncomputable def vL10_56 : Nat :=
  sevenBlock! L 10031 29 1 0 56 8 vL10_64

private theorem pL10_56 :
    Dense.pack ((L.drop 56).take 8) 10031 29 1 0 vL10_64 = vL10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_56 : Dense.pack (L.drop 56) 10031 29 1 0 0 = vL10_56 :=
  Dense.suffix (start := 56) (count := 8) qL10_64 pL10_56

private noncomputable def vL10_48 : Nat :=
  sevenBlock! L 10031 29 1 0 48 8 vL10_56

private theorem pL10_48 :
    Dense.pack ((L.drop 48).take 8) 10031 29 1 0 vL10_56 = vL10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_48 : Dense.pack (L.drop 48) 10031 29 1 0 0 = vL10_48 :=
  Dense.suffix (start := 48) (count := 8) qL10_56 pL10_48

private noncomputable def vL10_40 : Nat :=
  sevenBlock! L 10031 29 1 0 40 8 vL10_48

private theorem pL10_40 :
    Dense.pack ((L.drop 40).take 8) 10031 29 1 0 vL10_48 = vL10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_40 : Dense.pack (L.drop 40) 10031 29 1 0 0 = vL10_40 :=
  Dense.suffix (start := 40) (count := 8) qL10_48 pL10_40

private noncomputable def vL10_32 : Nat :=
  sevenBlock! L 10031 29 1 0 32 8 vL10_40

private theorem pL10_32 :
    Dense.pack ((L.drop 32).take 8) 10031 29 1 0 vL10_40 = vL10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_32 : Dense.pack (L.drop 32) 10031 29 1 0 0 = vL10_32 :=
  Dense.suffix (start := 32) (count := 8) qL10_40 pL10_32

private noncomputable def vL10_24 : Nat :=
  sevenBlock! L 10031 29 1 0 24 8 vL10_32

private theorem pL10_24 :
    Dense.pack ((L.drop 24).take 8) 10031 29 1 0 vL10_32 = vL10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_24 : Dense.pack (L.drop 24) 10031 29 1 0 0 = vL10_24 :=
  Dense.suffix (start := 24) (count := 8) qL10_32 pL10_24

private noncomputable def vL10_16 : Nat :=
  sevenBlock! L 10031 29 1 0 16 8 vL10_24

private theorem pL10_16 :
    Dense.pack ((L.drop 16).take 8) 10031 29 1 0 vL10_24 = vL10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_16 : Dense.pack (L.drop 16) 10031 29 1 0 0 = vL10_16 :=
  Dense.suffix (start := 16) (count := 8) qL10_24 pL10_16

private noncomputable def vL10_8 : Nat :=
  sevenBlock! L 10031 29 1 0 8 8 vL10_16

private theorem pL10_8 :
    Dense.pack ((L.drop 8).take 8) 10031 29 1 0 vL10_16 = vL10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_8 : Dense.pack (L.drop 8) 10031 29 1 0 0 = vL10_8 :=
  Dense.suffix (start := 8) (count := 8) qL10_16 pL10_8

private noncomputable def result10 : Nat :=
  sevenBlock! L 10031 29 1 0 0 8 vL10_8

private theorem pL10_0 :
    Dense.pack (L.take 8) 10031 29 1 0 vL10_8 = result10 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_0 : Dense.pack L 10031 29 1 0 0 = result10 :=
  Dense.first (count := 8) qL10_8 pL10_0

private noncomputable def vR10_176 : Nat :=
  sevenBlock! R 10031 29 1 0 176 3 0

private theorem qR10_176 : Dense.pack (R.drop 176) 10031 29 1 0 0 = vR10_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR10_168 : Nat :=
  sevenBlock! R 10031 29 1 0 168 8 vR10_176

private theorem pR10_168 :
    Dense.pack ((R.drop 168).take 8) 10031 29 1 0 vR10_176 = vR10_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_168 : Dense.pack (R.drop 168) 10031 29 1 0 0 = vR10_168 :=
  Dense.suffix (start := 168) (count := 8) qR10_176 pR10_168

private noncomputable def vR10_160 : Nat :=
  sevenBlock! R 10031 29 1 0 160 8 vR10_168

private theorem pR10_160 :
    Dense.pack ((R.drop 160).take 8) 10031 29 1 0 vR10_168 = vR10_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_160 : Dense.pack (R.drop 160) 10031 29 1 0 0 = vR10_160 :=
  Dense.suffix (start := 160) (count := 8) qR10_168 pR10_160

private noncomputable def vR10_152 : Nat :=
  sevenBlock! R 10031 29 1 0 152 8 vR10_160

private theorem pR10_152 :
    Dense.pack ((R.drop 152).take 8) 10031 29 1 0 vR10_160 = vR10_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_152 : Dense.pack (R.drop 152) 10031 29 1 0 0 = vR10_152 :=
  Dense.suffix (start := 152) (count := 8) qR10_160 pR10_152

private noncomputable def vR10_144 : Nat :=
  sevenBlock! R 10031 29 1 0 144 8 vR10_152

private theorem pR10_144 :
    Dense.pack ((R.drop 144).take 8) 10031 29 1 0 vR10_152 = vR10_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_144 : Dense.pack (R.drop 144) 10031 29 1 0 0 = vR10_144 :=
  Dense.suffix (start := 144) (count := 8) qR10_152 pR10_144

private noncomputable def vR10_136 : Nat :=
  sevenBlock! R 10031 29 1 0 136 8 vR10_144

private theorem pR10_136 :
    Dense.pack ((R.drop 136).take 8) 10031 29 1 0 vR10_144 = vR10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_136 : Dense.pack (R.drop 136) 10031 29 1 0 0 = vR10_136 :=
  Dense.suffix (start := 136) (count := 8) qR10_144 pR10_136

private noncomputable def vR10_128 : Nat :=
  sevenBlock! R 10031 29 1 0 128 8 vR10_136

private theorem pR10_128 :
    Dense.pack ((R.drop 128).take 8) 10031 29 1 0 vR10_136 = vR10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_128 : Dense.pack (R.drop 128) 10031 29 1 0 0 = vR10_128 :=
  Dense.suffix (start := 128) (count := 8) qR10_136 pR10_128

private noncomputable def vR10_120 : Nat :=
  sevenBlock! R 10031 29 1 0 120 8 vR10_128

private theorem pR10_120 :
    Dense.pack ((R.drop 120).take 8) 10031 29 1 0 vR10_128 = vR10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_120 : Dense.pack (R.drop 120) 10031 29 1 0 0 = vR10_120 :=
  Dense.suffix (start := 120) (count := 8) qR10_128 pR10_120

private noncomputable def vR10_112 : Nat :=
  sevenBlock! R 10031 29 1 0 112 8 vR10_120

private theorem pR10_112 :
    Dense.pack ((R.drop 112).take 8) 10031 29 1 0 vR10_120 = vR10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_112 : Dense.pack (R.drop 112) 10031 29 1 0 0 = vR10_112 :=
  Dense.suffix (start := 112) (count := 8) qR10_120 pR10_112

private noncomputable def vR10_104 : Nat :=
  sevenBlock! R 10031 29 1 0 104 8 vR10_112

private theorem pR10_104 :
    Dense.pack ((R.drop 104).take 8) 10031 29 1 0 vR10_112 = vR10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_104 : Dense.pack (R.drop 104) 10031 29 1 0 0 = vR10_104 :=
  Dense.suffix (start := 104) (count := 8) qR10_112 pR10_104

private noncomputable def vR10_96 : Nat :=
  sevenBlock! R 10031 29 1 0 96 8 vR10_104

private theorem pR10_96 :
    Dense.pack ((R.drop 96).take 8) 10031 29 1 0 vR10_104 = vR10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_96 : Dense.pack (R.drop 96) 10031 29 1 0 0 = vR10_96 :=
  Dense.suffix (start := 96) (count := 8) qR10_104 pR10_96

private noncomputable def vR10_88 : Nat :=
  sevenBlock! R 10031 29 1 0 88 8 vR10_96

private theorem pR10_88 :
    Dense.pack ((R.drop 88).take 8) 10031 29 1 0 vR10_96 = vR10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_88 : Dense.pack (R.drop 88) 10031 29 1 0 0 = vR10_88 :=
  Dense.suffix (start := 88) (count := 8) qR10_96 pR10_88

private noncomputable def vR10_80 : Nat :=
  sevenBlock! R 10031 29 1 0 80 8 vR10_88

private theorem pR10_80 :
    Dense.pack ((R.drop 80).take 8) 10031 29 1 0 vR10_88 = vR10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_80 : Dense.pack (R.drop 80) 10031 29 1 0 0 = vR10_80 :=
  Dense.suffix (start := 80) (count := 8) qR10_88 pR10_80

private noncomputable def vR10_72 : Nat :=
  sevenBlock! R 10031 29 1 0 72 8 vR10_80

private theorem pR10_72 :
    Dense.pack ((R.drop 72).take 8) 10031 29 1 0 vR10_80 = vR10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_72 : Dense.pack (R.drop 72) 10031 29 1 0 0 = vR10_72 :=
  Dense.suffix (start := 72) (count := 8) qR10_80 pR10_72

private noncomputable def vR10_64 : Nat :=
  sevenBlock! R 10031 29 1 0 64 8 vR10_72

private theorem pR10_64 :
    Dense.pack ((R.drop 64).take 8) 10031 29 1 0 vR10_72 = vR10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_64 : Dense.pack (R.drop 64) 10031 29 1 0 0 = vR10_64 :=
  Dense.suffix (start := 64) (count := 8) qR10_72 pR10_64

private noncomputable def vR10_56 : Nat :=
  sevenBlock! R 10031 29 1 0 56 8 vR10_64

private theorem pR10_56 :
    Dense.pack ((R.drop 56).take 8) 10031 29 1 0 vR10_64 = vR10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_56 : Dense.pack (R.drop 56) 10031 29 1 0 0 = vR10_56 :=
  Dense.suffix (start := 56) (count := 8) qR10_64 pR10_56

private noncomputable def vR10_48 : Nat :=
  sevenBlock! R 10031 29 1 0 48 8 vR10_56

private theorem pR10_48 :
    Dense.pack ((R.drop 48).take 8) 10031 29 1 0 vR10_56 = vR10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_48 : Dense.pack (R.drop 48) 10031 29 1 0 0 = vR10_48 :=
  Dense.suffix (start := 48) (count := 8) qR10_56 pR10_48

private noncomputable def vR10_40 : Nat :=
  sevenBlock! R 10031 29 1 0 40 8 vR10_48

private theorem pR10_40 :
    Dense.pack ((R.drop 40).take 8) 10031 29 1 0 vR10_48 = vR10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_40 : Dense.pack (R.drop 40) 10031 29 1 0 0 = vR10_40 :=
  Dense.suffix (start := 40) (count := 8) qR10_48 pR10_40

private noncomputable def vR10_32 : Nat :=
  sevenBlock! R 10031 29 1 0 32 8 vR10_40

private theorem pR10_32 :
    Dense.pack ((R.drop 32).take 8) 10031 29 1 0 vR10_40 = vR10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_32 : Dense.pack (R.drop 32) 10031 29 1 0 0 = vR10_32 :=
  Dense.suffix (start := 32) (count := 8) qR10_40 pR10_32

private noncomputable def vR10_24 : Nat :=
  sevenBlock! R 10031 29 1 0 24 8 vR10_32

private theorem pR10_24 :
    Dense.pack ((R.drop 24).take 8) 10031 29 1 0 vR10_32 = vR10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_24 : Dense.pack (R.drop 24) 10031 29 1 0 0 = vR10_24 :=
  Dense.suffix (start := 24) (count := 8) qR10_32 pR10_24

private noncomputable def vR10_16 : Nat :=
  sevenBlock! R 10031 29 1 0 16 8 vR10_24

private theorem pR10_16 :
    Dense.pack ((R.drop 16).take 8) 10031 29 1 0 vR10_24 = vR10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_16 : Dense.pack (R.drop 16) 10031 29 1 0 0 = vR10_16 :=
  Dense.suffix (start := 16) (count := 8) qR10_24 pR10_16

private noncomputable def vR10_8 : Nat :=
  sevenBlock! R 10031 29 1 0 8 8 vR10_16

private theorem pR10_8 :
    Dense.pack ((R.drop 8).take 8) 10031 29 1 0 vR10_16 = vR10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_8 : Dense.pack (R.drop 8) 10031 29 1 0 0 = vR10_8 :=
  Dense.suffix (start := 8) (count := 8) qR10_16 pR10_8

private theorem pR10_0 :
    Dense.pack (R.take 8) 10031 29 1 0 vR10_8 = result10 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_0 : Dense.pack R 10031 29 1 0 0 = result10 :=
  Dense.first (count := 8) qR10_8 pR10_0

theorem lightA10 : Dense.widePack L 10031 29 1 0 0 = Dense.widePack R 10031 29 1 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL10_0,qR10_0]

private noncomputable def vL12_168 : Nat :=
  sevenBlock! L 10031 10 1 2 168 11 0

private theorem qL12_168 : Dense.pack (L.drop 168) 10031 10 1 2 0 = vL12_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL12_156 : Nat :=
  sevenBlock! L 10031 10 1 2 156 12 vL12_168

private theorem pL12_156 :
    Dense.pack ((L.drop 156).take 12) 10031 10 1 2 vL12_168 = vL12_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_156 : Dense.pack (L.drop 156) 10031 10 1 2 0 = vL12_156 :=
  Dense.suffix (start := 156) (count := 12) qL12_168 pL12_156

private noncomputable def vL12_144 : Nat :=
  sevenBlock! L 10031 10 1 2 144 12 vL12_156

private theorem pL12_144 :
    Dense.pack ((L.drop 144).take 12) 10031 10 1 2 vL12_156 = vL12_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_144 : Dense.pack (L.drop 144) 10031 10 1 2 0 = vL12_144 :=
  Dense.suffix (start := 144) (count := 12) qL12_156 pL12_144

private noncomputable def vL12_132 : Nat :=
  sevenBlock! L 10031 10 1 2 132 12 vL12_144

private theorem pL12_132 :
    Dense.pack ((L.drop 132).take 12) 10031 10 1 2 vL12_144 = vL12_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_132 : Dense.pack (L.drop 132) 10031 10 1 2 0 = vL12_132 :=
  Dense.suffix (start := 132) (count := 12) qL12_144 pL12_132

private noncomputable def vL12_120 : Nat :=
  sevenBlock! L 10031 10 1 2 120 12 vL12_132

private theorem pL12_120 :
    Dense.pack ((L.drop 120).take 12) 10031 10 1 2 vL12_132 = vL12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_120 : Dense.pack (L.drop 120) 10031 10 1 2 0 = vL12_120 :=
  Dense.suffix (start := 120) (count := 12) qL12_132 pL12_120

private noncomputable def vL12_108 : Nat :=
  sevenBlock! L 10031 10 1 2 108 12 vL12_120

private theorem pL12_108 :
    Dense.pack ((L.drop 108).take 12) 10031 10 1 2 vL12_120 = vL12_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_108 : Dense.pack (L.drop 108) 10031 10 1 2 0 = vL12_108 :=
  Dense.suffix (start := 108) (count := 12) qL12_120 pL12_108

private noncomputable def vL12_96 : Nat :=
  sevenBlock! L 10031 10 1 2 96 12 vL12_108

private theorem pL12_96 :
    Dense.pack ((L.drop 96).take 12) 10031 10 1 2 vL12_108 = vL12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_96 : Dense.pack (L.drop 96) 10031 10 1 2 0 = vL12_96 :=
  Dense.suffix (start := 96) (count := 12) qL12_108 pL12_96

private noncomputable def vL12_84 : Nat :=
  sevenBlock! L 10031 10 1 2 84 12 vL12_96

private theorem pL12_84 :
    Dense.pack ((L.drop 84).take 12) 10031 10 1 2 vL12_96 = vL12_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_84 : Dense.pack (L.drop 84) 10031 10 1 2 0 = vL12_84 :=
  Dense.suffix (start := 84) (count := 12) qL12_96 pL12_84

private noncomputable def vL12_72 : Nat :=
  sevenBlock! L 10031 10 1 2 72 12 vL12_84

private theorem pL12_72 :
    Dense.pack ((L.drop 72).take 12) 10031 10 1 2 vL12_84 = vL12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_72 : Dense.pack (L.drop 72) 10031 10 1 2 0 = vL12_72 :=
  Dense.suffix (start := 72) (count := 12) qL12_84 pL12_72

private noncomputable def vL12_60 : Nat :=
  sevenBlock! L 10031 10 1 2 60 12 vL12_72

private theorem pL12_60 :
    Dense.pack ((L.drop 60).take 12) 10031 10 1 2 vL12_72 = vL12_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_60 : Dense.pack (L.drop 60) 10031 10 1 2 0 = vL12_60 :=
  Dense.suffix (start := 60) (count := 12) qL12_72 pL12_60

private noncomputable def vL12_48 : Nat :=
  sevenBlock! L 10031 10 1 2 48 12 vL12_60

private theorem pL12_48 :
    Dense.pack ((L.drop 48).take 12) 10031 10 1 2 vL12_60 = vL12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_48 : Dense.pack (L.drop 48) 10031 10 1 2 0 = vL12_48 :=
  Dense.suffix (start := 48) (count := 12) qL12_60 pL12_48

private noncomputable def vL12_36 : Nat :=
  sevenBlock! L 10031 10 1 2 36 12 vL12_48

private theorem pL12_36 :
    Dense.pack ((L.drop 36).take 12) 10031 10 1 2 vL12_48 = vL12_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_36 : Dense.pack (L.drop 36) 10031 10 1 2 0 = vL12_36 :=
  Dense.suffix (start := 36) (count := 12) qL12_48 pL12_36

private noncomputable def vL12_24 : Nat :=
  sevenBlock! L 10031 10 1 2 24 12 vL12_36

private theorem pL12_24 :
    Dense.pack ((L.drop 24).take 12) 10031 10 1 2 vL12_36 = vL12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_24 : Dense.pack (L.drop 24) 10031 10 1 2 0 = vL12_24 :=
  Dense.suffix (start := 24) (count := 12) qL12_36 pL12_24

private noncomputable def vL12_12 : Nat :=
  sevenBlock! L 10031 10 1 2 12 12 vL12_24

private theorem pL12_12 :
    Dense.pack ((L.drop 12).take 12) 10031 10 1 2 vL12_24 = vL12_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_12 : Dense.pack (L.drop 12) 10031 10 1 2 0 = vL12_12 :=
  Dense.suffix (start := 12) (count := 12) qL12_24 pL12_12

private noncomputable def result12 : Nat :=
  sevenBlock! L 10031 10 1 2 0 12 vL12_12

private theorem pL12_0 :
    Dense.pack (L.take 12) 10031 10 1 2 vL12_12 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_0 : Dense.pack L 10031 10 1 2 0 = result12 :=
  Dense.first (count := 12) qL12_12 pL12_0

private noncomputable def vR12_168 : Nat :=
  sevenBlock! R 10031 10 1 2 168 11 0

private theorem qR12_168 : Dense.pack (R.drop 168) 10031 10 1 2 0 = vR12_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR12_156 : Nat :=
  sevenBlock! R 10031 10 1 2 156 12 vR12_168

private theorem pR12_156 :
    Dense.pack ((R.drop 156).take 12) 10031 10 1 2 vR12_168 = vR12_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_156 : Dense.pack (R.drop 156) 10031 10 1 2 0 = vR12_156 :=
  Dense.suffix (start := 156) (count := 12) qR12_168 pR12_156

private noncomputable def vR12_144 : Nat :=
  sevenBlock! R 10031 10 1 2 144 12 vR12_156

private theorem pR12_144 :
    Dense.pack ((R.drop 144).take 12) 10031 10 1 2 vR12_156 = vR12_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_144 : Dense.pack (R.drop 144) 10031 10 1 2 0 = vR12_144 :=
  Dense.suffix (start := 144) (count := 12) qR12_156 pR12_144

private noncomputable def vR12_132 : Nat :=
  sevenBlock! R 10031 10 1 2 132 12 vR12_144

private theorem pR12_132 :
    Dense.pack ((R.drop 132).take 12) 10031 10 1 2 vR12_144 = vR12_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_132 : Dense.pack (R.drop 132) 10031 10 1 2 0 = vR12_132 :=
  Dense.suffix (start := 132) (count := 12) qR12_144 pR12_132

private noncomputable def vR12_120 : Nat :=
  sevenBlock! R 10031 10 1 2 120 12 vR12_132

private theorem pR12_120 :
    Dense.pack ((R.drop 120).take 12) 10031 10 1 2 vR12_132 = vR12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_120 : Dense.pack (R.drop 120) 10031 10 1 2 0 = vR12_120 :=
  Dense.suffix (start := 120) (count := 12) qR12_132 pR12_120

private noncomputable def vR12_108 : Nat :=
  sevenBlock! R 10031 10 1 2 108 12 vR12_120

private theorem pR12_108 :
    Dense.pack ((R.drop 108).take 12) 10031 10 1 2 vR12_120 = vR12_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_108 : Dense.pack (R.drop 108) 10031 10 1 2 0 = vR12_108 :=
  Dense.suffix (start := 108) (count := 12) qR12_120 pR12_108

private noncomputable def vR12_96 : Nat :=
  sevenBlock! R 10031 10 1 2 96 12 vR12_108

private theorem pR12_96 :
    Dense.pack ((R.drop 96).take 12) 10031 10 1 2 vR12_108 = vR12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_96 : Dense.pack (R.drop 96) 10031 10 1 2 0 = vR12_96 :=
  Dense.suffix (start := 96) (count := 12) qR12_108 pR12_96

private noncomputable def vR12_84 : Nat :=
  sevenBlock! R 10031 10 1 2 84 12 vR12_96

private theorem pR12_84 :
    Dense.pack ((R.drop 84).take 12) 10031 10 1 2 vR12_96 = vR12_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_84 : Dense.pack (R.drop 84) 10031 10 1 2 0 = vR12_84 :=
  Dense.suffix (start := 84) (count := 12) qR12_96 pR12_84

private noncomputable def vR12_72 : Nat :=
  sevenBlock! R 10031 10 1 2 72 12 vR12_84

private theorem pR12_72 :
    Dense.pack ((R.drop 72).take 12) 10031 10 1 2 vR12_84 = vR12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_72 : Dense.pack (R.drop 72) 10031 10 1 2 0 = vR12_72 :=
  Dense.suffix (start := 72) (count := 12) qR12_84 pR12_72

private noncomputable def vR12_60 : Nat :=
  sevenBlock! R 10031 10 1 2 60 12 vR12_72

private theorem pR12_60 :
    Dense.pack ((R.drop 60).take 12) 10031 10 1 2 vR12_72 = vR12_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_60 : Dense.pack (R.drop 60) 10031 10 1 2 0 = vR12_60 :=
  Dense.suffix (start := 60) (count := 12) qR12_72 pR12_60

private noncomputable def vR12_48 : Nat :=
  sevenBlock! R 10031 10 1 2 48 12 vR12_60

private theorem pR12_48 :
    Dense.pack ((R.drop 48).take 12) 10031 10 1 2 vR12_60 = vR12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_48 : Dense.pack (R.drop 48) 10031 10 1 2 0 = vR12_48 :=
  Dense.suffix (start := 48) (count := 12) qR12_60 pR12_48

private noncomputable def vR12_36 : Nat :=
  sevenBlock! R 10031 10 1 2 36 12 vR12_48

private theorem pR12_36 :
    Dense.pack ((R.drop 36).take 12) 10031 10 1 2 vR12_48 = vR12_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_36 : Dense.pack (R.drop 36) 10031 10 1 2 0 = vR12_36 :=
  Dense.suffix (start := 36) (count := 12) qR12_48 pR12_36

private noncomputable def vR12_24 : Nat :=
  sevenBlock! R 10031 10 1 2 24 12 vR12_36

private theorem pR12_24 :
    Dense.pack ((R.drop 24).take 12) 10031 10 1 2 vR12_36 = vR12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_24 : Dense.pack (R.drop 24) 10031 10 1 2 0 = vR12_24 :=
  Dense.suffix (start := 24) (count := 12) qR12_36 pR12_24

private noncomputable def vR12_12 : Nat :=
  sevenBlock! R 10031 10 1 2 12 12 vR12_24

private theorem pR12_12 :
    Dense.pack ((R.drop 12).take 12) 10031 10 1 2 vR12_24 = vR12_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_12 : Dense.pack (R.drop 12) 10031 10 1 2 0 = vR12_12 :=
  Dense.suffix (start := 12) (count := 12) qR12_24 pR12_12

private theorem pR12_0 :
    Dense.pack (R.take 12) 10031 10 1 2 vR12_12 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_0 : Dense.pack R 10031 10 1 2 0 = result12 :=
  Dense.first (count := 12) qR12_12 pR12_0

theorem lightA12 : Dense.widePack L 10031 10 1 2 0 = Dense.widePack R 10031 10 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL12_0,qR12_0]

private noncomputable def vL13_168 : Nat :=
  sevenBlock! L 10031 17 1 3 168 11 0

private theorem qL13_168 : Dense.pack (L.drop 168) 10031 17 1 3 0 = vL13_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL13_156 : Nat :=
  sevenBlock! L 10031 17 1 3 156 12 vL13_168

private theorem pL13_156 :
    Dense.pack ((L.drop 156).take 12) 10031 17 1 3 vL13_168 = vL13_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_156 : Dense.pack (L.drop 156) 10031 17 1 3 0 = vL13_156 :=
  Dense.suffix (start := 156) (count := 12) qL13_168 pL13_156

private noncomputable def vL13_144 : Nat :=
  sevenBlock! L 10031 17 1 3 144 12 vL13_156

private theorem pL13_144 :
    Dense.pack ((L.drop 144).take 12) 10031 17 1 3 vL13_156 = vL13_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_144 : Dense.pack (L.drop 144) 10031 17 1 3 0 = vL13_144 :=
  Dense.suffix (start := 144) (count := 12) qL13_156 pL13_144

private noncomputable def vL13_132 : Nat :=
  sevenBlock! L 10031 17 1 3 132 12 vL13_144

private theorem pL13_132 :
    Dense.pack ((L.drop 132).take 12) 10031 17 1 3 vL13_144 = vL13_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_132 : Dense.pack (L.drop 132) 10031 17 1 3 0 = vL13_132 :=
  Dense.suffix (start := 132) (count := 12) qL13_144 pL13_132

private noncomputable def vL13_120 : Nat :=
  sevenBlock! L 10031 17 1 3 120 12 vL13_132

private theorem pL13_120 :
    Dense.pack ((L.drop 120).take 12) 10031 17 1 3 vL13_132 = vL13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_120 : Dense.pack (L.drop 120) 10031 17 1 3 0 = vL13_120 :=
  Dense.suffix (start := 120) (count := 12) qL13_132 pL13_120

private noncomputable def vL13_108 : Nat :=
  sevenBlock! L 10031 17 1 3 108 12 vL13_120

private theorem pL13_108 :
    Dense.pack ((L.drop 108).take 12) 10031 17 1 3 vL13_120 = vL13_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_108 : Dense.pack (L.drop 108) 10031 17 1 3 0 = vL13_108 :=
  Dense.suffix (start := 108) (count := 12) qL13_120 pL13_108

private noncomputable def vL13_96 : Nat :=
  sevenBlock! L 10031 17 1 3 96 12 vL13_108

private theorem pL13_96 :
    Dense.pack ((L.drop 96).take 12) 10031 17 1 3 vL13_108 = vL13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_96 : Dense.pack (L.drop 96) 10031 17 1 3 0 = vL13_96 :=
  Dense.suffix (start := 96) (count := 12) qL13_108 pL13_96

private noncomputable def vL13_84 : Nat :=
  sevenBlock! L 10031 17 1 3 84 12 vL13_96

private theorem pL13_84 :
    Dense.pack ((L.drop 84).take 12) 10031 17 1 3 vL13_96 = vL13_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_84 : Dense.pack (L.drop 84) 10031 17 1 3 0 = vL13_84 :=
  Dense.suffix (start := 84) (count := 12) qL13_96 pL13_84

private noncomputable def vL13_72 : Nat :=
  sevenBlock! L 10031 17 1 3 72 12 vL13_84

private theorem pL13_72 :
    Dense.pack ((L.drop 72).take 12) 10031 17 1 3 vL13_84 = vL13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_72 : Dense.pack (L.drop 72) 10031 17 1 3 0 = vL13_72 :=
  Dense.suffix (start := 72) (count := 12) qL13_84 pL13_72

private noncomputable def vL13_60 : Nat :=
  sevenBlock! L 10031 17 1 3 60 12 vL13_72

private theorem pL13_60 :
    Dense.pack ((L.drop 60).take 12) 10031 17 1 3 vL13_72 = vL13_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_60 : Dense.pack (L.drop 60) 10031 17 1 3 0 = vL13_60 :=
  Dense.suffix (start := 60) (count := 12) qL13_72 pL13_60

private noncomputable def vL13_48 : Nat :=
  sevenBlock! L 10031 17 1 3 48 12 vL13_60

private theorem pL13_48 :
    Dense.pack ((L.drop 48).take 12) 10031 17 1 3 vL13_60 = vL13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_48 : Dense.pack (L.drop 48) 10031 17 1 3 0 = vL13_48 :=
  Dense.suffix (start := 48) (count := 12) qL13_60 pL13_48

private noncomputable def vL13_36 : Nat :=
  sevenBlock! L 10031 17 1 3 36 12 vL13_48

private theorem pL13_36 :
    Dense.pack ((L.drop 36).take 12) 10031 17 1 3 vL13_48 = vL13_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_36 : Dense.pack (L.drop 36) 10031 17 1 3 0 = vL13_36 :=
  Dense.suffix (start := 36) (count := 12) qL13_48 pL13_36

private noncomputable def vL13_24 : Nat :=
  sevenBlock! L 10031 17 1 3 24 12 vL13_36

private theorem pL13_24 :
    Dense.pack ((L.drop 24).take 12) 10031 17 1 3 vL13_36 = vL13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_24 : Dense.pack (L.drop 24) 10031 17 1 3 0 = vL13_24 :=
  Dense.suffix (start := 24) (count := 12) qL13_36 pL13_24

private noncomputable def vL13_12 : Nat :=
  sevenBlock! L 10031 17 1 3 12 12 vL13_24

private theorem pL13_12 :
    Dense.pack ((L.drop 12).take 12) 10031 17 1 3 vL13_24 = vL13_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_12 : Dense.pack (L.drop 12) 10031 17 1 3 0 = vL13_12 :=
  Dense.suffix (start := 12) (count := 12) qL13_24 pL13_12

private noncomputable def result13 : Nat :=
  sevenBlock! L 10031 17 1 3 0 12 vL13_12

private theorem pL13_0 :
    Dense.pack (L.take 12) 10031 17 1 3 vL13_12 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_0 : Dense.pack L 10031 17 1 3 0 = result13 :=
  Dense.first (count := 12) qL13_12 pL13_0

private noncomputable def vR13_168 : Nat :=
  sevenBlock! R 10031 17 1 3 168 11 0

private theorem qR13_168 : Dense.pack (R.drop 168) 10031 17 1 3 0 = vR13_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR13_156 : Nat :=
  sevenBlock! R 10031 17 1 3 156 12 vR13_168

private theorem pR13_156 :
    Dense.pack ((R.drop 156).take 12) 10031 17 1 3 vR13_168 = vR13_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_156 : Dense.pack (R.drop 156) 10031 17 1 3 0 = vR13_156 :=
  Dense.suffix (start := 156) (count := 12) qR13_168 pR13_156

private noncomputable def vR13_144 : Nat :=
  sevenBlock! R 10031 17 1 3 144 12 vR13_156

private theorem pR13_144 :
    Dense.pack ((R.drop 144).take 12) 10031 17 1 3 vR13_156 = vR13_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_144 : Dense.pack (R.drop 144) 10031 17 1 3 0 = vR13_144 :=
  Dense.suffix (start := 144) (count := 12) qR13_156 pR13_144

private noncomputable def vR13_132 : Nat :=
  sevenBlock! R 10031 17 1 3 132 12 vR13_144

private theorem pR13_132 :
    Dense.pack ((R.drop 132).take 12) 10031 17 1 3 vR13_144 = vR13_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_132 : Dense.pack (R.drop 132) 10031 17 1 3 0 = vR13_132 :=
  Dense.suffix (start := 132) (count := 12) qR13_144 pR13_132

private noncomputable def vR13_120 : Nat :=
  sevenBlock! R 10031 17 1 3 120 12 vR13_132

private theorem pR13_120 :
    Dense.pack ((R.drop 120).take 12) 10031 17 1 3 vR13_132 = vR13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_120 : Dense.pack (R.drop 120) 10031 17 1 3 0 = vR13_120 :=
  Dense.suffix (start := 120) (count := 12) qR13_132 pR13_120

private noncomputable def vR13_108 : Nat :=
  sevenBlock! R 10031 17 1 3 108 12 vR13_120

private theorem pR13_108 :
    Dense.pack ((R.drop 108).take 12) 10031 17 1 3 vR13_120 = vR13_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_108 : Dense.pack (R.drop 108) 10031 17 1 3 0 = vR13_108 :=
  Dense.suffix (start := 108) (count := 12) qR13_120 pR13_108

private noncomputable def vR13_96 : Nat :=
  sevenBlock! R 10031 17 1 3 96 12 vR13_108

private theorem pR13_96 :
    Dense.pack ((R.drop 96).take 12) 10031 17 1 3 vR13_108 = vR13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_96 : Dense.pack (R.drop 96) 10031 17 1 3 0 = vR13_96 :=
  Dense.suffix (start := 96) (count := 12) qR13_108 pR13_96

private noncomputable def vR13_84 : Nat :=
  sevenBlock! R 10031 17 1 3 84 12 vR13_96

private theorem pR13_84 :
    Dense.pack ((R.drop 84).take 12) 10031 17 1 3 vR13_96 = vR13_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_84 : Dense.pack (R.drop 84) 10031 17 1 3 0 = vR13_84 :=
  Dense.suffix (start := 84) (count := 12) qR13_96 pR13_84

private noncomputable def vR13_72 : Nat :=
  sevenBlock! R 10031 17 1 3 72 12 vR13_84

private theorem pR13_72 :
    Dense.pack ((R.drop 72).take 12) 10031 17 1 3 vR13_84 = vR13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_72 : Dense.pack (R.drop 72) 10031 17 1 3 0 = vR13_72 :=
  Dense.suffix (start := 72) (count := 12) qR13_84 pR13_72

private noncomputable def vR13_60 : Nat :=
  sevenBlock! R 10031 17 1 3 60 12 vR13_72

private theorem pR13_60 :
    Dense.pack ((R.drop 60).take 12) 10031 17 1 3 vR13_72 = vR13_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_60 : Dense.pack (R.drop 60) 10031 17 1 3 0 = vR13_60 :=
  Dense.suffix (start := 60) (count := 12) qR13_72 pR13_60

private noncomputable def vR13_48 : Nat :=
  sevenBlock! R 10031 17 1 3 48 12 vR13_60

private theorem pR13_48 :
    Dense.pack ((R.drop 48).take 12) 10031 17 1 3 vR13_60 = vR13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_48 : Dense.pack (R.drop 48) 10031 17 1 3 0 = vR13_48 :=
  Dense.suffix (start := 48) (count := 12) qR13_60 pR13_48

private noncomputable def vR13_36 : Nat :=
  sevenBlock! R 10031 17 1 3 36 12 vR13_48

private theorem pR13_36 :
    Dense.pack ((R.drop 36).take 12) 10031 17 1 3 vR13_48 = vR13_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_36 : Dense.pack (R.drop 36) 10031 17 1 3 0 = vR13_36 :=
  Dense.suffix (start := 36) (count := 12) qR13_48 pR13_36

private noncomputable def vR13_24 : Nat :=
  sevenBlock! R 10031 17 1 3 24 12 vR13_36

private theorem pR13_24 :
    Dense.pack ((R.drop 24).take 12) 10031 17 1 3 vR13_36 = vR13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_24 : Dense.pack (R.drop 24) 10031 17 1 3 0 = vR13_24 :=
  Dense.suffix (start := 24) (count := 12) qR13_36 pR13_24

private noncomputable def vR13_12 : Nat :=
  sevenBlock! R 10031 17 1 3 12 12 vR13_24

private theorem pR13_12 :
    Dense.pack ((R.drop 12).take 12) 10031 17 1 3 vR13_24 = vR13_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_12 : Dense.pack (R.drop 12) 10031 17 1 3 0 = vR13_12 :=
  Dense.suffix (start := 12) (count := 12) qR13_24 pR13_12

private theorem pR13_0 :
    Dense.pack (R.take 12) 10031 17 1 3 vR13_12 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_0 : Dense.pack R 10031 17 1 3 0 = result13 :=
  Dense.first (count := 12) qR13_12 pR13_0

theorem lightA13 : Dense.widePack L 10031 17 1 3 0 = Dense.widePack R 10031 17 1 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL13_0,qR13_0]

private noncomputable def vL14_176 : Nat :=
  sevenBlock! L 10031 28 1 4 176 3 0

private theorem qL14_176 : Dense.pack (L.drop 176) 10031 28 1 4 0 = vL14_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL14_168 : Nat :=
  sevenBlock! L 10031 28 1 4 168 8 vL14_176

private theorem pL14_168 :
    Dense.pack ((L.drop 168).take 8) 10031 28 1 4 vL14_176 = vL14_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_168 : Dense.pack (L.drop 168) 10031 28 1 4 0 = vL14_168 :=
  Dense.suffix (start := 168) (count := 8) qL14_176 pL14_168

private noncomputable def vL14_160 : Nat :=
  sevenBlock! L 10031 28 1 4 160 8 vL14_168

private theorem pL14_160 :
    Dense.pack ((L.drop 160).take 8) 10031 28 1 4 vL14_168 = vL14_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_160 : Dense.pack (L.drop 160) 10031 28 1 4 0 = vL14_160 :=
  Dense.suffix (start := 160) (count := 8) qL14_168 pL14_160

private noncomputable def vL14_152 : Nat :=
  sevenBlock! L 10031 28 1 4 152 8 vL14_160

private theorem pL14_152 :
    Dense.pack ((L.drop 152).take 8) 10031 28 1 4 vL14_160 = vL14_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_152 : Dense.pack (L.drop 152) 10031 28 1 4 0 = vL14_152 :=
  Dense.suffix (start := 152) (count := 8) qL14_160 pL14_152

private noncomputable def vL14_144 : Nat :=
  sevenBlock! L 10031 28 1 4 144 8 vL14_152

private theorem pL14_144 :
    Dense.pack ((L.drop 144).take 8) 10031 28 1 4 vL14_152 = vL14_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_144 : Dense.pack (L.drop 144) 10031 28 1 4 0 = vL14_144 :=
  Dense.suffix (start := 144) (count := 8) qL14_152 pL14_144

private noncomputable def vL14_136 : Nat :=
  sevenBlock! L 10031 28 1 4 136 8 vL14_144

private theorem pL14_136 :
    Dense.pack ((L.drop 136).take 8) 10031 28 1 4 vL14_144 = vL14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_136 : Dense.pack (L.drop 136) 10031 28 1 4 0 = vL14_136 :=
  Dense.suffix (start := 136) (count := 8) qL14_144 pL14_136

private noncomputable def vL14_128 : Nat :=
  sevenBlock! L 10031 28 1 4 128 8 vL14_136

private theorem pL14_128 :
    Dense.pack ((L.drop 128).take 8) 10031 28 1 4 vL14_136 = vL14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_128 : Dense.pack (L.drop 128) 10031 28 1 4 0 = vL14_128 :=
  Dense.suffix (start := 128) (count := 8) qL14_136 pL14_128

private noncomputable def vL14_120 : Nat :=
  sevenBlock! L 10031 28 1 4 120 8 vL14_128

private theorem pL14_120 :
    Dense.pack ((L.drop 120).take 8) 10031 28 1 4 vL14_128 = vL14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_120 : Dense.pack (L.drop 120) 10031 28 1 4 0 = vL14_120 :=
  Dense.suffix (start := 120) (count := 8) qL14_128 pL14_120

private noncomputable def vL14_112 : Nat :=
  sevenBlock! L 10031 28 1 4 112 8 vL14_120

private theorem pL14_112 :
    Dense.pack ((L.drop 112).take 8) 10031 28 1 4 vL14_120 = vL14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_112 : Dense.pack (L.drop 112) 10031 28 1 4 0 = vL14_112 :=
  Dense.suffix (start := 112) (count := 8) qL14_120 pL14_112

private noncomputable def vL14_104 : Nat :=
  sevenBlock! L 10031 28 1 4 104 8 vL14_112

private theorem pL14_104 :
    Dense.pack ((L.drop 104).take 8) 10031 28 1 4 vL14_112 = vL14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_104 : Dense.pack (L.drop 104) 10031 28 1 4 0 = vL14_104 :=
  Dense.suffix (start := 104) (count := 8) qL14_112 pL14_104

private noncomputable def vL14_96 : Nat :=
  sevenBlock! L 10031 28 1 4 96 8 vL14_104

private theorem pL14_96 :
    Dense.pack ((L.drop 96).take 8) 10031 28 1 4 vL14_104 = vL14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_96 : Dense.pack (L.drop 96) 10031 28 1 4 0 = vL14_96 :=
  Dense.suffix (start := 96) (count := 8) qL14_104 pL14_96

private noncomputable def vL14_88 : Nat :=
  sevenBlock! L 10031 28 1 4 88 8 vL14_96

private theorem pL14_88 :
    Dense.pack ((L.drop 88).take 8) 10031 28 1 4 vL14_96 = vL14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_88 : Dense.pack (L.drop 88) 10031 28 1 4 0 = vL14_88 :=
  Dense.suffix (start := 88) (count := 8) qL14_96 pL14_88

private noncomputable def vL14_80 : Nat :=
  sevenBlock! L 10031 28 1 4 80 8 vL14_88

private theorem pL14_80 :
    Dense.pack ((L.drop 80).take 8) 10031 28 1 4 vL14_88 = vL14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_80 : Dense.pack (L.drop 80) 10031 28 1 4 0 = vL14_80 :=
  Dense.suffix (start := 80) (count := 8) qL14_88 pL14_80

private noncomputable def vL14_72 : Nat :=
  sevenBlock! L 10031 28 1 4 72 8 vL14_80

private theorem pL14_72 :
    Dense.pack ((L.drop 72).take 8) 10031 28 1 4 vL14_80 = vL14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_72 : Dense.pack (L.drop 72) 10031 28 1 4 0 = vL14_72 :=
  Dense.suffix (start := 72) (count := 8) qL14_80 pL14_72

private noncomputable def vL14_64 : Nat :=
  sevenBlock! L 10031 28 1 4 64 8 vL14_72

private theorem pL14_64 :
    Dense.pack ((L.drop 64).take 8) 10031 28 1 4 vL14_72 = vL14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_64 : Dense.pack (L.drop 64) 10031 28 1 4 0 = vL14_64 :=
  Dense.suffix (start := 64) (count := 8) qL14_72 pL14_64

private noncomputable def vL14_56 : Nat :=
  sevenBlock! L 10031 28 1 4 56 8 vL14_64

private theorem pL14_56 :
    Dense.pack ((L.drop 56).take 8) 10031 28 1 4 vL14_64 = vL14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_56 : Dense.pack (L.drop 56) 10031 28 1 4 0 = vL14_56 :=
  Dense.suffix (start := 56) (count := 8) qL14_64 pL14_56

private noncomputable def vL14_48 : Nat :=
  sevenBlock! L 10031 28 1 4 48 8 vL14_56

private theorem pL14_48 :
    Dense.pack ((L.drop 48).take 8) 10031 28 1 4 vL14_56 = vL14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_48 : Dense.pack (L.drop 48) 10031 28 1 4 0 = vL14_48 :=
  Dense.suffix (start := 48) (count := 8) qL14_56 pL14_48

private noncomputable def vL14_40 : Nat :=
  sevenBlock! L 10031 28 1 4 40 8 vL14_48

private theorem pL14_40 :
    Dense.pack ((L.drop 40).take 8) 10031 28 1 4 vL14_48 = vL14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_40 : Dense.pack (L.drop 40) 10031 28 1 4 0 = vL14_40 :=
  Dense.suffix (start := 40) (count := 8) qL14_48 pL14_40

private noncomputable def vL14_32 : Nat :=
  sevenBlock! L 10031 28 1 4 32 8 vL14_40

private theorem pL14_32 :
    Dense.pack ((L.drop 32).take 8) 10031 28 1 4 vL14_40 = vL14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_32 : Dense.pack (L.drop 32) 10031 28 1 4 0 = vL14_32 :=
  Dense.suffix (start := 32) (count := 8) qL14_40 pL14_32

private noncomputable def vL14_24 : Nat :=
  sevenBlock! L 10031 28 1 4 24 8 vL14_32

private theorem pL14_24 :
    Dense.pack ((L.drop 24).take 8) 10031 28 1 4 vL14_32 = vL14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_24 : Dense.pack (L.drop 24) 10031 28 1 4 0 = vL14_24 :=
  Dense.suffix (start := 24) (count := 8) qL14_32 pL14_24

private noncomputable def vL14_16 : Nat :=
  sevenBlock! L 10031 28 1 4 16 8 vL14_24

private theorem pL14_16 :
    Dense.pack ((L.drop 16).take 8) 10031 28 1 4 vL14_24 = vL14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_16 : Dense.pack (L.drop 16) 10031 28 1 4 0 = vL14_16 :=
  Dense.suffix (start := 16) (count := 8) qL14_24 pL14_16

private noncomputable def vL14_8 : Nat :=
  sevenBlock! L 10031 28 1 4 8 8 vL14_16

private theorem pL14_8 :
    Dense.pack ((L.drop 8).take 8) 10031 28 1 4 vL14_16 = vL14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_8 : Dense.pack (L.drop 8) 10031 28 1 4 0 = vL14_8 :=
  Dense.suffix (start := 8) (count := 8) qL14_16 pL14_8

private noncomputable def result14 : Nat :=
  sevenBlock! L 10031 28 1 4 0 8 vL14_8

private theorem pL14_0 :
    Dense.pack (L.take 8) 10031 28 1 4 vL14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_0 : Dense.pack L 10031 28 1 4 0 = result14 :=
  Dense.first (count := 8) qL14_8 pL14_0

private noncomputable def vR14_176 : Nat :=
  sevenBlock! R 10031 28 1 4 176 3 0

private theorem qR14_176 : Dense.pack (R.drop 176) 10031 28 1 4 0 = vR14_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR14_168 : Nat :=
  sevenBlock! R 10031 28 1 4 168 8 vR14_176

private theorem pR14_168 :
    Dense.pack ((R.drop 168).take 8) 10031 28 1 4 vR14_176 = vR14_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_168 : Dense.pack (R.drop 168) 10031 28 1 4 0 = vR14_168 :=
  Dense.suffix (start := 168) (count := 8) qR14_176 pR14_168

private noncomputable def vR14_160 : Nat :=
  sevenBlock! R 10031 28 1 4 160 8 vR14_168

private theorem pR14_160 :
    Dense.pack ((R.drop 160).take 8) 10031 28 1 4 vR14_168 = vR14_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_160 : Dense.pack (R.drop 160) 10031 28 1 4 0 = vR14_160 :=
  Dense.suffix (start := 160) (count := 8) qR14_168 pR14_160

private noncomputable def vR14_152 : Nat :=
  sevenBlock! R 10031 28 1 4 152 8 vR14_160

private theorem pR14_152 :
    Dense.pack ((R.drop 152).take 8) 10031 28 1 4 vR14_160 = vR14_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_152 : Dense.pack (R.drop 152) 10031 28 1 4 0 = vR14_152 :=
  Dense.suffix (start := 152) (count := 8) qR14_160 pR14_152

private noncomputable def vR14_144 : Nat :=
  sevenBlock! R 10031 28 1 4 144 8 vR14_152

private theorem pR14_144 :
    Dense.pack ((R.drop 144).take 8) 10031 28 1 4 vR14_152 = vR14_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_144 : Dense.pack (R.drop 144) 10031 28 1 4 0 = vR14_144 :=
  Dense.suffix (start := 144) (count := 8) qR14_152 pR14_144

private noncomputable def vR14_136 : Nat :=
  sevenBlock! R 10031 28 1 4 136 8 vR14_144

private theorem pR14_136 :
    Dense.pack ((R.drop 136).take 8) 10031 28 1 4 vR14_144 = vR14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_136 : Dense.pack (R.drop 136) 10031 28 1 4 0 = vR14_136 :=
  Dense.suffix (start := 136) (count := 8) qR14_144 pR14_136

private noncomputable def vR14_128 : Nat :=
  sevenBlock! R 10031 28 1 4 128 8 vR14_136

private theorem pR14_128 :
    Dense.pack ((R.drop 128).take 8) 10031 28 1 4 vR14_136 = vR14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_128 : Dense.pack (R.drop 128) 10031 28 1 4 0 = vR14_128 :=
  Dense.suffix (start := 128) (count := 8) qR14_136 pR14_128

private noncomputable def vR14_120 : Nat :=
  sevenBlock! R 10031 28 1 4 120 8 vR14_128

private theorem pR14_120 :
    Dense.pack ((R.drop 120).take 8) 10031 28 1 4 vR14_128 = vR14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_120 : Dense.pack (R.drop 120) 10031 28 1 4 0 = vR14_120 :=
  Dense.suffix (start := 120) (count := 8) qR14_128 pR14_120

private noncomputable def vR14_112 : Nat :=
  sevenBlock! R 10031 28 1 4 112 8 vR14_120

private theorem pR14_112 :
    Dense.pack ((R.drop 112).take 8) 10031 28 1 4 vR14_120 = vR14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_112 : Dense.pack (R.drop 112) 10031 28 1 4 0 = vR14_112 :=
  Dense.suffix (start := 112) (count := 8) qR14_120 pR14_112

private noncomputable def vR14_104 : Nat :=
  sevenBlock! R 10031 28 1 4 104 8 vR14_112

private theorem pR14_104 :
    Dense.pack ((R.drop 104).take 8) 10031 28 1 4 vR14_112 = vR14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_104 : Dense.pack (R.drop 104) 10031 28 1 4 0 = vR14_104 :=
  Dense.suffix (start := 104) (count := 8) qR14_112 pR14_104

private noncomputable def vR14_96 : Nat :=
  sevenBlock! R 10031 28 1 4 96 8 vR14_104

private theorem pR14_96 :
    Dense.pack ((R.drop 96).take 8) 10031 28 1 4 vR14_104 = vR14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_96 : Dense.pack (R.drop 96) 10031 28 1 4 0 = vR14_96 :=
  Dense.suffix (start := 96) (count := 8) qR14_104 pR14_96

private noncomputable def vR14_88 : Nat :=
  sevenBlock! R 10031 28 1 4 88 8 vR14_96

private theorem pR14_88 :
    Dense.pack ((R.drop 88).take 8) 10031 28 1 4 vR14_96 = vR14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_88 : Dense.pack (R.drop 88) 10031 28 1 4 0 = vR14_88 :=
  Dense.suffix (start := 88) (count := 8) qR14_96 pR14_88

private noncomputable def vR14_80 : Nat :=
  sevenBlock! R 10031 28 1 4 80 8 vR14_88

private theorem pR14_80 :
    Dense.pack ((R.drop 80).take 8) 10031 28 1 4 vR14_88 = vR14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_80 : Dense.pack (R.drop 80) 10031 28 1 4 0 = vR14_80 :=
  Dense.suffix (start := 80) (count := 8) qR14_88 pR14_80

private noncomputable def vR14_72 : Nat :=
  sevenBlock! R 10031 28 1 4 72 8 vR14_80

private theorem pR14_72 :
    Dense.pack ((R.drop 72).take 8) 10031 28 1 4 vR14_80 = vR14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_72 : Dense.pack (R.drop 72) 10031 28 1 4 0 = vR14_72 :=
  Dense.suffix (start := 72) (count := 8) qR14_80 pR14_72

private noncomputable def vR14_64 : Nat :=
  sevenBlock! R 10031 28 1 4 64 8 vR14_72

private theorem pR14_64 :
    Dense.pack ((R.drop 64).take 8) 10031 28 1 4 vR14_72 = vR14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_64 : Dense.pack (R.drop 64) 10031 28 1 4 0 = vR14_64 :=
  Dense.suffix (start := 64) (count := 8) qR14_72 pR14_64

private noncomputable def vR14_56 : Nat :=
  sevenBlock! R 10031 28 1 4 56 8 vR14_64

private theorem pR14_56 :
    Dense.pack ((R.drop 56).take 8) 10031 28 1 4 vR14_64 = vR14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_56 : Dense.pack (R.drop 56) 10031 28 1 4 0 = vR14_56 :=
  Dense.suffix (start := 56) (count := 8) qR14_64 pR14_56

private noncomputable def vR14_48 : Nat :=
  sevenBlock! R 10031 28 1 4 48 8 vR14_56

private theorem pR14_48 :
    Dense.pack ((R.drop 48).take 8) 10031 28 1 4 vR14_56 = vR14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_48 : Dense.pack (R.drop 48) 10031 28 1 4 0 = vR14_48 :=
  Dense.suffix (start := 48) (count := 8) qR14_56 pR14_48

private noncomputable def vR14_40 : Nat :=
  sevenBlock! R 10031 28 1 4 40 8 vR14_48

private theorem pR14_40 :
    Dense.pack ((R.drop 40).take 8) 10031 28 1 4 vR14_48 = vR14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_40 : Dense.pack (R.drop 40) 10031 28 1 4 0 = vR14_40 :=
  Dense.suffix (start := 40) (count := 8) qR14_48 pR14_40

private noncomputable def vR14_32 : Nat :=
  sevenBlock! R 10031 28 1 4 32 8 vR14_40

private theorem pR14_32 :
    Dense.pack ((R.drop 32).take 8) 10031 28 1 4 vR14_40 = vR14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_32 : Dense.pack (R.drop 32) 10031 28 1 4 0 = vR14_32 :=
  Dense.suffix (start := 32) (count := 8) qR14_40 pR14_32

private noncomputable def vR14_24 : Nat :=
  sevenBlock! R 10031 28 1 4 24 8 vR14_32

private theorem pR14_24 :
    Dense.pack ((R.drop 24).take 8) 10031 28 1 4 vR14_32 = vR14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_24 : Dense.pack (R.drop 24) 10031 28 1 4 0 = vR14_24 :=
  Dense.suffix (start := 24) (count := 8) qR14_32 pR14_24

private noncomputable def vR14_16 : Nat :=
  sevenBlock! R 10031 28 1 4 16 8 vR14_24

private theorem pR14_16 :
    Dense.pack ((R.drop 16).take 8) 10031 28 1 4 vR14_24 = vR14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_16 : Dense.pack (R.drop 16) 10031 28 1 4 0 = vR14_16 :=
  Dense.suffix (start := 16) (count := 8) qR14_24 pR14_16

private noncomputable def vR14_8 : Nat :=
  sevenBlock! R 10031 28 1 4 8 8 vR14_16

private theorem pR14_8 :
    Dense.pack ((R.drop 8).take 8) 10031 28 1 4 vR14_16 = vR14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_8 : Dense.pack (R.drop 8) 10031 28 1 4 0 = vR14_8 :=
  Dense.suffix (start := 8) (count := 8) qR14_16 pR14_8

private theorem pR14_0 :
    Dense.pack (R.take 8) 10031 28 1 4 vR14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_0 : Dense.pack R 10031 28 1 4 0 = result14 :=
  Dense.first (count := 8) qR14_8 pR14_0

theorem lightA14 : Dense.widePack L 10031 28 1 4 0 = Dense.widePack R 10031 28 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL14_0,qR14_0]

private noncomputable def vL15_168 : Nat :=
  sevenBlock! L 10031 20 1 5 168 11 0

private theorem qL15_168 : Dense.pack (L.drop 168) 10031 20 1 5 0 = vL15_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL15_156 : Nat :=
  sevenBlock! L 10031 20 1 5 156 12 vL15_168

private theorem pL15_156 :
    Dense.pack ((L.drop 156).take 12) 10031 20 1 5 vL15_168 = vL15_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_156 : Dense.pack (L.drop 156) 10031 20 1 5 0 = vL15_156 :=
  Dense.suffix (start := 156) (count := 12) qL15_168 pL15_156

private noncomputable def vL15_144 : Nat :=
  sevenBlock! L 10031 20 1 5 144 12 vL15_156

private theorem pL15_144 :
    Dense.pack ((L.drop 144).take 12) 10031 20 1 5 vL15_156 = vL15_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_144 : Dense.pack (L.drop 144) 10031 20 1 5 0 = vL15_144 :=
  Dense.suffix (start := 144) (count := 12) qL15_156 pL15_144

private noncomputable def vL15_132 : Nat :=
  sevenBlock! L 10031 20 1 5 132 12 vL15_144

private theorem pL15_132 :
    Dense.pack ((L.drop 132).take 12) 10031 20 1 5 vL15_144 = vL15_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_132 : Dense.pack (L.drop 132) 10031 20 1 5 0 = vL15_132 :=
  Dense.suffix (start := 132) (count := 12) qL15_144 pL15_132

private noncomputable def vL15_120 : Nat :=
  sevenBlock! L 10031 20 1 5 120 12 vL15_132

private theorem pL15_120 :
    Dense.pack ((L.drop 120).take 12) 10031 20 1 5 vL15_132 = vL15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_120 : Dense.pack (L.drop 120) 10031 20 1 5 0 = vL15_120 :=
  Dense.suffix (start := 120) (count := 12) qL15_132 pL15_120

private noncomputable def vL15_108 : Nat :=
  sevenBlock! L 10031 20 1 5 108 12 vL15_120

private theorem pL15_108 :
    Dense.pack ((L.drop 108).take 12) 10031 20 1 5 vL15_120 = vL15_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_108 : Dense.pack (L.drop 108) 10031 20 1 5 0 = vL15_108 :=
  Dense.suffix (start := 108) (count := 12) qL15_120 pL15_108

private noncomputable def vL15_96 : Nat :=
  sevenBlock! L 10031 20 1 5 96 12 vL15_108

private theorem pL15_96 :
    Dense.pack ((L.drop 96).take 12) 10031 20 1 5 vL15_108 = vL15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_96 : Dense.pack (L.drop 96) 10031 20 1 5 0 = vL15_96 :=
  Dense.suffix (start := 96) (count := 12) qL15_108 pL15_96

private noncomputable def vL15_84 : Nat :=
  sevenBlock! L 10031 20 1 5 84 12 vL15_96

private theorem pL15_84 :
    Dense.pack ((L.drop 84).take 12) 10031 20 1 5 vL15_96 = vL15_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_84 : Dense.pack (L.drop 84) 10031 20 1 5 0 = vL15_84 :=
  Dense.suffix (start := 84) (count := 12) qL15_96 pL15_84

private noncomputable def vL15_72 : Nat :=
  sevenBlock! L 10031 20 1 5 72 12 vL15_84

private theorem pL15_72 :
    Dense.pack ((L.drop 72).take 12) 10031 20 1 5 vL15_84 = vL15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_72 : Dense.pack (L.drop 72) 10031 20 1 5 0 = vL15_72 :=
  Dense.suffix (start := 72) (count := 12) qL15_84 pL15_72

private noncomputable def vL15_60 : Nat :=
  sevenBlock! L 10031 20 1 5 60 12 vL15_72

private theorem pL15_60 :
    Dense.pack ((L.drop 60).take 12) 10031 20 1 5 vL15_72 = vL15_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_60 : Dense.pack (L.drop 60) 10031 20 1 5 0 = vL15_60 :=
  Dense.suffix (start := 60) (count := 12) qL15_72 pL15_60

private noncomputable def vL15_48 : Nat :=
  sevenBlock! L 10031 20 1 5 48 12 vL15_60

private theorem pL15_48 :
    Dense.pack ((L.drop 48).take 12) 10031 20 1 5 vL15_60 = vL15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_48 : Dense.pack (L.drop 48) 10031 20 1 5 0 = vL15_48 :=
  Dense.suffix (start := 48) (count := 12) qL15_60 pL15_48

private noncomputable def vL15_36 : Nat :=
  sevenBlock! L 10031 20 1 5 36 12 vL15_48

private theorem pL15_36 :
    Dense.pack ((L.drop 36).take 12) 10031 20 1 5 vL15_48 = vL15_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_36 : Dense.pack (L.drop 36) 10031 20 1 5 0 = vL15_36 :=
  Dense.suffix (start := 36) (count := 12) qL15_48 pL15_36

private noncomputable def vL15_24 : Nat :=
  sevenBlock! L 10031 20 1 5 24 12 vL15_36

private theorem pL15_24 :
    Dense.pack ((L.drop 24).take 12) 10031 20 1 5 vL15_36 = vL15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_24 : Dense.pack (L.drop 24) 10031 20 1 5 0 = vL15_24 :=
  Dense.suffix (start := 24) (count := 12) qL15_36 pL15_24

private noncomputable def vL15_12 : Nat :=
  sevenBlock! L 10031 20 1 5 12 12 vL15_24

private theorem pL15_12 :
    Dense.pack ((L.drop 12).take 12) 10031 20 1 5 vL15_24 = vL15_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_12 : Dense.pack (L.drop 12) 10031 20 1 5 0 = vL15_12 :=
  Dense.suffix (start := 12) (count := 12) qL15_24 pL15_12

private noncomputable def result15 : Nat :=
  sevenBlock! L 10031 20 1 5 0 12 vL15_12

private theorem pL15_0 :
    Dense.pack (L.take 12) 10031 20 1 5 vL15_12 = result15 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_0 : Dense.pack L 10031 20 1 5 0 = result15 :=
  Dense.first (count := 12) qL15_12 pL15_0

private noncomputable def vR15_168 : Nat :=
  sevenBlock! R 10031 20 1 5 168 11 0

private theorem qR15_168 : Dense.pack (R.drop 168) 10031 20 1 5 0 = vR15_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR15_156 : Nat :=
  sevenBlock! R 10031 20 1 5 156 12 vR15_168

private theorem pR15_156 :
    Dense.pack ((R.drop 156).take 12) 10031 20 1 5 vR15_168 = vR15_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_156 : Dense.pack (R.drop 156) 10031 20 1 5 0 = vR15_156 :=
  Dense.suffix (start := 156) (count := 12) qR15_168 pR15_156

private noncomputable def vR15_144 : Nat :=
  sevenBlock! R 10031 20 1 5 144 12 vR15_156

private theorem pR15_144 :
    Dense.pack ((R.drop 144).take 12) 10031 20 1 5 vR15_156 = vR15_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_144 : Dense.pack (R.drop 144) 10031 20 1 5 0 = vR15_144 :=
  Dense.suffix (start := 144) (count := 12) qR15_156 pR15_144

private noncomputable def vR15_132 : Nat :=
  sevenBlock! R 10031 20 1 5 132 12 vR15_144

private theorem pR15_132 :
    Dense.pack ((R.drop 132).take 12) 10031 20 1 5 vR15_144 = vR15_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_132 : Dense.pack (R.drop 132) 10031 20 1 5 0 = vR15_132 :=
  Dense.suffix (start := 132) (count := 12) qR15_144 pR15_132

private noncomputable def vR15_120 : Nat :=
  sevenBlock! R 10031 20 1 5 120 12 vR15_132

private theorem pR15_120 :
    Dense.pack ((R.drop 120).take 12) 10031 20 1 5 vR15_132 = vR15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_120 : Dense.pack (R.drop 120) 10031 20 1 5 0 = vR15_120 :=
  Dense.suffix (start := 120) (count := 12) qR15_132 pR15_120

private noncomputable def vR15_108 : Nat :=
  sevenBlock! R 10031 20 1 5 108 12 vR15_120

private theorem pR15_108 :
    Dense.pack ((R.drop 108).take 12) 10031 20 1 5 vR15_120 = vR15_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_108 : Dense.pack (R.drop 108) 10031 20 1 5 0 = vR15_108 :=
  Dense.suffix (start := 108) (count := 12) qR15_120 pR15_108

private noncomputable def vR15_96 : Nat :=
  sevenBlock! R 10031 20 1 5 96 12 vR15_108

private theorem pR15_96 :
    Dense.pack ((R.drop 96).take 12) 10031 20 1 5 vR15_108 = vR15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_96 : Dense.pack (R.drop 96) 10031 20 1 5 0 = vR15_96 :=
  Dense.suffix (start := 96) (count := 12) qR15_108 pR15_96

private noncomputable def vR15_84 : Nat :=
  sevenBlock! R 10031 20 1 5 84 12 vR15_96

private theorem pR15_84 :
    Dense.pack ((R.drop 84).take 12) 10031 20 1 5 vR15_96 = vR15_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_84 : Dense.pack (R.drop 84) 10031 20 1 5 0 = vR15_84 :=
  Dense.suffix (start := 84) (count := 12) qR15_96 pR15_84

private noncomputable def vR15_72 : Nat :=
  sevenBlock! R 10031 20 1 5 72 12 vR15_84

private theorem pR15_72 :
    Dense.pack ((R.drop 72).take 12) 10031 20 1 5 vR15_84 = vR15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_72 : Dense.pack (R.drop 72) 10031 20 1 5 0 = vR15_72 :=
  Dense.suffix (start := 72) (count := 12) qR15_84 pR15_72

private noncomputable def vR15_60 : Nat :=
  sevenBlock! R 10031 20 1 5 60 12 vR15_72

private theorem pR15_60 :
    Dense.pack ((R.drop 60).take 12) 10031 20 1 5 vR15_72 = vR15_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_60 : Dense.pack (R.drop 60) 10031 20 1 5 0 = vR15_60 :=
  Dense.suffix (start := 60) (count := 12) qR15_72 pR15_60

private noncomputable def vR15_48 : Nat :=
  sevenBlock! R 10031 20 1 5 48 12 vR15_60

private theorem pR15_48 :
    Dense.pack ((R.drop 48).take 12) 10031 20 1 5 vR15_60 = vR15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_48 : Dense.pack (R.drop 48) 10031 20 1 5 0 = vR15_48 :=
  Dense.suffix (start := 48) (count := 12) qR15_60 pR15_48

private noncomputable def vR15_36 : Nat :=
  sevenBlock! R 10031 20 1 5 36 12 vR15_48

private theorem pR15_36 :
    Dense.pack ((R.drop 36).take 12) 10031 20 1 5 vR15_48 = vR15_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_36 : Dense.pack (R.drop 36) 10031 20 1 5 0 = vR15_36 :=
  Dense.suffix (start := 36) (count := 12) qR15_48 pR15_36

private noncomputable def vR15_24 : Nat :=
  sevenBlock! R 10031 20 1 5 24 12 vR15_36

private theorem pR15_24 :
    Dense.pack ((R.drop 24).take 12) 10031 20 1 5 vR15_36 = vR15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_24 : Dense.pack (R.drop 24) 10031 20 1 5 0 = vR15_24 :=
  Dense.suffix (start := 24) (count := 12) qR15_36 pR15_24

private noncomputable def vR15_12 : Nat :=
  sevenBlock! R 10031 20 1 5 12 12 vR15_24

private theorem pR15_12 :
    Dense.pack ((R.drop 12).take 12) 10031 20 1 5 vR15_24 = vR15_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_12 : Dense.pack (R.drop 12) 10031 20 1 5 0 = vR15_12 :=
  Dense.suffix (start := 12) (count := 12) qR15_24 pR15_12

private theorem pR15_0 :
    Dense.pack (R.take 12) 10031 20 1 5 vR15_12 = result15 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_0 : Dense.pack R 10031 20 1 5 0 = result15 :=
  Dense.first (count := 12) qR15_12 pR15_0

theorem lightA15 : Dense.widePack L 10031 20 1 5 0 = Dense.widePack R 10031 20 1 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL15_0,qR15_0]

private noncomputable def vL16_168 : Nat :=
  sevenBlock! L 10031 13 1 6 168 11 0

private theorem qL16_168 : Dense.pack (L.drop 168) 10031 13 1 6 0 = vL16_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL16_156 : Nat :=
  sevenBlock! L 10031 13 1 6 156 12 vL16_168

private theorem pL16_156 :
    Dense.pack ((L.drop 156).take 12) 10031 13 1 6 vL16_168 = vL16_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_156 : Dense.pack (L.drop 156) 10031 13 1 6 0 = vL16_156 :=
  Dense.suffix (start := 156) (count := 12) qL16_168 pL16_156

private noncomputable def vL16_144 : Nat :=
  sevenBlock! L 10031 13 1 6 144 12 vL16_156

private theorem pL16_144 :
    Dense.pack ((L.drop 144).take 12) 10031 13 1 6 vL16_156 = vL16_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_144 : Dense.pack (L.drop 144) 10031 13 1 6 0 = vL16_144 :=
  Dense.suffix (start := 144) (count := 12) qL16_156 pL16_144

private noncomputable def vL16_132 : Nat :=
  sevenBlock! L 10031 13 1 6 132 12 vL16_144

private theorem pL16_132 :
    Dense.pack ((L.drop 132).take 12) 10031 13 1 6 vL16_144 = vL16_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_132 : Dense.pack (L.drop 132) 10031 13 1 6 0 = vL16_132 :=
  Dense.suffix (start := 132) (count := 12) qL16_144 pL16_132

private noncomputable def vL16_120 : Nat :=
  sevenBlock! L 10031 13 1 6 120 12 vL16_132

private theorem pL16_120 :
    Dense.pack ((L.drop 120).take 12) 10031 13 1 6 vL16_132 = vL16_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_120 : Dense.pack (L.drop 120) 10031 13 1 6 0 = vL16_120 :=
  Dense.suffix (start := 120) (count := 12) qL16_132 pL16_120

private noncomputable def vL16_108 : Nat :=
  sevenBlock! L 10031 13 1 6 108 12 vL16_120

private theorem pL16_108 :
    Dense.pack ((L.drop 108).take 12) 10031 13 1 6 vL16_120 = vL16_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_108 : Dense.pack (L.drop 108) 10031 13 1 6 0 = vL16_108 :=
  Dense.suffix (start := 108) (count := 12) qL16_120 pL16_108

private noncomputable def vL16_96 : Nat :=
  sevenBlock! L 10031 13 1 6 96 12 vL16_108

private theorem pL16_96 :
    Dense.pack ((L.drop 96).take 12) 10031 13 1 6 vL16_108 = vL16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_96 : Dense.pack (L.drop 96) 10031 13 1 6 0 = vL16_96 :=
  Dense.suffix (start := 96) (count := 12) qL16_108 pL16_96

private noncomputable def vL16_84 : Nat :=
  sevenBlock! L 10031 13 1 6 84 12 vL16_96

private theorem pL16_84 :
    Dense.pack ((L.drop 84).take 12) 10031 13 1 6 vL16_96 = vL16_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_84 : Dense.pack (L.drop 84) 10031 13 1 6 0 = vL16_84 :=
  Dense.suffix (start := 84) (count := 12) qL16_96 pL16_84

private noncomputable def vL16_72 : Nat :=
  sevenBlock! L 10031 13 1 6 72 12 vL16_84

private theorem pL16_72 :
    Dense.pack ((L.drop 72).take 12) 10031 13 1 6 vL16_84 = vL16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_72 : Dense.pack (L.drop 72) 10031 13 1 6 0 = vL16_72 :=
  Dense.suffix (start := 72) (count := 12) qL16_84 pL16_72

private noncomputable def vL16_60 : Nat :=
  sevenBlock! L 10031 13 1 6 60 12 vL16_72

private theorem pL16_60 :
    Dense.pack ((L.drop 60).take 12) 10031 13 1 6 vL16_72 = vL16_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_60 : Dense.pack (L.drop 60) 10031 13 1 6 0 = vL16_60 :=
  Dense.suffix (start := 60) (count := 12) qL16_72 pL16_60

private noncomputable def vL16_48 : Nat :=
  sevenBlock! L 10031 13 1 6 48 12 vL16_60

private theorem pL16_48 :
    Dense.pack ((L.drop 48).take 12) 10031 13 1 6 vL16_60 = vL16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_48 : Dense.pack (L.drop 48) 10031 13 1 6 0 = vL16_48 :=
  Dense.suffix (start := 48) (count := 12) qL16_60 pL16_48

private noncomputable def vL16_36 : Nat :=
  sevenBlock! L 10031 13 1 6 36 12 vL16_48

private theorem pL16_36 :
    Dense.pack ((L.drop 36).take 12) 10031 13 1 6 vL16_48 = vL16_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_36 : Dense.pack (L.drop 36) 10031 13 1 6 0 = vL16_36 :=
  Dense.suffix (start := 36) (count := 12) qL16_48 pL16_36

private noncomputable def vL16_24 : Nat :=
  sevenBlock! L 10031 13 1 6 24 12 vL16_36

private theorem pL16_24 :
    Dense.pack ((L.drop 24).take 12) 10031 13 1 6 vL16_36 = vL16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_24 : Dense.pack (L.drop 24) 10031 13 1 6 0 = vL16_24 :=
  Dense.suffix (start := 24) (count := 12) qL16_36 pL16_24

private noncomputable def vL16_12 : Nat :=
  sevenBlock! L 10031 13 1 6 12 12 vL16_24

private theorem pL16_12 :
    Dense.pack ((L.drop 12).take 12) 10031 13 1 6 vL16_24 = vL16_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_12 : Dense.pack (L.drop 12) 10031 13 1 6 0 = vL16_12 :=
  Dense.suffix (start := 12) (count := 12) qL16_24 pL16_12

private noncomputable def result16 : Nat :=
  sevenBlock! L 10031 13 1 6 0 12 vL16_12

private theorem pL16_0 :
    Dense.pack (L.take 12) 10031 13 1 6 vL16_12 = result16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_0 : Dense.pack L 10031 13 1 6 0 = result16 :=
  Dense.first (count := 12) qL16_12 pL16_0

private noncomputable def vR16_168 : Nat :=
  sevenBlock! R 10031 13 1 6 168 11 0

private theorem qR16_168 : Dense.pack (R.drop 168) 10031 13 1 6 0 = vR16_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR16_156 : Nat :=
  sevenBlock! R 10031 13 1 6 156 12 vR16_168

private theorem pR16_156 :
    Dense.pack ((R.drop 156).take 12) 10031 13 1 6 vR16_168 = vR16_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_156 : Dense.pack (R.drop 156) 10031 13 1 6 0 = vR16_156 :=
  Dense.suffix (start := 156) (count := 12) qR16_168 pR16_156

private noncomputable def vR16_144 : Nat :=
  sevenBlock! R 10031 13 1 6 144 12 vR16_156

private theorem pR16_144 :
    Dense.pack ((R.drop 144).take 12) 10031 13 1 6 vR16_156 = vR16_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_144 : Dense.pack (R.drop 144) 10031 13 1 6 0 = vR16_144 :=
  Dense.suffix (start := 144) (count := 12) qR16_156 pR16_144

private noncomputable def vR16_132 : Nat :=
  sevenBlock! R 10031 13 1 6 132 12 vR16_144

private theorem pR16_132 :
    Dense.pack ((R.drop 132).take 12) 10031 13 1 6 vR16_144 = vR16_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_132 : Dense.pack (R.drop 132) 10031 13 1 6 0 = vR16_132 :=
  Dense.suffix (start := 132) (count := 12) qR16_144 pR16_132

private noncomputable def vR16_120 : Nat :=
  sevenBlock! R 10031 13 1 6 120 12 vR16_132

private theorem pR16_120 :
    Dense.pack ((R.drop 120).take 12) 10031 13 1 6 vR16_132 = vR16_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_120 : Dense.pack (R.drop 120) 10031 13 1 6 0 = vR16_120 :=
  Dense.suffix (start := 120) (count := 12) qR16_132 pR16_120

private noncomputable def vR16_108 : Nat :=
  sevenBlock! R 10031 13 1 6 108 12 vR16_120

private theorem pR16_108 :
    Dense.pack ((R.drop 108).take 12) 10031 13 1 6 vR16_120 = vR16_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_108 : Dense.pack (R.drop 108) 10031 13 1 6 0 = vR16_108 :=
  Dense.suffix (start := 108) (count := 12) qR16_120 pR16_108

private noncomputable def vR16_96 : Nat :=
  sevenBlock! R 10031 13 1 6 96 12 vR16_108

private theorem pR16_96 :
    Dense.pack ((R.drop 96).take 12) 10031 13 1 6 vR16_108 = vR16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_96 : Dense.pack (R.drop 96) 10031 13 1 6 0 = vR16_96 :=
  Dense.suffix (start := 96) (count := 12) qR16_108 pR16_96

private noncomputable def vR16_84 : Nat :=
  sevenBlock! R 10031 13 1 6 84 12 vR16_96

private theorem pR16_84 :
    Dense.pack ((R.drop 84).take 12) 10031 13 1 6 vR16_96 = vR16_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_84 : Dense.pack (R.drop 84) 10031 13 1 6 0 = vR16_84 :=
  Dense.suffix (start := 84) (count := 12) qR16_96 pR16_84

private noncomputable def vR16_72 : Nat :=
  sevenBlock! R 10031 13 1 6 72 12 vR16_84

private theorem pR16_72 :
    Dense.pack ((R.drop 72).take 12) 10031 13 1 6 vR16_84 = vR16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_72 : Dense.pack (R.drop 72) 10031 13 1 6 0 = vR16_72 :=
  Dense.suffix (start := 72) (count := 12) qR16_84 pR16_72

private noncomputable def vR16_60 : Nat :=
  sevenBlock! R 10031 13 1 6 60 12 vR16_72

private theorem pR16_60 :
    Dense.pack ((R.drop 60).take 12) 10031 13 1 6 vR16_72 = vR16_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_60 : Dense.pack (R.drop 60) 10031 13 1 6 0 = vR16_60 :=
  Dense.suffix (start := 60) (count := 12) qR16_72 pR16_60

private noncomputable def vR16_48 : Nat :=
  sevenBlock! R 10031 13 1 6 48 12 vR16_60

private theorem pR16_48 :
    Dense.pack ((R.drop 48).take 12) 10031 13 1 6 vR16_60 = vR16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_48 : Dense.pack (R.drop 48) 10031 13 1 6 0 = vR16_48 :=
  Dense.suffix (start := 48) (count := 12) qR16_60 pR16_48

private noncomputable def vR16_36 : Nat :=
  sevenBlock! R 10031 13 1 6 36 12 vR16_48

private theorem pR16_36 :
    Dense.pack ((R.drop 36).take 12) 10031 13 1 6 vR16_48 = vR16_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_36 : Dense.pack (R.drop 36) 10031 13 1 6 0 = vR16_36 :=
  Dense.suffix (start := 36) (count := 12) qR16_48 pR16_36

private noncomputable def vR16_24 : Nat :=
  sevenBlock! R 10031 13 1 6 24 12 vR16_36

private theorem pR16_24 :
    Dense.pack ((R.drop 24).take 12) 10031 13 1 6 vR16_36 = vR16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_24 : Dense.pack (R.drop 24) 10031 13 1 6 0 = vR16_24 :=
  Dense.suffix (start := 24) (count := 12) qR16_36 pR16_24

private noncomputable def vR16_12 : Nat :=
  sevenBlock! R 10031 13 1 6 12 12 vR16_24

private theorem pR16_12 :
    Dense.pack ((R.drop 12).take 12) 10031 13 1 6 vR16_24 = vR16_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_12 : Dense.pack (R.drop 12) 10031 13 1 6 0 = vR16_12 :=
  Dense.suffix (start := 12) (count := 12) qR16_24 pR16_12

private theorem pR16_0 :
    Dense.pack (R.take 12) 10031 13 1 6 vR16_12 = result16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_0 : Dense.pack R 10031 13 1 6 0 = result16 :=
  Dense.first (count := 12) qR16_12 pR16_0

theorem lightA16 : Dense.widePack L 10031 13 1 6 0 = Dense.widePack R 10031 13 1 6 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL16_0,qR16_0]

end Erdos699.Peaks.Eight.Ord0431.P178
