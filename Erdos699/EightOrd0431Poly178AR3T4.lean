module

public import Erdos699.EightOrd0431Poly178AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (3, 4) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.P178
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL34_176 : Nat :=
  sevenBlock! L 10031 44 3 4 176 3 0

private theorem qL34_176 : Dense.pack (L.drop 176) 10031 44 3 4 0 = vL34_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL34_168 : Nat :=
  sevenBlock! L 10031 44 3 4 168 8 vL34_176

private theorem pL34_168 :
    Dense.pack ((L.drop 168).take 8) 10031 44 3 4 vL34_176 = vL34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_168 : Dense.pack (L.drop 168) 10031 44 3 4 0 = vL34_168 :=
  Dense.suffix (start := 168) (count := 8) qL34_176 pL34_168

private noncomputable def vL34_160 : Nat :=
  sevenBlock! L 10031 44 3 4 160 8 vL34_168

private theorem pL34_160 :
    Dense.pack ((L.drop 160).take 8) 10031 44 3 4 vL34_168 = vL34_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_160 : Dense.pack (L.drop 160) 10031 44 3 4 0 = vL34_160 :=
  Dense.suffix (start := 160) (count := 8) qL34_168 pL34_160

private noncomputable def vL34_152 : Nat :=
  sevenBlock! L 10031 44 3 4 152 8 vL34_160

private theorem pL34_152 :
    Dense.pack ((L.drop 152).take 8) 10031 44 3 4 vL34_160 = vL34_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_152 : Dense.pack (L.drop 152) 10031 44 3 4 0 = vL34_152 :=
  Dense.suffix (start := 152) (count := 8) qL34_160 pL34_152

private noncomputable def vL34_144 : Nat :=
  sevenBlock! L 10031 44 3 4 144 8 vL34_152

private theorem pL34_144 :
    Dense.pack ((L.drop 144).take 8) 10031 44 3 4 vL34_152 = vL34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_144 : Dense.pack (L.drop 144) 10031 44 3 4 0 = vL34_144 :=
  Dense.suffix (start := 144) (count := 8) qL34_152 pL34_144

private noncomputable def vL34_136 : Nat :=
  sevenBlock! L 10031 44 3 4 136 8 vL34_144

private theorem pL34_136 :
    Dense.pack ((L.drop 136).take 8) 10031 44 3 4 vL34_144 = vL34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_136 : Dense.pack (L.drop 136) 10031 44 3 4 0 = vL34_136 :=
  Dense.suffix (start := 136) (count := 8) qL34_144 pL34_136

private noncomputable def vL34_128 : Nat :=
  sevenBlock! L 10031 44 3 4 128 8 vL34_136

private theorem pL34_128 :
    Dense.pack ((L.drop 128).take 8) 10031 44 3 4 vL34_136 = vL34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_128 : Dense.pack (L.drop 128) 10031 44 3 4 0 = vL34_128 :=
  Dense.suffix (start := 128) (count := 8) qL34_136 pL34_128

private noncomputable def vL34_120 : Nat :=
  sevenBlock! L 10031 44 3 4 120 8 vL34_128

private theorem pL34_120 :
    Dense.pack ((L.drop 120).take 8) 10031 44 3 4 vL34_128 = vL34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_120 : Dense.pack (L.drop 120) 10031 44 3 4 0 = vL34_120 :=
  Dense.suffix (start := 120) (count := 8) qL34_128 pL34_120

private noncomputable def vL34_112 : Nat :=
  sevenBlock! L 10031 44 3 4 112 8 vL34_120

private theorem pL34_112 :
    Dense.pack ((L.drop 112).take 8) 10031 44 3 4 vL34_120 = vL34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_112 : Dense.pack (L.drop 112) 10031 44 3 4 0 = vL34_112 :=
  Dense.suffix (start := 112) (count := 8) qL34_120 pL34_112

private noncomputable def vL34_104 : Nat :=
  sevenBlock! L 10031 44 3 4 104 8 vL34_112

private theorem pL34_104 :
    Dense.pack ((L.drop 104).take 8) 10031 44 3 4 vL34_112 = vL34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_104 : Dense.pack (L.drop 104) 10031 44 3 4 0 = vL34_104 :=
  Dense.suffix (start := 104) (count := 8) qL34_112 pL34_104

private noncomputable def vL34_96 : Nat :=
  sevenBlock! L 10031 44 3 4 96 8 vL34_104

private theorem pL34_96 :
    Dense.pack ((L.drop 96).take 8) 10031 44 3 4 vL34_104 = vL34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_96 : Dense.pack (L.drop 96) 10031 44 3 4 0 = vL34_96 :=
  Dense.suffix (start := 96) (count := 8) qL34_104 pL34_96

private noncomputable def vL34_88 : Nat :=
  sevenBlock! L 10031 44 3 4 88 8 vL34_96

private theorem pL34_88 :
    Dense.pack ((L.drop 88).take 8) 10031 44 3 4 vL34_96 = vL34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_88 : Dense.pack (L.drop 88) 10031 44 3 4 0 = vL34_88 :=
  Dense.suffix (start := 88) (count := 8) qL34_96 pL34_88

private noncomputable def vL34_80 : Nat :=
  sevenBlock! L 10031 44 3 4 80 8 vL34_88

private theorem pL34_80 :
    Dense.pack ((L.drop 80).take 8) 10031 44 3 4 vL34_88 = vL34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_80 : Dense.pack (L.drop 80) 10031 44 3 4 0 = vL34_80 :=
  Dense.suffix (start := 80) (count := 8) qL34_88 pL34_80

private noncomputable def vL34_72 : Nat :=
  sevenBlock! L 10031 44 3 4 72 8 vL34_80

private theorem pL34_72 :
    Dense.pack ((L.drop 72).take 8) 10031 44 3 4 vL34_80 = vL34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_72 : Dense.pack (L.drop 72) 10031 44 3 4 0 = vL34_72 :=
  Dense.suffix (start := 72) (count := 8) qL34_80 pL34_72

private noncomputable def vL34_64 : Nat :=
  sevenBlock! L 10031 44 3 4 64 8 vL34_72

private theorem pL34_64 :
    Dense.pack ((L.drop 64).take 8) 10031 44 3 4 vL34_72 = vL34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_64 : Dense.pack (L.drop 64) 10031 44 3 4 0 = vL34_64 :=
  Dense.suffix (start := 64) (count := 8) qL34_72 pL34_64

private noncomputable def vL34_56 : Nat :=
  sevenBlock! L 10031 44 3 4 56 8 vL34_64

private theorem pL34_56 :
    Dense.pack ((L.drop 56).take 8) 10031 44 3 4 vL34_64 = vL34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_56 : Dense.pack (L.drop 56) 10031 44 3 4 0 = vL34_56 :=
  Dense.suffix (start := 56) (count := 8) qL34_64 pL34_56

private noncomputable def vL34_48 : Nat :=
  sevenBlock! L 10031 44 3 4 48 8 vL34_56

private theorem pL34_48 :
    Dense.pack ((L.drop 48).take 8) 10031 44 3 4 vL34_56 = vL34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_48 : Dense.pack (L.drop 48) 10031 44 3 4 0 = vL34_48 :=
  Dense.suffix (start := 48) (count := 8) qL34_56 pL34_48

private noncomputable def vL34_40 : Nat :=
  sevenBlock! L 10031 44 3 4 40 8 vL34_48

private theorem pL34_40 :
    Dense.pack ((L.drop 40).take 8) 10031 44 3 4 vL34_48 = vL34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_40 : Dense.pack (L.drop 40) 10031 44 3 4 0 = vL34_40 :=
  Dense.suffix (start := 40) (count := 8) qL34_48 pL34_40

private noncomputable def vL34_32 : Nat :=
  sevenBlock! L 10031 44 3 4 32 8 vL34_40

private theorem pL34_32 :
    Dense.pack ((L.drop 32).take 8) 10031 44 3 4 vL34_40 = vL34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_32 : Dense.pack (L.drop 32) 10031 44 3 4 0 = vL34_32 :=
  Dense.suffix (start := 32) (count := 8) qL34_40 pL34_32

private noncomputable def vL34_24 : Nat :=
  sevenBlock! L 10031 44 3 4 24 8 vL34_32

private theorem pL34_24 :
    Dense.pack ((L.drop 24).take 8) 10031 44 3 4 vL34_32 = vL34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_24 : Dense.pack (L.drop 24) 10031 44 3 4 0 = vL34_24 :=
  Dense.suffix (start := 24) (count := 8) qL34_32 pL34_24

private noncomputable def vL34_16 : Nat :=
  sevenBlock! L 10031 44 3 4 16 8 vL34_24

private theorem pL34_16 :
    Dense.pack ((L.drop 16).take 8) 10031 44 3 4 vL34_24 = vL34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_16 : Dense.pack (L.drop 16) 10031 44 3 4 0 = vL34_16 :=
  Dense.suffix (start := 16) (count := 8) qL34_24 pL34_16

private noncomputable def vL34_8 : Nat :=
  sevenBlock! L 10031 44 3 4 8 8 vL34_16

private theorem pL34_8 :
    Dense.pack ((L.drop 8).take 8) 10031 44 3 4 vL34_16 = vL34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_8 : Dense.pack (L.drop 8) 10031 44 3 4 0 = vL34_8 :=
  Dense.suffix (start := 8) (count := 8) qL34_16 pL34_8

private noncomputable def result34 : Nat :=
  sevenBlock! L 10031 44 3 4 0 8 vL34_8

private theorem pL34_0 :
    Dense.pack (L.take 8) 10031 44 3 4 vL34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_0 : Dense.pack L 10031 44 3 4 0 = result34 :=
  Dense.first (count := 8) qL34_8 pL34_0

private noncomputable def vR34_176 : Nat :=
  sevenBlock! R 10031 44 3 4 176 3 0

private theorem qR34_176 : Dense.pack (R.drop 176) 10031 44 3 4 0 = vR34_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR34_168 : Nat :=
  sevenBlock! R 10031 44 3 4 168 8 vR34_176

private theorem pR34_168 :
    Dense.pack ((R.drop 168).take 8) 10031 44 3 4 vR34_176 = vR34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_168 : Dense.pack (R.drop 168) 10031 44 3 4 0 = vR34_168 :=
  Dense.suffix (start := 168) (count := 8) qR34_176 pR34_168

private noncomputable def vR34_160 : Nat :=
  sevenBlock! R 10031 44 3 4 160 8 vR34_168

private theorem pR34_160 :
    Dense.pack ((R.drop 160).take 8) 10031 44 3 4 vR34_168 = vR34_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_160 : Dense.pack (R.drop 160) 10031 44 3 4 0 = vR34_160 :=
  Dense.suffix (start := 160) (count := 8) qR34_168 pR34_160

private noncomputable def vR34_152 : Nat :=
  sevenBlock! R 10031 44 3 4 152 8 vR34_160

private theorem pR34_152 :
    Dense.pack ((R.drop 152).take 8) 10031 44 3 4 vR34_160 = vR34_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_152 : Dense.pack (R.drop 152) 10031 44 3 4 0 = vR34_152 :=
  Dense.suffix (start := 152) (count := 8) qR34_160 pR34_152

private noncomputable def vR34_144 : Nat :=
  sevenBlock! R 10031 44 3 4 144 8 vR34_152

private theorem pR34_144 :
    Dense.pack ((R.drop 144).take 8) 10031 44 3 4 vR34_152 = vR34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_144 : Dense.pack (R.drop 144) 10031 44 3 4 0 = vR34_144 :=
  Dense.suffix (start := 144) (count := 8) qR34_152 pR34_144

private noncomputable def vR34_136 : Nat :=
  sevenBlock! R 10031 44 3 4 136 8 vR34_144

private theorem pR34_136 :
    Dense.pack ((R.drop 136).take 8) 10031 44 3 4 vR34_144 = vR34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_136 : Dense.pack (R.drop 136) 10031 44 3 4 0 = vR34_136 :=
  Dense.suffix (start := 136) (count := 8) qR34_144 pR34_136

private noncomputable def vR34_128 : Nat :=
  sevenBlock! R 10031 44 3 4 128 8 vR34_136

private theorem pR34_128 :
    Dense.pack ((R.drop 128).take 8) 10031 44 3 4 vR34_136 = vR34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_128 : Dense.pack (R.drop 128) 10031 44 3 4 0 = vR34_128 :=
  Dense.suffix (start := 128) (count := 8) qR34_136 pR34_128

private noncomputable def vR34_120 : Nat :=
  sevenBlock! R 10031 44 3 4 120 8 vR34_128

private theorem pR34_120 :
    Dense.pack ((R.drop 120).take 8) 10031 44 3 4 vR34_128 = vR34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_120 : Dense.pack (R.drop 120) 10031 44 3 4 0 = vR34_120 :=
  Dense.suffix (start := 120) (count := 8) qR34_128 pR34_120

private noncomputable def vR34_112 : Nat :=
  sevenBlock! R 10031 44 3 4 112 8 vR34_120

private theorem pR34_112 :
    Dense.pack ((R.drop 112).take 8) 10031 44 3 4 vR34_120 = vR34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_112 : Dense.pack (R.drop 112) 10031 44 3 4 0 = vR34_112 :=
  Dense.suffix (start := 112) (count := 8) qR34_120 pR34_112

private noncomputable def vR34_104 : Nat :=
  sevenBlock! R 10031 44 3 4 104 8 vR34_112

private theorem pR34_104 :
    Dense.pack ((R.drop 104).take 8) 10031 44 3 4 vR34_112 = vR34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_104 : Dense.pack (R.drop 104) 10031 44 3 4 0 = vR34_104 :=
  Dense.suffix (start := 104) (count := 8) qR34_112 pR34_104

private noncomputable def vR34_96 : Nat :=
  sevenBlock! R 10031 44 3 4 96 8 vR34_104

private theorem pR34_96 :
    Dense.pack ((R.drop 96).take 8) 10031 44 3 4 vR34_104 = vR34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_96 : Dense.pack (R.drop 96) 10031 44 3 4 0 = vR34_96 :=
  Dense.suffix (start := 96) (count := 8) qR34_104 pR34_96

private noncomputable def vR34_88 : Nat :=
  sevenBlock! R 10031 44 3 4 88 8 vR34_96

private theorem pR34_88 :
    Dense.pack ((R.drop 88).take 8) 10031 44 3 4 vR34_96 = vR34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_88 : Dense.pack (R.drop 88) 10031 44 3 4 0 = vR34_88 :=
  Dense.suffix (start := 88) (count := 8) qR34_96 pR34_88

private noncomputable def vR34_80 : Nat :=
  sevenBlock! R 10031 44 3 4 80 8 vR34_88

private theorem pR34_80 :
    Dense.pack ((R.drop 80).take 8) 10031 44 3 4 vR34_88 = vR34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_80 : Dense.pack (R.drop 80) 10031 44 3 4 0 = vR34_80 :=
  Dense.suffix (start := 80) (count := 8) qR34_88 pR34_80

private noncomputable def vR34_72 : Nat :=
  sevenBlock! R 10031 44 3 4 72 8 vR34_80

private theorem pR34_72 :
    Dense.pack ((R.drop 72).take 8) 10031 44 3 4 vR34_80 = vR34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_72 : Dense.pack (R.drop 72) 10031 44 3 4 0 = vR34_72 :=
  Dense.suffix (start := 72) (count := 8) qR34_80 pR34_72

private noncomputable def vR34_64 : Nat :=
  sevenBlock! R 10031 44 3 4 64 8 vR34_72

private theorem pR34_64 :
    Dense.pack ((R.drop 64).take 8) 10031 44 3 4 vR34_72 = vR34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_64 : Dense.pack (R.drop 64) 10031 44 3 4 0 = vR34_64 :=
  Dense.suffix (start := 64) (count := 8) qR34_72 pR34_64

private noncomputable def vR34_56 : Nat :=
  sevenBlock! R 10031 44 3 4 56 8 vR34_64

private theorem pR34_56 :
    Dense.pack ((R.drop 56).take 8) 10031 44 3 4 vR34_64 = vR34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_56 : Dense.pack (R.drop 56) 10031 44 3 4 0 = vR34_56 :=
  Dense.suffix (start := 56) (count := 8) qR34_64 pR34_56

private noncomputable def vR34_48 : Nat :=
  sevenBlock! R 10031 44 3 4 48 8 vR34_56

private theorem pR34_48 :
    Dense.pack ((R.drop 48).take 8) 10031 44 3 4 vR34_56 = vR34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_48 : Dense.pack (R.drop 48) 10031 44 3 4 0 = vR34_48 :=
  Dense.suffix (start := 48) (count := 8) qR34_56 pR34_48

private noncomputable def vR34_40 : Nat :=
  sevenBlock! R 10031 44 3 4 40 8 vR34_48

private theorem pR34_40 :
    Dense.pack ((R.drop 40).take 8) 10031 44 3 4 vR34_48 = vR34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_40 : Dense.pack (R.drop 40) 10031 44 3 4 0 = vR34_40 :=
  Dense.suffix (start := 40) (count := 8) qR34_48 pR34_40

private noncomputable def vR34_32 : Nat :=
  sevenBlock! R 10031 44 3 4 32 8 vR34_40

private theorem pR34_32 :
    Dense.pack ((R.drop 32).take 8) 10031 44 3 4 vR34_40 = vR34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_32 : Dense.pack (R.drop 32) 10031 44 3 4 0 = vR34_32 :=
  Dense.suffix (start := 32) (count := 8) qR34_40 pR34_32

private noncomputable def vR34_24 : Nat :=
  sevenBlock! R 10031 44 3 4 24 8 vR34_32

private theorem pR34_24 :
    Dense.pack ((R.drop 24).take 8) 10031 44 3 4 vR34_32 = vR34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_24 : Dense.pack (R.drop 24) 10031 44 3 4 0 = vR34_24 :=
  Dense.suffix (start := 24) (count := 8) qR34_32 pR34_24

private noncomputable def vR34_16 : Nat :=
  sevenBlock! R 10031 44 3 4 16 8 vR34_24

private theorem pR34_16 :
    Dense.pack ((R.drop 16).take 8) 10031 44 3 4 vR34_24 = vR34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_16 : Dense.pack (R.drop 16) 10031 44 3 4 0 = vR34_16 :=
  Dense.suffix (start := 16) (count := 8) qR34_24 pR34_16

private noncomputable def vR34_8 : Nat :=
  sevenBlock! R 10031 44 3 4 8 8 vR34_16

private theorem pR34_8 :
    Dense.pack ((R.drop 8).take 8) 10031 44 3 4 vR34_16 = vR34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_8 : Dense.pack (R.drop 8) 10031 44 3 4 0 = vR34_8 :=
  Dense.suffix (start := 8) (count := 8) qR34_16 pR34_8

private theorem pR34_0 :
    Dense.pack (R.take 8) 10031 44 3 4 vR34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_0 : Dense.pack R 10031 44 3 4 0 = result34 :=
  Dense.first (count := 8) qR34_8 pR34_0

theorem verifyA34 : Dense.widePack L 10031 44 3 4 0 = Dense.widePack R 10031 44 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL34_0,qR34_0]

end Erdos699.Peaks.Eight.Ord0431.P178
