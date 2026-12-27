module

public import Erdos699.EightOrd0431Poly178AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (4, 3) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.P178
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL43_176 : Nat :=
  sevenBlock! L 10031 44 4 3 176 3 0

private theorem qL43_176 : Dense.pack (L.drop 176) 10031 44 4 3 0 = vL43_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL43_168 : Nat :=
  sevenBlock! L 10031 44 4 3 168 8 vL43_176

private theorem pL43_168 :
    Dense.pack ((L.drop 168).take 8) 10031 44 4 3 vL43_176 = vL43_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_168 : Dense.pack (L.drop 168) 10031 44 4 3 0 = vL43_168 :=
  Dense.suffix (start := 168) (count := 8) qL43_176 pL43_168

private noncomputable def vL43_160 : Nat :=
  sevenBlock! L 10031 44 4 3 160 8 vL43_168

private theorem pL43_160 :
    Dense.pack ((L.drop 160).take 8) 10031 44 4 3 vL43_168 = vL43_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_160 : Dense.pack (L.drop 160) 10031 44 4 3 0 = vL43_160 :=
  Dense.suffix (start := 160) (count := 8) qL43_168 pL43_160

private noncomputable def vL43_152 : Nat :=
  sevenBlock! L 10031 44 4 3 152 8 vL43_160

private theorem pL43_152 :
    Dense.pack ((L.drop 152).take 8) 10031 44 4 3 vL43_160 = vL43_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_152 : Dense.pack (L.drop 152) 10031 44 4 3 0 = vL43_152 :=
  Dense.suffix (start := 152) (count := 8) qL43_160 pL43_152

private noncomputable def vL43_144 : Nat :=
  sevenBlock! L 10031 44 4 3 144 8 vL43_152

private theorem pL43_144 :
    Dense.pack ((L.drop 144).take 8) 10031 44 4 3 vL43_152 = vL43_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_144 : Dense.pack (L.drop 144) 10031 44 4 3 0 = vL43_144 :=
  Dense.suffix (start := 144) (count := 8) qL43_152 pL43_144

private noncomputable def vL43_136 : Nat :=
  sevenBlock! L 10031 44 4 3 136 8 vL43_144

private theorem pL43_136 :
    Dense.pack ((L.drop 136).take 8) 10031 44 4 3 vL43_144 = vL43_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_136 : Dense.pack (L.drop 136) 10031 44 4 3 0 = vL43_136 :=
  Dense.suffix (start := 136) (count := 8) qL43_144 pL43_136

private noncomputable def vL43_128 : Nat :=
  sevenBlock! L 10031 44 4 3 128 8 vL43_136

private theorem pL43_128 :
    Dense.pack ((L.drop 128).take 8) 10031 44 4 3 vL43_136 = vL43_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_128 : Dense.pack (L.drop 128) 10031 44 4 3 0 = vL43_128 :=
  Dense.suffix (start := 128) (count := 8) qL43_136 pL43_128

private noncomputable def vL43_120 : Nat :=
  sevenBlock! L 10031 44 4 3 120 8 vL43_128

private theorem pL43_120 :
    Dense.pack ((L.drop 120).take 8) 10031 44 4 3 vL43_128 = vL43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_120 : Dense.pack (L.drop 120) 10031 44 4 3 0 = vL43_120 :=
  Dense.suffix (start := 120) (count := 8) qL43_128 pL43_120

private noncomputable def vL43_112 : Nat :=
  sevenBlock! L 10031 44 4 3 112 8 vL43_120

private theorem pL43_112 :
    Dense.pack ((L.drop 112).take 8) 10031 44 4 3 vL43_120 = vL43_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_112 : Dense.pack (L.drop 112) 10031 44 4 3 0 = vL43_112 :=
  Dense.suffix (start := 112) (count := 8) qL43_120 pL43_112

private noncomputable def vL43_104 : Nat :=
  sevenBlock! L 10031 44 4 3 104 8 vL43_112

private theorem pL43_104 :
    Dense.pack ((L.drop 104).take 8) 10031 44 4 3 vL43_112 = vL43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_104 : Dense.pack (L.drop 104) 10031 44 4 3 0 = vL43_104 :=
  Dense.suffix (start := 104) (count := 8) qL43_112 pL43_104

private noncomputable def vL43_96 : Nat :=
  sevenBlock! L 10031 44 4 3 96 8 vL43_104

private theorem pL43_96 :
    Dense.pack ((L.drop 96).take 8) 10031 44 4 3 vL43_104 = vL43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_96 : Dense.pack (L.drop 96) 10031 44 4 3 0 = vL43_96 :=
  Dense.suffix (start := 96) (count := 8) qL43_104 pL43_96

private noncomputable def vL43_88 : Nat :=
  sevenBlock! L 10031 44 4 3 88 8 vL43_96

private theorem pL43_88 :
    Dense.pack ((L.drop 88).take 8) 10031 44 4 3 vL43_96 = vL43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_88 : Dense.pack (L.drop 88) 10031 44 4 3 0 = vL43_88 :=
  Dense.suffix (start := 88) (count := 8) qL43_96 pL43_88

private noncomputable def vL43_80 : Nat :=
  sevenBlock! L 10031 44 4 3 80 8 vL43_88

private theorem pL43_80 :
    Dense.pack ((L.drop 80).take 8) 10031 44 4 3 vL43_88 = vL43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_80 : Dense.pack (L.drop 80) 10031 44 4 3 0 = vL43_80 :=
  Dense.suffix (start := 80) (count := 8) qL43_88 pL43_80

private noncomputable def vL43_72 : Nat :=
  sevenBlock! L 10031 44 4 3 72 8 vL43_80

private theorem pL43_72 :
    Dense.pack ((L.drop 72).take 8) 10031 44 4 3 vL43_80 = vL43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_72 : Dense.pack (L.drop 72) 10031 44 4 3 0 = vL43_72 :=
  Dense.suffix (start := 72) (count := 8) qL43_80 pL43_72

private noncomputable def vL43_64 : Nat :=
  sevenBlock! L 10031 44 4 3 64 8 vL43_72

private theorem pL43_64 :
    Dense.pack ((L.drop 64).take 8) 10031 44 4 3 vL43_72 = vL43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_64 : Dense.pack (L.drop 64) 10031 44 4 3 0 = vL43_64 :=
  Dense.suffix (start := 64) (count := 8) qL43_72 pL43_64

private noncomputable def vL43_56 : Nat :=
  sevenBlock! L 10031 44 4 3 56 8 vL43_64

private theorem pL43_56 :
    Dense.pack ((L.drop 56).take 8) 10031 44 4 3 vL43_64 = vL43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_56 : Dense.pack (L.drop 56) 10031 44 4 3 0 = vL43_56 :=
  Dense.suffix (start := 56) (count := 8) qL43_64 pL43_56

private noncomputable def vL43_48 : Nat :=
  sevenBlock! L 10031 44 4 3 48 8 vL43_56

private theorem pL43_48 :
    Dense.pack ((L.drop 48).take 8) 10031 44 4 3 vL43_56 = vL43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_48 : Dense.pack (L.drop 48) 10031 44 4 3 0 = vL43_48 :=
  Dense.suffix (start := 48) (count := 8) qL43_56 pL43_48

private noncomputable def vL43_40 : Nat :=
  sevenBlock! L 10031 44 4 3 40 8 vL43_48

private theorem pL43_40 :
    Dense.pack ((L.drop 40).take 8) 10031 44 4 3 vL43_48 = vL43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_40 : Dense.pack (L.drop 40) 10031 44 4 3 0 = vL43_40 :=
  Dense.suffix (start := 40) (count := 8) qL43_48 pL43_40

private noncomputable def vL43_32 : Nat :=
  sevenBlock! L 10031 44 4 3 32 8 vL43_40

private theorem pL43_32 :
    Dense.pack ((L.drop 32).take 8) 10031 44 4 3 vL43_40 = vL43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_32 : Dense.pack (L.drop 32) 10031 44 4 3 0 = vL43_32 :=
  Dense.suffix (start := 32) (count := 8) qL43_40 pL43_32

private noncomputable def vL43_24 : Nat :=
  sevenBlock! L 10031 44 4 3 24 8 vL43_32

private theorem pL43_24 :
    Dense.pack ((L.drop 24).take 8) 10031 44 4 3 vL43_32 = vL43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_24 : Dense.pack (L.drop 24) 10031 44 4 3 0 = vL43_24 :=
  Dense.suffix (start := 24) (count := 8) qL43_32 pL43_24

private noncomputable def vL43_16 : Nat :=
  sevenBlock! L 10031 44 4 3 16 8 vL43_24

private theorem pL43_16 :
    Dense.pack ((L.drop 16).take 8) 10031 44 4 3 vL43_24 = vL43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_16 : Dense.pack (L.drop 16) 10031 44 4 3 0 = vL43_16 :=
  Dense.suffix (start := 16) (count := 8) qL43_24 pL43_16

private noncomputable def vL43_8 : Nat :=
  sevenBlock! L 10031 44 4 3 8 8 vL43_16

private theorem pL43_8 :
    Dense.pack ((L.drop 8).take 8) 10031 44 4 3 vL43_16 = vL43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_8 : Dense.pack (L.drop 8) 10031 44 4 3 0 = vL43_8 :=
  Dense.suffix (start := 8) (count := 8) qL43_16 pL43_8

private noncomputable def result43 : Nat :=
  sevenBlock! L 10031 44 4 3 0 8 vL43_8

private theorem pL43_0 :
    Dense.pack (L.take 8) 10031 44 4 3 vL43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_0 : Dense.pack L 10031 44 4 3 0 = result43 :=
  Dense.first (count := 8) qL43_8 pL43_0

private noncomputable def vR43_176 : Nat :=
  sevenBlock! R 10031 44 4 3 176 3 0

private theorem qR43_176 : Dense.pack (R.drop 176) 10031 44 4 3 0 = vR43_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR43_168 : Nat :=
  sevenBlock! R 10031 44 4 3 168 8 vR43_176

private theorem pR43_168 :
    Dense.pack ((R.drop 168).take 8) 10031 44 4 3 vR43_176 = vR43_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_168 : Dense.pack (R.drop 168) 10031 44 4 3 0 = vR43_168 :=
  Dense.suffix (start := 168) (count := 8) qR43_176 pR43_168

private noncomputable def vR43_160 : Nat :=
  sevenBlock! R 10031 44 4 3 160 8 vR43_168

private theorem pR43_160 :
    Dense.pack ((R.drop 160).take 8) 10031 44 4 3 vR43_168 = vR43_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_160 : Dense.pack (R.drop 160) 10031 44 4 3 0 = vR43_160 :=
  Dense.suffix (start := 160) (count := 8) qR43_168 pR43_160

private noncomputable def vR43_152 : Nat :=
  sevenBlock! R 10031 44 4 3 152 8 vR43_160

private theorem pR43_152 :
    Dense.pack ((R.drop 152).take 8) 10031 44 4 3 vR43_160 = vR43_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_152 : Dense.pack (R.drop 152) 10031 44 4 3 0 = vR43_152 :=
  Dense.suffix (start := 152) (count := 8) qR43_160 pR43_152

private noncomputable def vR43_144 : Nat :=
  sevenBlock! R 10031 44 4 3 144 8 vR43_152

private theorem pR43_144 :
    Dense.pack ((R.drop 144).take 8) 10031 44 4 3 vR43_152 = vR43_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_144 : Dense.pack (R.drop 144) 10031 44 4 3 0 = vR43_144 :=
  Dense.suffix (start := 144) (count := 8) qR43_152 pR43_144

private noncomputable def vR43_136 : Nat :=
  sevenBlock! R 10031 44 4 3 136 8 vR43_144

private theorem pR43_136 :
    Dense.pack ((R.drop 136).take 8) 10031 44 4 3 vR43_144 = vR43_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_136 : Dense.pack (R.drop 136) 10031 44 4 3 0 = vR43_136 :=
  Dense.suffix (start := 136) (count := 8) qR43_144 pR43_136

private noncomputable def vR43_128 : Nat :=
  sevenBlock! R 10031 44 4 3 128 8 vR43_136

private theorem pR43_128 :
    Dense.pack ((R.drop 128).take 8) 10031 44 4 3 vR43_136 = vR43_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_128 : Dense.pack (R.drop 128) 10031 44 4 3 0 = vR43_128 :=
  Dense.suffix (start := 128) (count := 8) qR43_136 pR43_128

private noncomputable def vR43_120 : Nat :=
  sevenBlock! R 10031 44 4 3 120 8 vR43_128

private theorem pR43_120 :
    Dense.pack ((R.drop 120).take 8) 10031 44 4 3 vR43_128 = vR43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_120 : Dense.pack (R.drop 120) 10031 44 4 3 0 = vR43_120 :=
  Dense.suffix (start := 120) (count := 8) qR43_128 pR43_120

private noncomputable def vR43_112 : Nat :=
  sevenBlock! R 10031 44 4 3 112 8 vR43_120

private theorem pR43_112 :
    Dense.pack ((R.drop 112).take 8) 10031 44 4 3 vR43_120 = vR43_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_112 : Dense.pack (R.drop 112) 10031 44 4 3 0 = vR43_112 :=
  Dense.suffix (start := 112) (count := 8) qR43_120 pR43_112

private noncomputable def vR43_104 : Nat :=
  sevenBlock! R 10031 44 4 3 104 8 vR43_112

private theorem pR43_104 :
    Dense.pack ((R.drop 104).take 8) 10031 44 4 3 vR43_112 = vR43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_104 : Dense.pack (R.drop 104) 10031 44 4 3 0 = vR43_104 :=
  Dense.suffix (start := 104) (count := 8) qR43_112 pR43_104

private noncomputable def vR43_96 : Nat :=
  sevenBlock! R 10031 44 4 3 96 8 vR43_104

private theorem pR43_96 :
    Dense.pack ((R.drop 96).take 8) 10031 44 4 3 vR43_104 = vR43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_96 : Dense.pack (R.drop 96) 10031 44 4 3 0 = vR43_96 :=
  Dense.suffix (start := 96) (count := 8) qR43_104 pR43_96

private noncomputable def vR43_88 : Nat :=
  sevenBlock! R 10031 44 4 3 88 8 vR43_96

private theorem pR43_88 :
    Dense.pack ((R.drop 88).take 8) 10031 44 4 3 vR43_96 = vR43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_88 : Dense.pack (R.drop 88) 10031 44 4 3 0 = vR43_88 :=
  Dense.suffix (start := 88) (count := 8) qR43_96 pR43_88

private noncomputable def vR43_80 : Nat :=
  sevenBlock! R 10031 44 4 3 80 8 vR43_88

private theorem pR43_80 :
    Dense.pack ((R.drop 80).take 8) 10031 44 4 3 vR43_88 = vR43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_80 : Dense.pack (R.drop 80) 10031 44 4 3 0 = vR43_80 :=
  Dense.suffix (start := 80) (count := 8) qR43_88 pR43_80

private noncomputable def vR43_72 : Nat :=
  sevenBlock! R 10031 44 4 3 72 8 vR43_80

private theorem pR43_72 :
    Dense.pack ((R.drop 72).take 8) 10031 44 4 3 vR43_80 = vR43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_72 : Dense.pack (R.drop 72) 10031 44 4 3 0 = vR43_72 :=
  Dense.suffix (start := 72) (count := 8) qR43_80 pR43_72

private noncomputable def vR43_64 : Nat :=
  sevenBlock! R 10031 44 4 3 64 8 vR43_72

private theorem pR43_64 :
    Dense.pack ((R.drop 64).take 8) 10031 44 4 3 vR43_72 = vR43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_64 : Dense.pack (R.drop 64) 10031 44 4 3 0 = vR43_64 :=
  Dense.suffix (start := 64) (count := 8) qR43_72 pR43_64

private noncomputable def vR43_56 : Nat :=
  sevenBlock! R 10031 44 4 3 56 8 vR43_64

private theorem pR43_56 :
    Dense.pack ((R.drop 56).take 8) 10031 44 4 3 vR43_64 = vR43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_56 : Dense.pack (R.drop 56) 10031 44 4 3 0 = vR43_56 :=
  Dense.suffix (start := 56) (count := 8) qR43_64 pR43_56

private noncomputable def vR43_48 : Nat :=
  sevenBlock! R 10031 44 4 3 48 8 vR43_56

private theorem pR43_48 :
    Dense.pack ((R.drop 48).take 8) 10031 44 4 3 vR43_56 = vR43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_48 : Dense.pack (R.drop 48) 10031 44 4 3 0 = vR43_48 :=
  Dense.suffix (start := 48) (count := 8) qR43_56 pR43_48

private noncomputable def vR43_40 : Nat :=
  sevenBlock! R 10031 44 4 3 40 8 vR43_48

private theorem pR43_40 :
    Dense.pack ((R.drop 40).take 8) 10031 44 4 3 vR43_48 = vR43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_40 : Dense.pack (R.drop 40) 10031 44 4 3 0 = vR43_40 :=
  Dense.suffix (start := 40) (count := 8) qR43_48 pR43_40

private noncomputable def vR43_32 : Nat :=
  sevenBlock! R 10031 44 4 3 32 8 vR43_40

private theorem pR43_32 :
    Dense.pack ((R.drop 32).take 8) 10031 44 4 3 vR43_40 = vR43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_32 : Dense.pack (R.drop 32) 10031 44 4 3 0 = vR43_32 :=
  Dense.suffix (start := 32) (count := 8) qR43_40 pR43_32

private noncomputable def vR43_24 : Nat :=
  sevenBlock! R 10031 44 4 3 24 8 vR43_32

private theorem pR43_24 :
    Dense.pack ((R.drop 24).take 8) 10031 44 4 3 vR43_32 = vR43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_24 : Dense.pack (R.drop 24) 10031 44 4 3 0 = vR43_24 :=
  Dense.suffix (start := 24) (count := 8) qR43_32 pR43_24

private noncomputable def vR43_16 : Nat :=
  sevenBlock! R 10031 44 4 3 16 8 vR43_24

private theorem pR43_16 :
    Dense.pack ((R.drop 16).take 8) 10031 44 4 3 vR43_24 = vR43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_16 : Dense.pack (R.drop 16) 10031 44 4 3 0 = vR43_16 :=
  Dense.suffix (start := 16) (count := 8) qR43_24 pR43_16

private noncomputable def vR43_8 : Nat :=
  sevenBlock! R 10031 44 4 3 8 8 vR43_16

private theorem pR43_8 :
    Dense.pack ((R.drop 8).take 8) 10031 44 4 3 vR43_16 = vR43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_8 : Dense.pack (R.drop 8) 10031 44 4 3 0 = vR43_8 :=
  Dense.suffix (start := 8) (count := 8) qR43_16 pR43_8

private theorem pR43_0 :
    Dense.pack (R.take 8) 10031 44 4 3 vR43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_0 : Dense.pack R 10031 44 4 3 0 = result43 :=
  Dense.first (count := 8) qR43_8 pR43_0

theorem verifyA43 : Dense.widePack L 10031 44 4 3 0 = Dense.widePack R 10031 44 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL43_0,qR43_0]

end Erdos699.Peaks.Eight.Ord0431.P178
