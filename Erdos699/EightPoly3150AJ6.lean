module

public import Erdos699.EightPoly3150AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 6
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL60_168 : Nat :=
  sevenBlock! L 4312 12 6 0 168 5 0

private theorem qL60_168 : Dense.pack (L.drop 168) 4312 12 6 0 0 = vL60_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL60_160 : Nat :=
  sevenBlock! L 4312 12 6 0 160 8 vL60_168

private theorem pL60_160 :
    Dense.pack ((L.drop 160).take 8) 4312 12 6 0 vL60_168 = vL60_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_160 : Dense.pack (L.drop 160) 4312 12 6 0 0 = vL60_160 :=
  Dense.suffix (start := 160) (count := 8) qL60_168 pL60_160

private noncomputable def vL60_152 : Nat :=
  sevenBlock! L 4312 12 6 0 152 8 vL60_160

private theorem pL60_152 :
    Dense.pack ((L.drop 152).take 8) 4312 12 6 0 vL60_160 = vL60_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_152 : Dense.pack (L.drop 152) 4312 12 6 0 0 = vL60_152 :=
  Dense.suffix (start := 152) (count := 8) qL60_160 pL60_152

private noncomputable def vL60_144 : Nat :=
  sevenBlock! L 4312 12 6 0 144 8 vL60_152

private theorem pL60_144 :
    Dense.pack ((L.drop 144).take 8) 4312 12 6 0 vL60_152 = vL60_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_144 : Dense.pack (L.drop 144) 4312 12 6 0 0 = vL60_144 :=
  Dense.suffix (start := 144) (count := 8) qL60_152 pL60_144

private noncomputable def vL60_136 : Nat :=
  sevenBlock! L 4312 12 6 0 136 8 vL60_144

private theorem pL60_136 :
    Dense.pack ((L.drop 136).take 8) 4312 12 6 0 vL60_144 = vL60_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_136 : Dense.pack (L.drop 136) 4312 12 6 0 0 = vL60_136 :=
  Dense.suffix (start := 136) (count := 8) qL60_144 pL60_136

private noncomputable def vL60_128 : Nat :=
  sevenBlock! L 4312 12 6 0 128 8 vL60_136

private theorem pL60_128 :
    Dense.pack ((L.drop 128).take 8) 4312 12 6 0 vL60_136 = vL60_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_128 : Dense.pack (L.drop 128) 4312 12 6 0 0 = vL60_128 :=
  Dense.suffix (start := 128) (count := 8) qL60_136 pL60_128

private noncomputable def vL60_120 : Nat :=
  sevenBlock! L 4312 12 6 0 120 8 vL60_128

private theorem pL60_120 :
    Dense.pack ((L.drop 120).take 8) 4312 12 6 0 vL60_128 = vL60_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_120 : Dense.pack (L.drop 120) 4312 12 6 0 0 = vL60_120 :=
  Dense.suffix (start := 120) (count := 8) qL60_128 pL60_120

private noncomputable def vL60_112 : Nat :=
  sevenBlock! L 4312 12 6 0 112 8 vL60_120

private theorem pL60_112 :
    Dense.pack ((L.drop 112).take 8) 4312 12 6 0 vL60_120 = vL60_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_112 : Dense.pack (L.drop 112) 4312 12 6 0 0 = vL60_112 :=
  Dense.suffix (start := 112) (count := 8) qL60_120 pL60_112

private noncomputable def vL60_104 : Nat :=
  sevenBlock! L 4312 12 6 0 104 8 vL60_112

private theorem pL60_104 :
    Dense.pack ((L.drop 104).take 8) 4312 12 6 0 vL60_112 = vL60_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_104 : Dense.pack (L.drop 104) 4312 12 6 0 0 = vL60_104 :=
  Dense.suffix (start := 104) (count := 8) qL60_112 pL60_104

private noncomputable def vL60_96 : Nat :=
  sevenBlock! L 4312 12 6 0 96 8 vL60_104

private theorem pL60_96 :
    Dense.pack ((L.drop 96).take 8) 4312 12 6 0 vL60_104 = vL60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_96 : Dense.pack (L.drop 96) 4312 12 6 0 0 = vL60_96 :=
  Dense.suffix (start := 96) (count := 8) qL60_104 pL60_96

private noncomputable def vL60_88 : Nat :=
  sevenBlock! L 4312 12 6 0 88 8 vL60_96

private theorem pL60_88 :
    Dense.pack ((L.drop 88).take 8) 4312 12 6 0 vL60_96 = vL60_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_88 : Dense.pack (L.drop 88) 4312 12 6 0 0 = vL60_88 :=
  Dense.suffix (start := 88) (count := 8) qL60_96 pL60_88

private noncomputable def vL60_80 : Nat :=
  sevenBlock! L 4312 12 6 0 80 8 vL60_88

private theorem pL60_80 :
    Dense.pack ((L.drop 80).take 8) 4312 12 6 0 vL60_88 = vL60_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_80 : Dense.pack (L.drop 80) 4312 12 6 0 0 = vL60_80 :=
  Dense.suffix (start := 80) (count := 8) qL60_88 pL60_80

private noncomputable def vL60_72 : Nat :=
  sevenBlock! L 4312 12 6 0 72 8 vL60_80

private theorem pL60_72 :
    Dense.pack ((L.drop 72).take 8) 4312 12 6 0 vL60_80 = vL60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_72 : Dense.pack (L.drop 72) 4312 12 6 0 0 = vL60_72 :=
  Dense.suffix (start := 72) (count := 8) qL60_80 pL60_72

private noncomputable def vL60_64 : Nat :=
  sevenBlock! L 4312 12 6 0 64 8 vL60_72

private theorem pL60_64 :
    Dense.pack ((L.drop 64).take 8) 4312 12 6 0 vL60_72 = vL60_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_64 : Dense.pack (L.drop 64) 4312 12 6 0 0 = vL60_64 :=
  Dense.suffix (start := 64) (count := 8) qL60_72 pL60_64

private noncomputable def vL60_56 : Nat :=
  sevenBlock! L 4312 12 6 0 56 8 vL60_64

private theorem pL60_56 :
    Dense.pack ((L.drop 56).take 8) 4312 12 6 0 vL60_64 = vL60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_56 : Dense.pack (L.drop 56) 4312 12 6 0 0 = vL60_56 :=
  Dense.suffix (start := 56) (count := 8) qL60_64 pL60_56

private noncomputable def vL60_48 : Nat :=
  sevenBlock! L 4312 12 6 0 48 8 vL60_56

private theorem pL60_48 :
    Dense.pack ((L.drop 48).take 8) 4312 12 6 0 vL60_56 = vL60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_48 : Dense.pack (L.drop 48) 4312 12 6 0 0 = vL60_48 :=
  Dense.suffix (start := 48) (count := 8) qL60_56 pL60_48

private noncomputable def vL60_40 : Nat :=
  sevenBlock! L 4312 12 6 0 40 8 vL60_48

private theorem pL60_40 :
    Dense.pack ((L.drop 40).take 8) 4312 12 6 0 vL60_48 = vL60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_40 : Dense.pack (L.drop 40) 4312 12 6 0 0 = vL60_40 :=
  Dense.suffix (start := 40) (count := 8) qL60_48 pL60_40

private noncomputable def vL60_32 : Nat :=
  sevenBlock! L 4312 12 6 0 32 8 vL60_40

private theorem pL60_32 :
    Dense.pack ((L.drop 32).take 8) 4312 12 6 0 vL60_40 = vL60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_32 : Dense.pack (L.drop 32) 4312 12 6 0 0 = vL60_32 :=
  Dense.suffix (start := 32) (count := 8) qL60_40 pL60_32

private noncomputable def vL60_24 : Nat :=
  sevenBlock! L 4312 12 6 0 24 8 vL60_32

private theorem pL60_24 :
    Dense.pack ((L.drop 24).take 8) 4312 12 6 0 vL60_32 = vL60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_24 : Dense.pack (L.drop 24) 4312 12 6 0 0 = vL60_24 :=
  Dense.suffix (start := 24) (count := 8) qL60_32 pL60_24

private noncomputable def vL60_16 : Nat :=
  sevenBlock! L 4312 12 6 0 16 8 vL60_24

private theorem pL60_16 :
    Dense.pack ((L.drop 16).take 8) 4312 12 6 0 vL60_24 = vL60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_16 : Dense.pack (L.drop 16) 4312 12 6 0 0 = vL60_16 :=
  Dense.suffix (start := 16) (count := 8) qL60_24 pL60_16

private noncomputable def vL60_8 : Nat :=
  sevenBlock! L 4312 12 6 0 8 8 vL60_16

private theorem pL60_8 :
    Dense.pack ((L.drop 8).take 8) 4312 12 6 0 vL60_16 = vL60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_8 : Dense.pack (L.drop 8) 4312 12 6 0 0 = vL60_8 :=
  Dense.suffix (start := 8) (count := 8) qL60_16 pL60_8

private noncomputable def vL60_0 : Nat :=
  sevenBlock! L 4312 12 6 0 0 8 vL60_8

private theorem pL60_0 : Dense.pack (L.take 8) 4312 12 6 0 vL60_8 = vL60_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_0 : Dense.pack L 4312 12 6 0 0 = vL60_0 :=
  Dense.first (count := 8) qL60_8 pL60_0

private noncomputable def vR60_168 : Nat :=
  sevenBlock! R 4312 12 6 0 168 5 0

private theorem qR60_168 : Dense.pack (R.drop 168) 4312 12 6 0 0 = vR60_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR60_160 : Nat :=
  sevenBlock! R 4312 12 6 0 160 8 vR60_168

private theorem pR60_160 :
    Dense.pack ((R.drop 160).take 8) 4312 12 6 0 vR60_168 = vR60_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_160 : Dense.pack (R.drop 160) 4312 12 6 0 0 = vR60_160 :=
  Dense.suffix (start := 160) (count := 8) qR60_168 pR60_160

private noncomputable def vR60_152 : Nat :=
  sevenBlock! R 4312 12 6 0 152 8 vR60_160

private theorem pR60_152 :
    Dense.pack ((R.drop 152).take 8) 4312 12 6 0 vR60_160 = vR60_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_152 : Dense.pack (R.drop 152) 4312 12 6 0 0 = vR60_152 :=
  Dense.suffix (start := 152) (count := 8) qR60_160 pR60_152

private noncomputable def vR60_144 : Nat :=
  sevenBlock! R 4312 12 6 0 144 8 vR60_152

private theorem pR60_144 :
    Dense.pack ((R.drop 144).take 8) 4312 12 6 0 vR60_152 = vR60_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_144 : Dense.pack (R.drop 144) 4312 12 6 0 0 = vR60_144 :=
  Dense.suffix (start := 144) (count := 8) qR60_152 pR60_144

private noncomputable def vR60_136 : Nat :=
  sevenBlock! R 4312 12 6 0 136 8 vR60_144

private theorem pR60_136 :
    Dense.pack ((R.drop 136).take 8) 4312 12 6 0 vR60_144 = vR60_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_136 : Dense.pack (R.drop 136) 4312 12 6 0 0 = vR60_136 :=
  Dense.suffix (start := 136) (count := 8) qR60_144 pR60_136

private noncomputable def vR60_128 : Nat :=
  sevenBlock! R 4312 12 6 0 128 8 vR60_136

private theorem pR60_128 :
    Dense.pack ((R.drop 128).take 8) 4312 12 6 0 vR60_136 = vR60_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_128 : Dense.pack (R.drop 128) 4312 12 6 0 0 = vR60_128 :=
  Dense.suffix (start := 128) (count := 8) qR60_136 pR60_128

private noncomputable def vR60_120 : Nat :=
  sevenBlock! R 4312 12 6 0 120 8 vR60_128

private theorem pR60_120 :
    Dense.pack ((R.drop 120).take 8) 4312 12 6 0 vR60_128 = vR60_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_120 : Dense.pack (R.drop 120) 4312 12 6 0 0 = vR60_120 :=
  Dense.suffix (start := 120) (count := 8) qR60_128 pR60_120

private noncomputable def vR60_112 : Nat :=
  sevenBlock! R 4312 12 6 0 112 8 vR60_120

private theorem pR60_112 :
    Dense.pack ((R.drop 112).take 8) 4312 12 6 0 vR60_120 = vR60_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_112 : Dense.pack (R.drop 112) 4312 12 6 0 0 = vR60_112 :=
  Dense.suffix (start := 112) (count := 8) qR60_120 pR60_112

private noncomputable def vR60_104 : Nat :=
  sevenBlock! R 4312 12 6 0 104 8 vR60_112

private theorem pR60_104 :
    Dense.pack ((R.drop 104).take 8) 4312 12 6 0 vR60_112 = vR60_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_104 : Dense.pack (R.drop 104) 4312 12 6 0 0 = vR60_104 :=
  Dense.suffix (start := 104) (count := 8) qR60_112 pR60_104

private noncomputable def vR60_96 : Nat :=
  sevenBlock! R 4312 12 6 0 96 8 vR60_104

private theorem pR60_96 :
    Dense.pack ((R.drop 96).take 8) 4312 12 6 0 vR60_104 = vR60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_96 : Dense.pack (R.drop 96) 4312 12 6 0 0 = vR60_96 :=
  Dense.suffix (start := 96) (count := 8) qR60_104 pR60_96

private noncomputable def vR60_88 : Nat :=
  sevenBlock! R 4312 12 6 0 88 8 vR60_96

private theorem pR60_88 :
    Dense.pack ((R.drop 88).take 8) 4312 12 6 0 vR60_96 = vR60_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_88 : Dense.pack (R.drop 88) 4312 12 6 0 0 = vR60_88 :=
  Dense.suffix (start := 88) (count := 8) qR60_96 pR60_88

private noncomputable def vR60_80 : Nat :=
  sevenBlock! R 4312 12 6 0 80 8 vR60_88

private theorem pR60_80 :
    Dense.pack ((R.drop 80).take 8) 4312 12 6 0 vR60_88 = vR60_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_80 : Dense.pack (R.drop 80) 4312 12 6 0 0 = vR60_80 :=
  Dense.suffix (start := 80) (count := 8) qR60_88 pR60_80

private noncomputable def vR60_72 : Nat :=
  sevenBlock! R 4312 12 6 0 72 8 vR60_80

private theorem pR60_72 :
    Dense.pack ((R.drop 72).take 8) 4312 12 6 0 vR60_80 = vR60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_72 : Dense.pack (R.drop 72) 4312 12 6 0 0 = vR60_72 :=
  Dense.suffix (start := 72) (count := 8) qR60_80 pR60_72

private noncomputable def vR60_64 : Nat :=
  sevenBlock! R 4312 12 6 0 64 8 vR60_72

private theorem pR60_64 :
    Dense.pack ((R.drop 64).take 8) 4312 12 6 0 vR60_72 = vR60_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_64 : Dense.pack (R.drop 64) 4312 12 6 0 0 = vR60_64 :=
  Dense.suffix (start := 64) (count := 8) qR60_72 pR60_64

private noncomputable def vR60_56 : Nat :=
  sevenBlock! R 4312 12 6 0 56 8 vR60_64

private theorem pR60_56 :
    Dense.pack ((R.drop 56).take 8) 4312 12 6 0 vR60_64 = vR60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_56 : Dense.pack (R.drop 56) 4312 12 6 0 0 = vR60_56 :=
  Dense.suffix (start := 56) (count := 8) qR60_64 pR60_56

private noncomputable def vR60_48 : Nat :=
  sevenBlock! R 4312 12 6 0 48 8 vR60_56

private theorem pR60_48 :
    Dense.pack ((R.drop 48).take 8) 4312 12 6 0 vR60_56 = vR60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_48 : Dense.pack (R.drop 48) 4312 12 6 0 0 = vR60_48 :=
  Dense.suffix (start := 48) (count := 8) qR60_56 pR60_48

private noncomputable def vR60_40 : Nat :=
  sevenBlock! R 4312 12 6 0 40 8 vR60_48

private theorem pR60_40 :
    Dense.pack ((R.drop 40).take 8) 4312 12 6 0 vR60_48 = vR60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_40 : Dense.pack (R.drop 40) 4312 12 6 0 0 = vR60_40 :=
  Dense.suffix (start := 40) (count := 8) qR60_48 pR60_40

private noncomputable def vR60_32 : Nat :=
  sevenBlock! R 4312 12 6 0 32 8 vR60_40

private theorem pR60_32 :
    Dense.pack ((R.drop 32).take 8) 4312 12 6 0 vR60_40 = vR60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_32 : Dense.pack (R.drop 32) 4312 12 6 0 0 = vR60_32 :=
  Dense.suffix (start := 32) (count := 8) qR60_40 pR60_32

private noncomputable def vR60_24 : Nat :=
  sevenBlock! R 4312 12 6 0 24 8 vR60_32

private theorem pR60_24 :
    Dense.pack ((R.drop 24).take 8) 4312 12 6 0 vR60_32 = vR60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_24 : Dense.pack (R.drop 24) 4312 12 6 0 0 = vR60_24 :=
  Dense.suffix (start := 24) (count := 8) qR60_32 pR60_24

private noncomputable def vR60_16 : Nat :=
  sevenBlock! R 4312 12 6 0 16 8 vR60_24

private theorem pR60_16 :
    Dense.pack ((R.drop 16).take 8) 4312 12 6 0 vR60_24 = vR60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_16 : Dense.pack (R.drop 16) 4312 12 6 0 0 = vR60_16 :=
  Dense.suffix (start := 16) (count := 8) qR60_24 pR60_16

private noncomputable def vR60_8 : Nat :=
  sevenBlock! R 4312 12 6 0 8 8 vR60_16

private theorem pR60_8 :
    Dense.pack ((R.drop 8).take 8) 4312 12 6 0 vR60_16 = vR60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_8 : Dense.pack (R.drop 8) 4312 12 6 0 0 = vR60_8 :=
  Dense.suffix (start := 8) (count := 8) qR60_16 pR60_8

private theorem pR60_0 : Dense.pack (R.take 8) 4312 12 6 0 vR60_8 = vL60_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_0 : Dense.pack R 4312 12 6 0 0 = vL60_0 :=
  Dense.first (count := 8) qR60_8 pR60_0

theorem joinedA60 : Dense.widePack L 4312 12 6 0 0 = Dense.widePack R 4312 12 6 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL60_0.trans qR60_0.symm

private noncomputable def vL61_168 : Nat :=
  sevenBlock! L 4312 13 6 1 168 5 0

private theorem qL61_168 : Dense.pack (L.drop 168) 4312 13 6 1 0 = vL61_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL61_160 : Nat :=
  sevenBlock! L 4312 13 6 1 160 8 vL61_168

private theorem pL61_160 :
    Dense.pack ((L.drop 160).take 8) 4312 13 6 1 vL61_168 = vL61_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_160 : Dense.pack (L.drop 160) 4312 13 6 1 0 = vL61_160 :=
  Dense.suffix (start := 160) (count := 8) qL61_168 pL61_160

private noncomputable def vL61_152 : Nat :=
  sevenBlock! L 4312 13 6 1 152 8 vL61_160

private theorem pL61_152 :
    Dense.pack ((L.drop 152).take 8) 4312 13 6 1 vL61_160 = vL61_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_152 : Dense.pack (L.drop 152) 4312 13 6 1 0 = vL61_152 :=
  Dense.suffix (start := 152) (count := 8) qL61_160 pL61_152

private noncomputable def vL61_144 : Nat :=
  sevenBlock! L 4312 13 6 1 144 8 vL61_152

private theorem pL61_144 :
    Dense.pack ((L.drop 144).take 8) 4312 13 6 1 vL61_152 = vL61_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_144 : Dense.pack (L.drop 144) 4312 13 6 1 0 = vL61_144 :=
  Dense.suffix (start := 144) (count := 8) qL61_152 pL61_144

private noncomputable def vL61_136 : Nat :=
  sevenBlock! L 4312 13 6 1 136 8 vL61_144

private theorem pL61_136 :
    Dense.pack ((L.drop 136).take 8) 4312 13 6 1 vL61_144 = vL61_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_136 : Dense.pack (L.drop 136) 4312 13 6 1 0 = vL61_136 :=
  Dense.suffix (start := 136) (count := 8) qL61_144 pL61_136

private noncomputable def vL61_128 : Nat :=
  sevenBlock! L 4312 13 6 1 128 8 vL61_136

private theorem pL61_128 :
    Dense.pack ((L.drop 128).take 8) 4312 13 6 1 vL61_136 = vL61_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_128 : Dense.pack (L.drop 128) 4312 13 6 1 0 = vL61_128 :=
  Dense.suffix (start := 128) (count := 8) qL61_136 pL61_128

private noncomputable def vL61_120 : Nat :=
  sevenBlock! L 4312 13 6 1 120 8 vL61_128

private theorem pL61_120 :
    Dense.pack ((L.drop 120).take 8) 4312 13 6 1 vL61_128 = vL61_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_120 : Dense.pack (L.drop 120) 4312 13 6 1 0 = vL61_120 :=
  Dense.suffix (start := 120) (count := 8) qL61_128 pL61_120

private noncomputable def vL61_112 : Nat :=
  sevenBlock! L 4312 13 6 1 112 8 vL61_120

private theorem pL61_112 :
    Dense.pack ((L.drop 112).take 8) 4312 13 6 1 vL61_120 = vL61_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_112 : Dense.pack (L.drop 112) 4312 13 6 1 0 = vL61_112 :=
  Dense.suffix (start := 112) (count := 8) qL61_120 pL61_112

private noncomputable def vL61_104 : Nat :=
  sevenBlock! L 4312 13 6 1 104 8 vL61_112

private theorem pL61_104 :
    Dense.pack ((L.drop 104).take 8) 4312 13 6 1 vL61_112 = vL61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_104 : Dense.pack (L.drop 104) 4312 13 6 1 0 = vL61_104 :=
  Dense.suffix (start := 104) (count := 8) qL61_112 pL61_104

private noncomputable def vL61_96 : Nat :=
  sevenBlock! L 4312 13 6 1 96 8 vL61_104

private theorem pL61_96 :
    Dense.pack ((L.drop 96).take 8) 4312 13 6 1 vL61_104 = vL61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_96 : Dense.pack (L.drop 96) 4312 13 6 1 0 = vL61_96 :=
  Dense.suffix (start := 96) (count := 8) qL61_104 pL61_96

private noncomputable def vL61_88 : Nat :=
  sevenBlock! L 4312 13 6 1 88 8 vL61_96

private theorem pL61_88 :
    Dense.pack ((L.drop 88).take 8) 4312 13 6 1 vL61_96 = vL61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_88 : Dense.pack (L.drop 88) 4312 13 6 1 0 = vL61_88 :=
  Dense.suffix (start := 88) (count := 8) qL61_96 pL61_88

private noncomputable def vL61_80 : Nat :=
  sevenBlock! L 4312 13 6 1 80 8 vL61_88

private theorem pL61_80 :
    Dense.pack ((L.drop 80).take 8) 4312 13 6 1 vL61_88 = vL61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_80 : Dense.pack (L.drop 80) 4312 13 6 1 0 = vL61_80 :=
  Dense.suffix (start := 80) (count := 8) qL61_88 pL61_80

private noncomputable def vL61_72 : Nat :=
  sevenBlock! L 4312 13 6 1 72 8 vL61_80

private theorem pL61_72 :
    Dense.pack ((L.drop 72).take 8) 4312 13 6 1 vL61_80 = vL61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_72 : Dense.pack (L.drop 72) 4312 13 6 1 0 = vL61_72 :=
  Dense.suffix (start := 72) (count := 8) qL61_80 pL61_72

private noncomputable def vL61_64 : Nat :=
  sevenBlock! L 4312 13 6 1 64 8 vL61_72

private theorem pL61_64 :
    Dense.pack ((L.drop 64).take 8) 4312 13 6 1 vL61_72 = vL61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_64 : Dense.pack (L.drop 64) 4312 13 6 1 0 = vL61_64 :=
  Dense.suffix (start := 64) (count := 8) qL61_72 pL61_64

private noncomputable def vL61_56 : Nat :=
  sevenBlock! L 4312 13 6 1 56 8 vL61_64

private theorem pL61_56 :
    Dense.pack ((L.drop 56).take 8) 4312 13 6 1 vL61_64 = vL61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_56 : Dense.pack (L.drop 56) 4312 13 6 1 0 = vL61_56 :=
  Dense.suffix (start := 56) (count := 8) qL61_64 pL61_56

private noncomputable def vL61_48 : Nat :=
  sevenBlock! L 4312 13 6 1 48 8 vL61_56

private theorem pL61_48 :
    Dense.pack ((L.drop 48).take 8) 4312 13 6 1 vL61_56 = vL61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_48 : Dense.pack (L.drop 48) 4312 13 6 1 0 = vL61_48 :=
  Dense.suffix (start := 48) (count := 8) qL61_56 pL61_48

private noncomputable def vL61_40 : Nat :=
  sevenBlock! L 4312 13 6 1 40 8 vL61_48

private theorem pL61_40 :
    Dense.pack ((L.drop 40).take 8) 4312 13 6 1 vL61_48 = vL61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_40 : Dense.pack (L.drop 40) 4312 13 6 1 0 = vL61_40 :=
  Dense.suffix (start := 40) (count := 8) qL61_48 pL61_40

private noncomputable def vL61_32 : Nat :=
  sevenBlock! L 4312 13 6 1 32 8 vL61_40

private theorem pL61_32 :
    Dense.pack ((L.drop 32).take 8) 4312 13 6 1 vL61_40 = vL61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_32 : Dense.pack (L.drop 32) 4312 13 6 1 0 = vL61_32 :=
  Dense.suffix (start := 32) (count := 8) qL61_40 pL61_32

private noncomputable def vL61_24 : Nat :=
  sevenBlock! L 4312 13 6 1 24 8 vL61_32

private theorem pL61_24 :
    Dense.pack ((L.drop 24).take 8) 4312 13 6 1 vL61_32 = vL61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_24 : Dense.pack (L.drop 24) 4312 13 6 1 0 = vL61_24 :=
  Dense.suffix (start := 24) (count := 8) qL61_32 pL61_24

private noncomputable def vL61_16 : Nat :=
  sevenBlock! L 4312 13 6 1 16 8 vL61_24

private theorem pL61_16 :
    Dense.pack ((L.drop 16).take 8) 4312 13 6 1 vL61_24 = vL61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_16 : Dense.pack (L.drop 16) 4312 13 6 1 0 = vL61_16 :=
  Dense.suffix (start := 16) (count := 8) qL61_24 pL61_16

private noncomputable def vL61_8 : Nat :=
  sevenBlock! L 4312 13 6 1 8 8 vL61_16

private theorem pL61_8 :
    Dense.pack ((L.drop 8).take 8) 4312 13 6 1 vL61_16 = vL61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_8 : Dense.pack (L.drop 8) 4312 13 6 1 0 = vL61_8 :=
  Dense.suffix (start := 8) (count := 8) qL61_16 pL61_8

private noncomputable def vL61_0 : Nat :=
  sevenBlock! L 4312 13 6 1 0 8 vL61_8

private theorem pL61_0 : Dense.pack (L.take 8) 4312 13 6 1 vL61_8 = vL61_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_0 : Dense.pack L 4312 13 6 1 0 = vL61_0 :=
  Dense.first (count := 8) qL61_8 pL61_0

private noncomputable def vR61_168 : Nat :=
  sevenBlock! R 4312 13 6 1 168 5 0

private theorem qR61_168 : Dense.pack (R.drop 168) 4312 13 6 1 0 = vR61_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR61_160 : Nat :=
  sevenBlock! R 4312 13 6 1 160 8 vR61_168

private theorem pR61_160 :
    Dense.pack ((R.drop 160).take 8) 4312 13 6 1 vR61_168 = vR61_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_160 : Dense.pack (R.drop 160) 4312 13 6 1 0 = vR61_160 :=
  Dense.suffix (start := 160) (count := 8) qR61_168 pR61_160

private noncomputable def vR61_152 : Nat :=
  sevenBlock! R 4312 13 6 1 152 8 vR61_160

private theorem pR61_152 :
    Dense.pack ((R.drop 152).take 8) 4312 13 6 1 vR61_160 = vR61_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_152 : Dense.pack (R.drop 152) 4312 13 6 1 0 = vR61_152 :=
  Dense.suffix (start := 152) (count := 8) qR61_160 pR61_152

private noncomputable def vR61_144 : Nat :=
  sevenBlock! R 4312 13 6 1 144 8 vR61_152

private theorem pR61_144 :
    Dense.pack ((R.drop 144).take 8) 4312 13 6 1 vR61_152 = vR61_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_144 : Dense.pack (R.drop 144) 4312 13 6 1 0 = vR61_144 :=
  Dense.suffix (start := 144) (count := 8) qR61_152 pR61_144

private noncomputable def vR61_136 : Nat :=
  sevenBlock! R 4312 13 6 1 136 8 vR61_144

private theorem pR61_136 :
    Dense.pack ((R.drop 136).take 8) 4312 13 6 1 vR61_144 = vR61_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_136 : Dense.pack (R.drop 136) 4312 13 6 1 0 = vR61_136 :=
  Dense.suffix (start := 136) (count := 8) qR61_144 pR61_136

private noncomputable def vR61_128 : Nat :=
  sevenBlock! R 4312 13 6 1 128 8 vR61_136

private theorem pR61_128 :
    Dense.pack ((R.drop 128).take 8) 4312 13 6 1 vR61_136 = vR61_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_128 : Dense.pack (R.drop 128) 4312 13 6 1 0 = vR61_128 :=
  Dense.suffix (start := 128) (count := 8) qR61_136 pR61_128

private noncomputable def vR61_120 : Nat :=
  sevenBlock! R 4312 13 6 1 120 8 vR61_128

private theorem pR61_120 :
    Dense.pack ((R.drop 120).take 8) 4312 13 6 1 vR61_128 = vR61_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_120 : Dense.pack (R.drop 120) 4312 13 6 1 0 = vR61_120 :=
  Dense.suffix (start := 120) (count := 8) qR61_128 pR61_120

private noncomputable def vR61_112 : Nat :=
  sevenBlock! R 4312 13 6 1 112 8 vR61_120

private theorem pR61_112 :
    Dense.pack ((R.drop 112).take 8) 4312 13 6 1 vR61_120 = vR61_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_112 : Dense.pack (R.drop 112) 4312 13 6 1 0 = vR61_112 :=
  Dense.suffix (start := 112) (count := 8) qR61_120 pR61_112

private noncomputable def vR61_104 : Nat :=
  sevenBlock! R 4312 13 6 1 104 8 vR61_112

private theorem pR61_104 :
    Dense.pack ((R.drop 104).take 8) 4312 13 6 1 vR61_112 = vR61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_104 : Dense.pack (R.drop 104) 4312 13 6 1 0 = vR61_104 :=
  Dense.suffix (start := 104) (count := 8) qR61_112 pR61_104

private noncomputable def vR61_96 : Nat :=
  sevenBlock! R 4312 13 6 1 96 8 vR61_104

private theorem pR61_96 :
    Dense.pack ((R.drop 96).take 8) 4312 13 6 1 vR61_104 = vR61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_96 : Dense.pack (R.drop 96) 4312 13 6 1 0 = vR61_96 :=
  Dense.suffix (start := 96) (count := 8) qR61_104 pR61_96

private noncomputable def vR61_88 : Nat :=
  sevenBlock! R 4312 13 6 1 88 8 vR61_96

private theorem pR61_88 :
    Dense.pack ((R.drop 88).take 8) 4312 13 6 1 vR61_96 = vR61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_88 : Dense.pack (R.drop 88) 4312 13 6 1 0 = vR61_88 :=
  Dense.suffix (start := 88) (count := 8) qR61_96 pR61_88

private noncomputable def vR61_80 : Nat :=
  sevenBlock! R 4312 13 6 1 80 8 vR61_88

private theorem pR61_80 :
    Dense.pack ((R.drop 80).take 8) 4312 13 6 1 vR61_88 = vR61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_80 : Dense.pack (R.drop 80) 4312 13 6 1 0 = vR61_80 :=
  Dense.suffix (start := 80) (count := 8) qR61_88 pR61_80

private noncomputable def vR61_72 : Nat :=
  sevenBlock! R 4312 13 6 1 72 8 vR61_80

private theorem pR61_72 :
    Dense.pack ((R.drop 72).take 8) 4312 13 6 1 vR61_80 = vR61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_72 : Dense.pack (R.drop 72) 4312 13 6 1 0 = vR61_72 :=
  Dense.suffix (start := 72) (count := 8) qR61_80 pR61_72

private noncomputable def vR61_64 : Nat :=
  sevenBlock! R 4312 13 6 1 64 8 vR61_72

private theorem pR61_64 :
    Dense.pack ((R.drop 64).take 8) 4312 13 6 1 vR61_72 = vR61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_64 : Dense.pack (R.drop 64) 4312 13 6 1 0 = vR61_64 :=
  Dense.suffix (start := 64) (count := 8) qR61_72 pR61_64

private noncomputable def vR61_56 : Nat :=
  sevenBlock! R 4312 13 6 1 56 8 vR61_64

private theorem pR61_56 :
    Dense.pack ((R.drop 56).take 8) 4312 13 6 1 vR61_64 = vR61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_56 : Dense.pack (R.drop 56) 4312 13 6 1 0 = vR61_56 :=
  Dense.suffix (start := 56) (count := 8) qR61_64 pR61_56

private noncomputable def vR61_48 : Nat :=
  sevenBlock! R 4312 13 6 1 48 8 vR61_56

private theorem pR61_48 :
    Dense.pack ((R.drop 48).take 8) 4312 13 6 1 vR61_56 = vR61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_48 : Dense.pack (R.drop 48) 4312 13 6 1 0 = vR61_48 :=
  Dense.suffix (start := 48) (count := 8) qR61_56 pR61_48

private noncomputable def vR61_40 : Nat :=
  sevenBlock! R 4312 13 6 1 40 8 vR61_48

private theorem pR61_40 :
    Dense.pack ((R.drop 40).take 8) 4312 13 6 1 vR61_48 = vR61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_40 : Dense.pack (R.drop 40) 4312 13 6 1 0 = vR61_40 :=
  Dense.suffix (start := 40) (count := 8) qR61_48 pR61_40

private noncomputable def vR61_32 : Nat :=
  sevenBlock! R 4312 13 6 1 32 8 vR61_40

private theorem pR61_32 :
    Dense.pack ((R.drop 32).take 8) 4312 13 6 1 vR61_40 = vR61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_32 : Dense.pack (R.drop 32) 4312 13 6 1 0 = vR61_32 :=
  Dense.suffix (start := 32) (count := 8) qR61_40 pR61_32

private noncomputable def vR61_24 : Nat :=
  sevenBlock! R 4312 13 6 1 24 8 vR61_32

private theorem pR61_24 :
    Dense.pack ((R.drop 24).take 8) 4312 13 6 1 vR61_32 = vR61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_24 : Dense.pack (R.drop 24) 4312 13 6 1 0 = vR61_24 :=
  Dense.suffix (start := 24) (count := 8) qR61_32 pR61_24

private noncomputable def vR61_16 : Nat :=
  sevenBlock! R 4312 13 6 1 16 8 vR61_24

private theorem pR61_16 :
    Dense.pack ((R.drop 16).take 8) 4312 13 6 1 vR61_24 = vR61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_16 : Dense.pack (R.drop 16) 4312 13 6 1 0 = vR61_16 :=
  Dense.suffix (start := 16) (count := 8) qR61_24 pR61_16

private noncomputable def vR61_8 : Nat :=
  sevenBlock! R 4312 13 6 1 8 8 vR61_16

private theorem pR61_8 :
    Dense.pack ((R.drop 8).take 8) 4312 13 6 1 vR61_16 = vR61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_8 : Dense.pack (R.drop 8) 4312 13 6 1 0 = vR61_8 :=
  Dense.suffix (start := 8) (count := 8) qR61_16 pR61_8

private theorem pR61_0 : Dense.pack (R.take 8) 4312 13 6 1 vR61_8 = vL61_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_0 : Dense.pack R 4312 13 6 1 0 = vL61_0 :=
  Dense.first (count := 8) qR61_8 pR61_0

theorem joinedA61 : Dense.widePack L 4312 13 6 1 0 = Dense.widePack R 4312 13 6 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL61_0.trans qR61_0.symm

end Erdos699.Peaks.Eight.P3150Case172
