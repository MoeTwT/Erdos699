module

public import Erdos699.EightPoly3150AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 3
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL30_168 : Nat :=
  sevenBlock! L 4312 25 3 0 168 5 0

private theorem qL30_168 : Dense.pack (L.drop 168) 4312 25 3 0 0 = vL30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL30_160 : Nat :=
  sevenBlock! L 4312 25 3 0 160 8 vL30_168

private theorem pL30_160 :
    Dense.pack ((L.drop 160).take 8) 4312 25 3 0 vL30_168 = vL30_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_160 : Dense.pack (L.drop 160) 4312 25 3 0 0 = vL30_160 :=
  Dense.suffix (start := 160) (count := 8) qL30_168 pL30_160

private noncomputable def vL30_152 : Nat :=
  sevenBlock! L 4312 25 3 0 152 8 vL30_160

private theorem pL30_152 :
    Dense.pack ((L.drop 152).take 8) 4312 25 3 0 vL30_160 = vL30_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_152 : Dense.pack (L.drop 152) 4312 25 3 0 0 = vL30_152 :=
  Dense.suffix (start := 152) (count := 8) qL30_160 pL30_152

private noncomputable def vL30_144 : Nat :=
  sevenBlock! L 4312 25 3 0 144 8 vL30_152

private theorem pL30_144 :
    Dense.pack ((L.drop 144).take 8) 4312 25 3 0 vL30_152 = vL30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_144 : Dense.pack (L.drop 144) 4312 25 3 0 0 = vL30_144 :=
  Dense.suffix (start := 144) (count := 8) qL30_152 pL30_144

private noncomputable def vL30_136 : Nat :=
  sevenBlock! L 4312 25 3 0 136 8 vL30_144

private theorem pL30_136 :
    Dense.pack ((L.drop 136).take 8) 4312 25 3 0 vL30_144 = vL30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_136 : Dense.pack (L.drop 136) 4312 25 3 0 0 = vL30_136 :=
  Dense.suffix (start := 136) (count := 8) qL30_144 pL30_136

private noncomputable def vL30_128 : Nat :=
  sevenBlock! L 4312 25 3 0 128 8 vL30_136

private theorem pL30_128 :
    Dense.pack ((L.drop 128).take 8) 4312 25 3 0 vL30_136 = vL30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_128 : Dense.pack (L.drop 128) 4312 25 3 0 0 = vL30_128 :=
  Dense.suffix (start := 128) (count := 8) qL30_136 pL30_128

private noncomputable def vL30_120 : Nat :=
  sevenBlock! L 4312 25 3 0 120 8 vL30_128

private theorem pL30_120 :
    Dense.pack ((L.drop 120).take 8) 4312 25 3 0 vL30_128 = vL30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_120 : Dense.pack (L.drop 120) 4312 25 3 0 0 = vL30_120 :=
  Dense.suffix (start := 120) (count := 8) qL30_128 pL30_120

private noncomputable def vL30_112 : Nat :=
  sevenBlock! L 4312 25 3 0 112 8 vL30_120

private theorem pL30_112 :
    Dense.pack ((L.drop 112).take 8) 4312 25 3 0 vL30_120 = vL30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_112 : Dense.pack (L.drop 112) 4312 25 3 0 0 = vL30_112 :=
  Dense.suffix (start := 112) (count := 8) qL30_120 pL30_112

private noncomputable def vL30_104 : Nat :=
  sevenBlock! L 4312 25 3 0 104 8 vL30_112

private theorem pL30_104 :
    Dense.pack ((L.drop 104).take 8) 4312 25 3 0 vL30_112 = vL30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_104 : Dense.pack (L.drop 104) 4312 25 3 0 0 = vL30_104 :=
  Dense.suffix (start := 104) (count := 8) qL30_112 pL30_104

private noncomputable def vL30_96 : Nat :=
  sevenBlock! L 4312 25 3 0 96 8 vL30_104

private theorem pL30_96 :
    Dense.pack ((L.drop 96).take 8) 4312 25 3 0 vL30_104 = vL30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_96 : Dense.pack (L.drop 96) 4312 25 3 0 0 = vL30_96 :=
  Dense.suffix (start := 96) (count := 8) qL30_104 pL30_96

private noncomputable def vL30_88 : Nat :=
  sevenBlock! L 4312 25 3 0 88 8 vL30_96

private theorem pL30_88 :
    Dense.pack ((L.drop 88).take 8) 4312 25 3 0 vL30_96 = vL30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_88 : Dense.pack (L.drop 88) 4312 25 3 0 0 = vL30_88 :=
  Dense.suffix (start := 88) (count := 8) qL30_96 pL30_88

private noncomputable def vL30_80 : Nat :=
  sevenBlock! L 4312 25 3 0 80 8 vL30_88

private theorem pL30_80 :
    Dense.pack ((L.drop 80).take 8) 4312 25 3 0 vL30_88 = vL30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_80 : Dense.pack (L.drop 80) 4312 25 3 0 0 = vL30_80 :=
  Dense.suffix (start := 80) (count := 8) qL30_88 pL30_80

private noncomputable def vL30_72 : Nat :=
  sevenBlock! L 4312 25 3 0 72 8 vL30_80

private theorem pL30_72 :
    Dense.pack ((L.drop 72).take 8) 4312 25 3 0 vL30_80 = vL30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_72 : Dense.pack (L.drop 72) 4312 25 3 0 0 = vL30_72 :=
  Dense.suffix (start := 72) (count := 8) qL30_80 pL30_72

private noncomputable def vL30_64 : Nat :=
  sevenBlock! L 4312 25 3 0 64 8 vL30_72

private theorem pL30_64 :
    Dense.pack ((L.drop 64).take 8) 4312 25 3 0 vL30_72 = vL30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_64 : Dense.pack (L.drop 64) 4312 25 3 0 0 = vL30_64 :=
  Dense.suffix (start := 64) (count := 8) qL30_72 pL30_64

private noncomputable def vL30_56 : Nat :=
  sevenBlock! L 4312 25 3 0 56 8 vL30_64

private theorem pL30_56 :
    Dense.pack ((L.drop 56).take 8) 4312 25 3 0 vL30_64 = vL30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_56 : Dense.pack (L.drop 56) 4312 25 3 0 0 = vL30_56 :=
  Dense.suffix (start := 56) (count := 8) qL30_64 pL30_56

private noncomputable def vL30_48 : Nat :=
  sevenBlock! L 4312 25 3 0 48 8 vL30_56

private theorem pL30_48 :
    Dense.pack ((L.drop 48).take 8) 4312 25 3 0 vL30_56 = vL30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_48 : Dense.pack (L.drop 48) 4312 25 3 0 0 = vL30_48 :=
  Dense.suffix (start := 48) (count := 8) qL30_56 pL30_48

private noncomputable def vL30_40 : Nat :=
  sevenBlock! L 4312 25 3 0 40 8 vL30_48

private theorem pL30_40 :
    Dense.pack ((L.drop 40).take 8) 4312 25 3 0 vL30_48 = vL30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_40 : Dense.pack (L.drop 40) 4312 25 3 0 0 = vL30_40 :=
  Dense.suffix (start := 40) (count := 8) qL30_48 pL30_40

private noncomputable def vL30_32 : Nat :=
  sevenBlock! L 4312 25 3 0 32 8 vL30_40

private theorem pL30_32 :
    Dense.pack ((L.drop 32).take 8) 4312 25 3 0 vL30_40 = vL30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_32 : Dense.pack (L.drop 32) 4312 25 3 0 0 = vL30_32 :=
  Dense.suffix (start := 32) (count := 8) qL30_40 pL30_32

private noncomputable def vL30_24 : Nat :=
  sevenBlock! L 4312 25 3 0 24 8 vL30_32

private theorem pL30_24 :
    Dense.pack ((L.drop 24).take 8) 4312 25 3 0 vL30_32 = vL30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_24 : Dense.pack (L.drop 24) 4312 25 3 0 0 = vL30_24 :=
  Dense.suffix (start := 24) (count := 8) qL30_32 pL30_24

private noncomputable def vL30_16 : Nat :=
  sevenBlock! L 4312 25 3 0 16 8 vL30_24

private theorem pL30_16 :
    Dense.pack ((L.drop 16).take 8) 4312 25 3 0 vL30_24 = vL30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_16 : Dense.pack (L.drop 16) 4312 25 3 0 0 = vL30_16 :=
  Dense.suffix (start := 16) (count := 8) qL30_24 pL30_16

private noncomputable def vL30_8 : Nat :=
  sevenBlock! L 4312 25 3 0 8 8 vL30_16

private theorem pL30_8 :
    Dense.pack ((L.drop 8).take 8) 4312 25 3 0 vL30_16 = vL30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_8 : Dense.pack (L.drop 8) 4312 25 3 0 0 = vL30_8 :=
  Dense.suffix (start := 8) (count := 8) qL30_16 pL30_8

private noncomputable def vL30_0 : Nat :=
  sevenBlock! L 4312 25 3 0 0 8 vL30_8

private theorem pL30_0 : Dense.pack (L.take 8) 4312 25 3 0 vL30_8 = vL30_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_0 : Dense.pack L 4312 25 3 0 0 = vL30_0 :=
  Dense.first (count := 8) qL30_8 pL30_0

private noncomputable def vR30_168 : Nat :=
  sevenBlock! R 4312 25 3 0 168 5 0

private theorem qR30_168 : Dense.pack (R.drop 168) 4312 25 3 0 0 = vR30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR30_160 : Nat :=
  sevenBlock! R 4312 25 3 0 160 8 vR30_168

private theorem pR30_160 :
    Dense.pack ((R.drop 160).take 8) 4312 25 3 0 vR30_168 = vR30_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_160 : Dense.pack (R.drop 160) 4312 25 3 0 0 = vR30_160 :=
  Dense.suffix (start := 160) (count := 8) qR30_168 pR30_160

private noncomputable def vR30_152 : Nat :=
  sevenBlock! R 4312 25 3 0 152 8 vR30_160

private theorem pR30_152 :
    Dense.pack ((R.drop 152).take 8) 4312 25 3 0 vR30_160 = vR30_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_152 : Dense.pack (R.drop 152) 4312 25 3 0 0 = vR30_152 :=
  Dense.suffix (start := 152) (count := 8) qR30_160 pR30_152

private noncomputable def vR30_144 : Nat :=
  sevenBlock! R 4312 25 3 0 144 8 vR30_152

private theorem pR30_144 :
    Dense.pack ((R.drop 144).take 8) 4312 25 3 0 vR30_152 = vR30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_144 : Dense.pack (R.drop 144) 4312 25 3 0 0 = vR30_144 :=
  Dense.suffix (start := 144) (count := 8) qR30_152 pR30_144

private noncomputable def vR30_136 : Nat :=
  sevenBlock! R 4312 25 3 0 136 8 vR30_144

private theorem pR30_136 :
    Dense.pack ((R.drop 136).take 8) 4312 25 3 0 vR30_144 = vR30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_136 : Dense.pack (R.drop 136) 4312 25 3 0 0 = vR30_136 :=
  Dense.suffix (start := 136) (count := 8) qR30_144 pR30_136

private noncomputable def vR30_128 : Nat :=
  sevenBlock! R 4312 25 3 0 128 8 vR30_136

private theorem pR30_128 :
    Dense.pack ((R.drop 128).take 8) 4312 25 3 0 vR30_136 = vR30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_128 : Dense.pack (R.drop 128) 4312 25 3 0 0 = vR30_128 :=
  Dense.suffix (start := 128) (count := 8) qR30_136 pR30_128

private noncomputable def vR30_120 : Nat :=
  sevenBlock! R 4312 25 3 0 120 8 vR30_128

private theorem pR30_120 :
    Dense.pack ((R.drop 120).take 8) 4312 25 3 0 vR30_128 = vR30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_120 : Dense.pack (R.drop 120) 4312 25 3 0 0 = vR30_120 :=
  Dense.suffix (start := 120) (count := 8) qR30_128 pR30_120

private noncomputable def vR30_112 : Nat :=
  sevenBlock! R 4312 25 3 0 112 8 vR30_120

private theorem pR30_112 :
    Dense.pack ((R.drop 112).take 8) 4312 25 3 0 vR30_120 = vR30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_112 : Dense.pack (R.drop 112) 4312 25 3 0 0 = vR30_112 :=
  Dense.suffix (start := 112) (count := 8) qR30_120 pR30_112

private noncomputable def vR30_104 : Nat :=
  sevenBlock! R 4312 25 3 0 104 8 vR30_112

private theorem pR30_104 :
    Dense.pack ((R.drop 104).take 8) 4312 25 3 0 vR30_112 = vR30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_104 : Dense.pack (R.drop 104) 4312 25 3 0 0 = vR30_104 :=
  Dense.suffix (start := 104) (count := 8) qR30_112 pR30_104

private noncomputable def vR30_96 : Nat :=
  sevenBlock! R 4312 25 3 0 96 8 vR30_104

private theorem pR30_96 :
    Dense.pack ((R.drop 96).take 8) 4312 25 3 0 vR30_104 = vR30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_96 : Dense.pack (R.drop 96) 4312 25 3 0 0 = vR30_96 :=
  Dense.suffix (start := 96) (count := 8) qR30_104 pR30_96

private noncomputable def vR30_88 : Nat :=
  sevenBlock! R 4312 25 3 0 88 8 vR30_96

private theorem pR30_88 :
    Dense.pack ((R.drop 88).take 8) 4312 25 3 0 vR30_96 = vR30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_88 : Dense.pack (R.drop 88) 4312 25 3 0 0 = vR30_88 :=
  Dense.suffix (start := 88) (count := 8) qR30_96 pR30_88

private noncomputable def vR30_80 : Nat :=
  sevenBlock! R 4312 25 3 0 80 8 vR30_88

private theorem pR30_80 :
    Dense.pack ((R.drop 80).take 8) 4312 25 3 0 vR30_88 = vR30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_80 : Dense.pack (R.drop 80) 4312 25 3 0 0 = vR30_80 :=
  Dense.suffix (start := 80) (count := 8) qR30_88 pR30_80

private noncomputable def vR30_72 : Nat :=
  sevenBlock! R 4312 25 3 0 72 8 vR30_80

private theorem pR30_72 :
    Dense.pack ((R.drop 72).take 8) 4312 25 3 0 vR30_80 = vR30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_72 : Dense.pack (R.drop 72) 4312 25 3 0 0 = vR30_72 :=
  Dense.suffix (start := 72) (count := 8) qR30_80 pR30_72

private noncomputable def vR30_64 : Nat :=
  sevenBlock! R 4312 25 3 0 64 8 vR30_72

private theorem pR30_64 :
    Dense.pack ((R.drop 64).take 8) 4312 25 3 0 vR30_72 = vR30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_64 : Dense.pack (R.drop 64) 4312 25 3 0 0 = vR30_64 :=
  Dense.suffix (start := 64) (count := 8) qR30_72 pR30_64

private noncomputable def vR30_56 : Nat :=
  sevenBlock! R 4312 25 3 0 56 8 vR30_64

private theorem pR30_56 :
    Dense.pack ((R.drop 56).take 8) 4312 25 3 0 vR30_64 = vR30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_56 : Dense.pack (R.drop 56) 4312 25 3 0 0 = vR30_56 :=
  Dense.suffix (start := 56) (count := 8) qR30_64 pR30_56

private noncomputable def vR30_48 : Nat :=
  sevenBlock! R 4312 25 3 0 48 8 vR30_56

private theorem pR30_48 :
    Dense.pack ((R.drop 48).take 8) 4312 25 3 0 vR30_56 = vR30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_48 : Dense.pack (R.drop 48) 4312 25 3 0 0 = vR30_48 :=
  Dense.suffix (start := 48) (count := 8) qR30_56 pR30_48

private noncomputable def vR30_40 : Nat :=
  sevenBlock! R 4312 25 3 0 40 8 vR30_48

private theorem pR30_40 :
    Dense.pack ((R.drop 40).take 8) 4312 25 3 0 vR30_48 = vR30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_40 : Dense.pack (R.drop 40) 4312 25 3 0 0 = vR30_40 :=
  Dense.suffix (start := 40) (count := 8) qR30_48 pR30_40

private noncomputable def vR30_32 : Nat :=
  sevenBlock! R 4312 25 3 0 32 8 vR30_40

private theorem pR30_32 :
    Dense.pack ((R.drop 32).take 8) 4312 25 3 0 vR30_40 = vR30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_32 : Dense.pack (R.drop 32) 4312 25 3 0 0 = vR30_32 :=
  Dense.suffix (start := 32) (count := 8) qR30_40 pR30_32

private noncomputable def vR30_24 : Nat :=
  sevenBlock! R 4312 25 3 0 24 8 vR30_32

private theorem pR30_24 :
    Dense.pack ((R.drop 24).take 8) 4312 25 3 0 vR30_32 = vR30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_24 : Dense.pack (R.drop 24) 4312 25 3 0 0 = vR30_24 :=
  Dense.suffix (start := 24) (count := 8) qR30_32 pR30_24

private noncomputable def vR30_16 : Nat :=
  sevenBlock! R 4312 25 3 0 16 8 vR30_24

private theorem pR30_16 :
    Dense.pack ((R.drop 16).take 8) 4312 25 3 0 vR30_24 = vR30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_16 : Dense.pack (R.drop 16) 4312 25 3 0 0 = vR30_16 :=
  Dense.suffix (start := 16) (count := 8) qR30_24 pR30_16

private noncomputable def vR30_8 : Nat :=
  sevenBlock! R 4312 25 3 0 8 8 vR30_16

private theorem pR30_8 :
    Dense.pack ((R.drop 8).take 8) 4312 25 3 0 vR30_16 = vR30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_8 : Dense.pack (R.drop 8) 4312 25 3 0 0 = vR30_8 :=
  Dense.suffix (start := 8) (count := 8) qR30_16 pR30_8

private theorem pR30_0 : Dense.pack (R.take 8) 4312 25 3 0 vR30_8 = vL30_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_0 : Dense.pack R 4312 25 3 0 0 = vL30_0 :=
  Dense.first (count := 8) qR30_8 pR30_0

theorem joinedA30 : Dense.widePack L 4312 25 3 0 0 = Dense.widePack R 4312 25 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL30_0.trans qR30_0.symm

private noncomputable def vL31_168 : Nat :=
  sevenBlock! L 4312 37 3 1 168 5 0

private theorem qL31_168 : Dense.pack (L.drop 168) 4312 37 3 1 0 = vL31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL31_160 : Nat :=
  sevenBlock! L 4312 37 3 1 160 8 vL31_168

private theorem pL31_160 :
    Dense.pack ((L.drop 160).take 8) 4312 37 3 1 vL31_168 = vL31_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_160 : Dense.pack (L.drop 160) 4312 37 3 1 0 = vL31_160 :=
  Dense.suffix (start := 160) (count := 8) qL31_168 pL31_160

private noncomputable def vL31_152 : Nat :=
  sevenBlock! L 4312 37 3 1 152 8 vL31_160

private theorem pL31_152 :
    Dense.pack ((L.drop 152).take 8) 4312 37 3 1 vL31_160 = vL31_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_152 : Dense.pack (L.drop 152) 4312 37 3 1 0 = vL31_152 :=
  Dense.suffix (start := 152) (count := 8) qL31_160 pL31_152

private noncomputable def vL31_144 : Nat :=
  sevenBlock! L 4312 37 3 1 144 8 vL31_152

private theorem pL31_144 :
    Dense.pack ((L.drop 144).take 8) 4312 37 3 1 vL31_152 = vL31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_144 : Dense.pack (L.drop 144) 4312 37 3 1 0 = vL31_144 :=
  Dense.suffix (start := 144) (count := 8) qL31_152 pL31_144

private noncomputable def vL31_136 : Nat :=
  sevenBlock! L 4312 37 3 1 136 8 vL31_144

private theorem pL31_136 :
    Dense.pack ((L.drop 136).take 8) 4312 37 3 1 vL31_144 = vL31_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_136 : Dense.pack (L.drop 136) 4312 37 3 1 0 = vL31_136 :=
  Dense.suffix (start := 136) (count := 8) qL31_144 pL31_136

private noncomputable def vL31_128 : Nat :=
  sevenBlock! L 4312 37 3 1 128 8 vL31_136

private theorem pL31_128 :
    Dense.pack ((L.drop 128).take 8) 4312 37 3 1 vL31_136 = vL31_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_128 : Dense.pack (L.drop 128) 4312 37 3 1 0 = vL31_128 :=
  Dense.suffix (start := 128) (count := 8) qL31_136 pL31_128

private noncomputable def vL31_120 : Nat :=
  sevenBlock! L 4312 37 3 1 120 8 vL31_128

private theorem pL31_120 :
    Dense.pack ((L.drop 120).take 8) 4312 37 3 1 vL31_128 = vL31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_120 : Dense.pack (L.drop 120) 4312 37 3 1 0 = vL31_120 :=
  Dense.suffix (start := 120) (count := 8) qL31_128 pL31_120

private noncomputable def vL31_112 : Nat :=
  sevenBlock! L 4312 37 3 1 112 8 vL31_120

private theorem pL31_112 :
    Dense.pack ((L.drop 112).take 8) 4312 37 3 1 vL31_120 = vL31_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_112 : Dense.pack (L.drop 112) 4312 37 3 1 0 = vL31_112 :=
  Dense.suffix (start := 112) (count := 8) qL31_120 pL31_112

private noncomputable def vL31_104 : Nat :=
  sevenBlock! L 4312 37 3 1 104 8 vL31_112

private theorem pL31_104 :
    Dense.pack ((L.drop 104).take 8) 4312 37 3 1 vL31_112 = vL31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_104 : Dense.pack (L.drop 104) 4312 37 3 1 0 = vL31_104 :=
  Dense.suffix (start := 104) (count := 8) qL31_112 pL31_104

private noncomputable def vL31_96 : Nat :=
  sevenBlock! L 4312 37 3 1 96 8 vL31_104

private theorem pL31_96 :
    Dense.pack ((L.drop 96).take 8) 4312 37 3 1 vL31_104 = vL31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_96 : Dense.pack (L.drop 96) 4312 37 3 1 0 = vL31_96 :=
  Dense.suffix (start := 96) (count := 8) qL31_104 pL31_96

private noncomputable def vL31_88 : Nat :=
  sevenBlock! L 4312 37 3 1 88 8 vL31_96

private theorem pL31_88 :
    Dense.pack ((L.drop 88).take 8) 4312 37 3 1 vL31_96 = vL31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_88 : Dense.pack (L.drop 88) 4312 37 3 1 0 = vL31_88 :=
  Dense.suffix (start := 88) (count := 8) qL31_96 pL31_88

private noncomputable def vL31_80 : Nat :=
  sevenBlock! L 4312 37 3 1 80 8 vL31_88

private theorem pL31_80 :
    Dense.pack ((L.drop 80).take 8) 4312 37 3 1 vL31_88 = vL31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_80 : Dense.pack (L.drop 80) 4312 37 3 1 0 = vL31_80 :=
  Dense.suffix (start := 80) (count := 8) qL31_88 pL31_80

private noncomputable def vL31_72 : Nat :=
  sevenBlock! L 4312 37 3 1 72 8 vL31_80

private theorem pL31_72 :
    Dense.pack ((L.drop 72).take 8) 4312 37 3 1 vL31_80 = vL31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_72 : Dense.pack (L.drop 72) 4312 37 3 1 0 = vL31_72 :=
  Dense.suffix (start := 72) (count := 8) qL31_80 pL31_72

private noncomputable def vL31_64 : Nat :=
  sevenBlock! L 4312 37 3 1 64 8 vL31_72

private theorem pL31_64 :
    Dense.pack ((L.drop 64).take 8) 4312 37 3 1 vL31_72 = vL31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_64 : Dense.pack (L.drop 64) 4312 37 3 1 0 = vL31_64 :=
  Dense.suffix (start := 64) (count := 8) qL31_72 pL31_64

private noncomputable def vL31_56 : Nat :=
  sevenBlock! L 4312 37 3 1 56 8 vL31_64

private theorem pL31_56 :
    Dense.pack ((L.drop 56).take 8) 4312 37 3 1 vL31_64 = vL31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_56 : Dense.pack (L.drop 56) 4312 37 3 1 0 = vL31_56 :=
  Dense.suffix (start := 56) (count := 8) qL31_64 pL31_56

private noncomputable def vL31_48 : Nat :=
  sevenBlock! L 4312 37 3 1 48 8 vL31_56

private theorem pL31_48 :
    Dense.pack ((L.drop 48).take 8) 4312 37 3 1 vL31_56 = vL31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_48 : Dense.pack (L.drop 48) 4312 37 3 1 0 = vL31_48 :=
  Dense.suffix (start := 48) (count := 8) qL31_56 pL31_48

private noncomputable def vL31_40 : Nat :=
  sevenBlock! L 4312 37 3 1 40 8 vL31_48

private theorem pL31_40 :
    Dense.pack ((L.drop 40).take 8) 4312 37 3 1 vL31_48 = vL31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_40 : Dense.pack (L.drop 40) 4312 37 3 1 0 = vL31_40 :=
  Dense.suffix (start := 40) (count := 8) qL31_48 pL31_40

private noncomputable def vL31_32 : Nat :=
  sevenBlock! L 4312 37 3 1 32 8 vL31_40

private theorem pL31_32 :
    Dense.pack ((L.drop 32).take 8) 4312 37 3 1 vL31_40 = vL31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_32 : Dense.pack (L.drop 32) 4312 37 3 1 0 = vL31_32 :=
  Dense.suffix (start := 32) (count := 8) qL31_40 pL31_32

private noncomputable def vL31_24 : Nat :=
  sevenBlock! L 4312 37 3 1 24 8 vL31_32

private theorem pL31_24 :
    Dense.pack ((L.drop 24).take 8) 4312 37 3 1 vL31_32 = vL31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_24 : Dense.pack (L.drop 24) 4312 37 3 1 0 = vL31_24 :=
  Dense.suffix (start := 24) (count := 8) qL31_32 pL31_24

private noncomputable def vL31_16 : Nat :=
  sevenBlock! L 4312 37 3 1 16 8 vL31_24

private theorem pL31_16 :
    Dense.pack ((L.drop 16).take 8) 4312 37 3 1 vL31_24 = vL31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_16 : Dense.pack (L.drop 16) 4312 37 3 1 0 = vL31_16 :=
  Dense.suffix (start := 16) (count := 8) qL31_24 pL31_16

private noncomputable def vL31_8 : Nat :=
  sevenBlock! L 4312 37 3 1 8 8 vL31_16

private theorem pL31_8 :
    Dense.pack ((L.drop 8).take 8) 4312 37 3 1 vL31_16 = vL31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_8 : Dense.pack (L.drop 8) 4312 37 3 1 0 = vL31_8 :=
  Dense.suffix (start := 8) (count := 8) qL31_16 pL31_8

private noncomputable def vL31_0 : Nat :=
  sevenBlock! L 4312 37 3 1 0 8 vL31_8

private theorem pL31_0 : Dense.pack (L.take 8) 4312 37 3 1 vL31_8 = vL31_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_0 : Dense.pack L 4312 37 3 1 0 = vL31_0 :=
  Dense.first (count := 8) qL31_8 pL31_0

private noncomputable def vR31_168 : Nat :=
  sevenBlock! R 4312 37 3 1 168 5 0

private theorem qR31_168 : Dense.pack (R.drop 168) 4312 37 3 1 0 = vR31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR31_160 : Nat :=
  sevenBlock! R 4312 37 3 1 160 8 vR31_168

private theorem pR31_160 :
    Dense.pack ((R.drop 160).take 8) 4312 37 3 1 vR31_168 = vR31_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_160 : Dense.pack (R.drop 160) 4312 37 3 1 0 = vR31_160 :=
  Dense.suffix (start := 160) (count := 8) qR31_168 pR31_160

private noncomputable def vR31_152 : Nat :=
  sevenBlock! R 4312 37 3 1 152 8 vR31_160

private theorem pR31_152 :
    Dense.pack ((R.drop 152).take 8) 4312 37 3 1 vR31_160 = vR31_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_152 : Dense.pack (R.drop 152) 4312 37 3 1 0 = vR31_152 :=
  Dense.suffix (start := 152) (count := 8) qR31_160 pR31_152

private noncomputable def vR31_144 : Nat :=
  sevenBlock! R 4312 37 3 1 144 8 vR31_152

private theorem pR31_144 :
    Dense.pack ((R.drop 144).take 8) 4312 37 3 1 vR31_152 = vR31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_144 : Dense.pack (R.drop 144) 4312 37 3 1 0 = vR31_144 :=
  Dense.suffix (start := 144) (count := 8) qR31_152 pR31_144

private noncomputable def vR31_136 : Nat :=
  sevenBlock! R 4312 37 3 1 136 8 vR31_144

private theorem pR31_136 :
    Dense.pack ((R.drop 136).take 8) 4312 37 3 1 vR31_144 = vR31_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_136 : Dense.pack (R.drop 136) 4312 37 3 1 0 = vR31_136 :=
  Dense.suffix (start := 136) (count := 8) qR31_144 pR31_136

private noncomputable def vR31_128 : Nat :=
  sevenBlock! R 4312 37 3 1 128 8 vR31_136

private theorem pR31_128 :
    Dense.pack ((R.drop 128).take 8) 4312 37 3 1 vR31_136 = vR31_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_128 : Dense.pack (R.drop 128) 4312 37 3 1 0 = vR31_128 :=
  Dense.suffix (start := 128) (count := 8) qR31_136 pR31_128

private noncomputable def vR31_120 : Nat :=
  sevenBlock! R 4312 37 3 1 120 8 vR31_128

private theorem pR31_120 :
    Dense.pack ((R.drop 120).take 8) 4312 37 3 1 vR31_128 = vR31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_120 : Dense.pack (R.drop 120) 4312 37 3 1 0 = vR31_120 :=
  Dense.suffix (start := 120) (count := 8) qR31_128 pR31_120

private noncomputable def vR31_112 : Nat :=
  sevenBlock! R 4312 37 3 1 112 8 vR31_120

private theorem pR31_112 :
    Dense.pack ((R.drop 112).take 8) 4312 37 3 1 vR31_120 = vR31_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_112 : Dense.pack (R.drop 112) 4312 37 3 1 0 = vR31_112 :=
  Dense.suffix (start := 112) (count := 8) qR31_120 pR31_112

private noncomputable def vR31_104 : Nat :=
  sevenBlock! R 4312 37 3 1 104 8 vR31_112

private theorem pR31_104 :
    Dense.pack ((R.drop 104).take 8) 4312 37 3 1 vR31_112 = vR31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_104 : Dense.pack (R.drop 104) 4312 37 3 1 0 = vR31_104 :=
  Dense.suffix (start := 104) (count := 8) qR31_112 pR31_104

private noncomputable def vR31_96 : Nat :=
  sevenBlock! R 4312 37 3 1 96 8 vR31_104

private theorem pR31_96 :
    Dense.pack ((R.drop 96).take 8) 4312 37 3 1 vR31_104 = vR31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_96 : Dense.pack (R.drop 96) 4312 37 3 1 0 = vR31_96 :=
  Dense.suffix (start := 96) (count := 8) qR31_104 pR31_96

private noncomputable def vR31_88 : Nat :=
  sevenBlock! R 4312 37 3 1 88 8 vR31_96

private theorem pR31_88 :
    Dense.pack ((R.drop 88).take 8) 4312 37 3 1 vR31_96 = vR31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_88 : Dense.pack (R.drop 88) 4312 37 3 1 0 = vR31_88 :=
  Dense.suffix (start := 88) (count := 8) qR31_96 pR31_88

private noncomputable def vR31_80 : Nat :=
  sevenBlock! R 4312 37 3 1 80 8 vR31_88

private theorem pR31_80 :
    Dense.pack ((R.drop 80).take 8) 4312 37 3 1 vR31_88 = vR31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_80 : Dense.pack (R.drop 80) 4312 37 3 1 0 = vR31_80 :=
  Dense.suffix (start := 80) (count := 8) qR31_88 pR31_80

private noncomputable def vR31_72 : Nat :=
  sevenBlock! R 4312 37 3 1 72 8 vR31_80

private theorem pR31_72 :
    Dense.pack ((R.drop 72).take 8) 4312 37 3 1 vR31_80 = vR31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_72 : Dense.pack (R.drop 72) 4312 37 3 1 0 = vR31_72 :=
  Dense.suffix (start := 72) (count := 8) qR31_80 pR31_72

private noncomputable def vR31_64 : Nat :=
  sevenBlock! R 4312 37 3 1 64 8 vR31_72

private theorem pR31_64 :
    Dense.pack ((R.drop 64).take 8) 4312 37 3 1 vR31_72 = vR31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_64 : Dense.pack (R.drop 64) 4312 37 3 1 0 = vR31_64 :=
  Dense.suffix (start := 64) (count := 8) qR31_72 pR31_64

private noncomputable def vR31_56 : Nat :=
  sevenBlock! R 4312 37 3 1 56 8 vR31_64

private theorem pR31_56 :
    Dense.pack ((R.drop 56).take 8) 4312 37 3 1 vR31_64 = vR31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_56 : Dense.pack (R.drop 56) 4312 37 3 1 0 = vR31_56 :=
  Dense.suffix (start := 56) (count := 8) qR31_64 pR31_56

private noncomputable def vR31_48 : Nat :=
  sevenBlock! R 4312 37 3 1 48 8 vR31_56

private theorem pR31_48 :
    Dense.pack ((R.drop 48).take 8) 4312 37 3 1 vR31_56 = vR31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_48 : Dense.pack (R.drop 48) 4312 37 3 1 0 = vR31_48 :=
  Dense.suffix (start := 48) (count := 8) qR31_56 pR31_48

private noncomputable def vR31_40 : Nat :=
  sevenBlock! R 4312 37 3 1 40 8 vR31_48

private theorem pR31_40 :
    Dense.pack ((R.drop 40).take 8) 4312 37 3 1 vR31_48 = vR31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_40 : Dense.pack (R.drop 40) 4312 37 3 1 0 = vR31_40 :=
  Dense.suffix (start := 40) (count := 8) qR31_48 pR31_40

private noncomputable def vR31_32 : Nat :=
  sevenBlock! R 4312 37 3 1 32 8 vR31_40

private theorem pR31_32 :
    Dense.pack ((R.drop 32).take 8) 4312 37 3 1 vR31_40 = vR31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_32 : Dense.pack (R.drop 32) 4312 37 3 1 0 = vR31_32 :=
  Dense.suffix (start := 32) (count := 8) qR31_40 pR31_32

private noncomputable def vR31_24 : Nat :=
  sevenBlock! R 4312 37 3 1 24 8 vR31_32

private theorem pR31_24 :
    Dense.pack ((R.drop 24).take 8) 4312 37 3 1 vR31_32 = vR31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_24 : Dense.pack (R.drop 24) 4312 37 3 1 0 = vR31_24 :=
  Dense.suffix (start := 24) (count := 8) qR31_32 pR31_24

private noncomputable def vR31_16 : Nat :=
  sevenBlock! R 4312 37 3 1 16 8 vR31_24

private theorem pR31_16 :
    Dense.pack ((R.drop 16).take 8) 4312 37 3 1 vR31_24 = vR31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_16 : Dense.pack (R.drop 16) 4312 37 3 1 0 = vR31_16 :=
  Dense.suffix (start := 16) (count := 8) qR31_24 pR31_16

private noncomputable def vR31_8 : Nat :=
  sevenBlock! R 4312 37 3 1 8 8 vR31_16

private theorem pR31_8 :
    Dense.pack ((R.drop 8).take 8) 4312 37 3 1 vR31_16 = vR31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_8 : Dense.pack (R.drop 8) 4312 37 3 1 0 = vR31_8 :=
  Dense.suffix (start := 8) (count := 8) qR31_16 pR31_8

private theorem pR31_0 : Dense.pack (R.take 8) 4312 37 3 1 vR31_8 = vL31_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_0 : Dense.pack R 4312 37 3 1 0 = vL31_0 :=
  Dense.first (count := 8) qR31_8 pR31_0

theorem joinedA31 : Dense.widePack L 4312 37 3 1 0 = Dense.widePack R 4312 37 3 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL31_0.trans qR31_0.symm

private noncomputable def vL32_168 : Nat :=
  sevenBlock! L 4312 20 3 2 168 5 0

private theorem qL32_168 : Dense.pack (L.drop 168) 4312 20 3 2 0 = vL32_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL32_160 : Nat :=
  sevenBlock! L 4312 20 3 2 160 8 vL32_168

private theorem pL32_160 :
    Dense.pack ((L.drop 160).take 8) 4312 20 3 2 vL32_168 = vL32_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_160 : Dense.pack (L.drop 160) 4312 20 3 2 0 = vL32_160 :=
  Dense.suffix (start := 160) (count := 8) qL32_168 pL32_160

private noncomputable def vL32_152 : Nat :=
  sevenBlock! L 4312 20 3 2 152 8 vL32_160

private theorem pL32_152 :
    Dense.pack ((L.drop 152).take 8) 4312 20 3 2 vL32_160 = vL32_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_152 : Dense.pack (L.drop 152) 4312 20 3 2 0 = vL32_152 :=
  Dense.suffix (start := 152) (count := 8) qL32_160 pL32_152

private noncomputable def vL32_144 : Nat :=
  sevenBlock! L 4312 20 3 2 144 8 vL32_152

private theorem pL32_144 :
    Dense.pack ((L.drop 144).take 8) 4312 20 3 2 vL32_152 = vL32_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_144 : Dense.pack (L.drop 144) 4312 20 3 2 0 = vL32_144 :=
  Dense.suffix (start := 144) (count := 8) qL32_152 pL32_144

private noncomputable def vL32_136 : Nat :=
  sevenBlock! L 4312 20 3 2 136 8 vL32_144

private theorem pL32_136 :
    Dense.pack ((L.drop 136).take 8) 4312 20 3 2 vL32_144 = vL32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_136 : Dense.pack (L.drop 136) 4312 20 3 2 0 = vL32_136 :=
  Dense.suffix (start := 136) (count := 8) qL32_144 pL32_136

private noncomputable def vL32_128 : Nat :=
  sevenBlock! L 4312 20 3 2 128 8 vL32_136

private theorem pL32_128 :
    Dense.pack ((L.drop 128).take 8) 4312 20 3 2 vL32_136 = vL32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_128 : Dense.pack (L.drop 128) 4312 20 3 2 0 = vL32_128 :=
  Dense.suffix (start := 128) (count := 8) qL32_136 pL32_128

private noncomputable def vL32_120 : Nat :=
  sevenBlock! L 4312 20 3 2 120 8 vL32_128

private theorem pL32_120 :
    Dense.pack ((L.drop 120).take 8) 4312 20 3 2 vL32_128 = vL32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_120 : Dense.pack (L.drop 120) 4312 20 3 2 0 = vL32_120 :=
  Dense.suffix (start := 120) (count := 8) qL32_128 pL32_120

private noncomputable def vL32_112 : Nat :=
  sevenBlock! L 4312 20 3 2 112 8 vL32_120

private theorem pL32_112 :
    Dense.pack ((L.drop 112).take 8) 4312 20 3 2 vL32_120 = vL32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_112 : Dense.pack (L.drop 112) 4312 20 3 2 0 = vL32_112 :=
  Dense.suffix (start := 112) (count := 8) qL32_120 pL32_112

private noncomputable def vL32_104 : Nat :=
  sevenBlock! L 4312 20 3 2 104 8 vL32_112

private theorem pL32_104 :
    Dense.pack ((L.drop 104).take 8) 4312 20 3 2 vL32_112 = vL32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_104 : Dense.pack (L.drop 104) 4312 20 3 2 0 = vL32_104 :=
  Dense.suffix (start := 104) (count := 8) qL32_112 pL32_104

private noncomputable def vL32_96 : Nat :=
  sevenBlock! L 4312 20 3 2 96 8 vL32_104

private theorem pL32_96 :
    Dense.pack ((L.drop 96).take 8) 4312 20 3 2 vL32_104 = vL32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_96 : Dense.pack (L.drop 96) 4312 20 3 2 0 = vL32_96 :=
  Dense.suffix (start := 96) (count := 8) qL32_104 pL32_96

private noncomputable def vL32_88 : Nat :=
  sevenBlock! L 4312 20 3 2 88 8 vL32_96

private theorem pL32_88 :
    Dense.pack ((L.drop 88).take 8) 4312 20 3 2 vL32_96 = vL32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_88 : Dense.pack (L.drop 88) 4312 20 3 2 0 = vL32_88 :=
  Dense.suffix (start := 88) (count := 8) qL32_96 pL32_88

private noncomputable def vL32_80 : Nat :=
  sevenBlock! L 4312 20 3 2 80 8 vL32_88

private theorem pL32_80 :
    Dense.pack ((L.drop 80).take 8) 4312 20 3 2 vL32_88 = vL32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_80 : Dense.pack (L.drop 80) 4312 20 3 2 0 = vL32_80 :=
  Dense.suffix (start := 80) (count := 8) qL32_88 pL32_80

private noncomputable def vL32_72 : Nat :=
  sevenBlock! L 4312 20 3 2 72 8 vL32_80

private theorem pL32_72 :
    Dense.pack ((L.drop 72).take 8) 4312 20 3 2 vL32_80 = vL32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_72 : Dense.pack (L.drop 72) 4312 20 3 2 0 = vL32_72 :=
  Dense.suffix (start := 72) (count := 8) qL32_80 pL32_72

private noncomputable def vL32_64 : Nat :=
  sevenBlock! L 4312 20 3 2 64 8 vL32_72

private theorem pL32_64 :
    Dense.pack ((L.drop 64).take 8) 4312 20 3 2 vL32_72 = vL32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_64 : Dense.pack (L.drop 64) 4312 20 3 2 0 = vL32_64 :=
  Dense.suffix (start := 64) (count := 8) qL32_72 pL32_64

private noncomputable def vL32_56 : Nat :=
  sevenBlock! L 4312 20 3 2 56 8 vL32_64

private theorem pL32_56 :
    Dense.pack ((L.drop 56).take 8) 4312 20 3 2 vL32_64 = vL32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_56 : Dense.pack (L.drop 56) 4312 20 3 2 0 = vL32_56 :=
  Dense.suffix (start := 56) (count := 8) qL32_64 pL32_56

private noncomputable def vL32_48 : Nat :=
  sevenBlock! L 4312 20 3 2 48 8 vL32_56

private theorem pL32_48 :
    Dense.pack ((L.drop 48).take 8) 4312 20 3 2 vL32_56 = vL32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_48 : Dense.pack (L.drop 48) 4312 20 3 2 0 = vL32_48 :=
  Dense.suffix (start := 48) (count := 8) qL32_56 pL32_48

private noncomputable def vL32_40 : Nat :=
  sevenBlock! L 4312 20 3 2 40 8 vL32_48

private theorem pL32_40 :
    Dense.pack ((L.drop 40).take 8) 4312 20 3 2 vL32_48 = vL32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_40 : Dense.pack (L.drop 40) 4312 20 3 2 0 = vL32_40 :=
  Dense.suffix (start := 40) (count := 8) qL32_48 pL32_40

private noncomputable def vL32_32 : Nat :=
  sevenBlock! L 4312 20 3 2 32 8 vL32_40

private theorem pL32_32 :
    Dense.pack ((L.drop 32).take 8) 4312 20 3 2 vL32_40 = vL32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_32 : Dense.pack (L.drop 32) 4312 20 3 2 0 = vL32_32 :=
  Dense.suffix (start := 32) (count := 8) qL32_40 pL32_32

private noncomputable def vL32_24 : Nat :=
  sevenBlock! L 4312 20 3 2 24 8 vL32_32

private theorem pL32_24 :
    Dense.pack ((L.drop 24).take 8) 4312 20 3 2 vL32_32 = vL32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_24 : Dense.pack (L.drop 24) 4312 20 3 2 0 = vL32_24 :=
  Dense.suffix (start := 24) (count := 8) qL32_32 pL32_24

private noncomputable def vL32_16 : Nat :=
  sevenBlock! L 4312 20 3 2 16 8 vL32_24

private theorem pL32_16 :
    Dense.pack ((L.drop 16).take 8) 4312 20 3 2 vL32_24 = vL32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_16 : Dense.pack (L.drop 16) 4312 20 3 2 0 = vL32_16 :=
  Dense.suffix (start := 16) (count := 8) qL32_24 pL32_16

private noncomputable def vL32_8 : Nat :=
  sevenBlock! L 4312 20 3 2 8 8 vL32_16

private theorem pL32_8 :
    Dense.pack ((L.drop 8).take 8) 4312 20 3 2 vL32_16 = vL32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_8 : Dense.pack (L.drop 8) 4312 20 3 2 0 = vL32_8 :=
  Dense.suffix (start := 8) (count := 8) qL32_16 pL32_8

private noncomputable def vL32_0 : Nat :=
  sevenBlock! L 4312 20 3 2 0 8 vL32_8

private theorem pL32_0 : Dense.pack (L.take 8) 4312 20 3 2 vL32_8 = vL32_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_0 : Dense.pack L 4312 20 3 2 0 = vL32_0 :=
  Dense.first (count := 8) qL32_8 pL32_0

private noncomputable def vR32_168 : Nat :=
  sevenBlock! R 4312 20 3 2 168 5 0

private theorem qR32_168 : Dense.pack (R.drop 168) 4312 20 3 2 0 = vR32_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR32_160 : Nat :=
  sevenBlock! R 4312 20 3 2 160 8 vR32_168

private theorem pR32_160 :
    Dense.pack ((R.drop 160).take 8) 4312 20 3 2 vR32_168 = vR32_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_160 : Dense.pack (R.drop 160) 4312 20 3 2 0 = vR32_160 :=
  Dense.suffix (start := 160) (count := 8) qR32_168 pR32_160

private noncomputable def vR32_152 : Nat :=
  sevenBlock! R 4312 20 3 2 152 8 vR32_160

private theorem pR32_152 :
    Dense.pack ((R.drop 152).take 8) 4312 20 3 2 vR32_160 = vR32_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_152 : Dense.pack (R.drop 152) 4312 20 3 2 0 = vR32_152 :=
  Dense.suffix (start := 152) (count := 8) qR32_160 pR32_152

private noncomputable def vR32_144 : Nat :=
  sevenBlock! R 4312 20 3 2 144 8 vR32_152

private theorem pR32_144 :
    Dense.pack ((R.drop 144).take 8) 4312 20 3 2 vR32_152 = vR32_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_144 : Dense.pack (R.drop 144) 4312 20 3 2 0 = vR32_144 :=
  Dense.suffix (start := 144) (count := 8) qR32_152 pR32_144

private noncomputable def vR32_136 : Nat :=
  sevenBlock! R 4312 20 3 2 136 8 vR32_144

private theorem pR32_136 :
    Dense.pack ((R.drop 136).take 8) 4312 20 3 2 vR32_144 = vR32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_136 : Dense.pack (R.drop 136) 4312 20 3 2 0 = vR32_136 :=
  Dense.suffix (start := 136) (count := 8) qR32_144 pR32_136

private noncomputable def vR32_128 : Nat :=
  sevenBlock! R 4312 20 3 2 128 8 vR32_136

private theorem pR32_128 :
    Dense.pack ((R.drop 128).take 8) 4312 20 3 2 vR32_136 = vR32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_128 : Dense.pack (R.drop 128) 4312 20 3 2 0 = vR32_128 :=
  Dense.suffix (start := 128) (count := 8) qR32_136 pR32_128

private noncomputable def vR32_120 : Nat :=
  sevenBlock! R 4312 20 3 2 120 8 vR32_128

private theorem pR32_120 :
    Dense.pack ((R.drop 120).take 8) 4312 20 3 2 vR32_128 = vR32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_120 : Dense.pack (R.drop 120) 4312 20 3 2 0 = vR32_120 :=
  Dense.suffix (start := 120) (count := 8) qR32_128 pR32_120

private noncomputable def vR32_112 : Nat :=
  sevenBlock! R 4312 20 3 2 112 8 vR32_120

private theorem pR32_112 :
    Dense.pack ((R.drop 112).take 8) 4312 20 3 2 vR32_120 = vR32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_112 : Dense.pack (R.drop 112) 4312 20 3 2 0 = vR32_112 :=
  Dense.suffix (start := 112) (count := 8) qR32_120 pR32_112

private noncomputable def vR32_104 : Nat :=
  sevenBlock! R 4312 20 3 2 104 8 vR32_112

private theorem pR32_104 :
    Dense.pack ((R.drop 104).take 8) 4312 20 3 2 vR32_112 = vR32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_104 : Dense.pack (R.drop 104) 4312 20 3 2 0 = vR32_104 :=
  Dense.suffix (start := 104) (count := 8) qR32_112 pR32_104

private noncomputable def vR32_96 : Nat :=
  sevenBlock! R 4312 20 3 2 96 8 vR32_104

private theorem pR32_96 :
    Dense.pack ((R.drop 96).take 8) 4312 20 3 2 vR32_104 = vR32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_96 : Dense.pack (R.drop 96) 4312 20 3 2 0 = vR32_96 :=
  Dense.suffix (start := 96) (count := 8) qR32_104 pR32_96

private noncomputable def vR32_88 : Nat :=
  sevenBlock! R 4312 20 3 2 88 8 vR32_96

private theorem pR32_88 :
    Dense.pack ((R.drop 88).take 8) 4312 20 3 2 vR32_96 = vR32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_88 : Dense.pack (R.drop 88) 4312 20 3 2 0 = vR32_88 :=
  Dense.suffix (start := 88) (count := 8) qR32_96 pR32_88

private noncomputable def vR32_80 : Nat :=
  sevenBlock! R 4312 20 3 2 80 8 vR32_88

private theorem pR32_80 :
    Dense.pack ((R.drop 80).take 8) 4312 20 3 2 vR32_88 = vR32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_80 : Dense.pack (R.drop 80) 4312 20 3 2 0 = vR32_80 :=
  Dense.suffix (start := 80) (count := 8) qR32_88 pR32_80

private noncomputable def vR32_72 : Nat :=
  sevenBlock! R 4312 20 3 2 72 8 vR32_80

private theorem pR32_72 :
    Dense.pack ((R.drop 72).take 8) 4312 20 3 2 vR32_80 = vR32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_72 : Dense.pack (R.drop 72) 4312 20 3 2 0 = vR32_72 :=
  Dense.suffix (start := 72) (count := 8) qR32_80 pR32_72

private noncomputable def vR32_64 : Nat :=
  sevenBlock! R 4312 20 3 2 64 8 vR32_72

private theorem pR32_64 :
    Dense.pack ((R.drop 64).take 8) 4312 20 3 2 vR32_72 = vR32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_64 : Dense.pack (R.drop 64) 4312 20 3 2 0 = vR32_64 :=
  Dense.suffix (start := 64) (count := 8) qR32_72 pR32_64

private noncomputable def vR32_56 : Nat :=
  sevenBlock! R 4312 20 3 2 56 8 vR32_64

private theorem pR32_56 :
    Dense.pack ((R.drop 56).take 8) 4312 20 3 2 vR32_64 = vR32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_56 : Dense.pack (R.drop 56) 4312 20 3 2 0 = vR32_56 :=
  Dense.suffix (start := 56) (count := 8) qR32_64 pR32_56

private noncomputable def vR32_48 : Nat :=
  sevenBlock! R 4312 20 3 2 48 8 vR32_56

private theorem pR32_48 :
    Dense.pack ((R.drop 48).take 8) 4312 20 3 2 vR32_56 = vR32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_48 : Dense.pack (R.drop 48) 4312 20 3 2 0 = vR32_48 :=
  Dense.suffix (start := 48) (count := 8) qR32_56 pR32_48

private noncomputable def vR32_40 : Nat :=
  sevenBlock! R 4312 20 3 2 40 8 vR32_48

private theorem pR32_40 :
    Dense.pack ((R.drop 40).take 8) 4312 20 3 2 vR32_48 = vR32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_40 : Dense.pack (R.drop 40) 4312 20 3 2 0 = vR32_40 :=
  Dense.suffix (start := 40) (count := 8) qR32_48 pR32_40

private noncomputable def vR32_32 : Nat :=
  sevenBlock! R 4312 20 3 2 32 8 vR32_40

private theorem pR32_32 :
    Dense.pack ((R.drop 32).take 8) 4312 20 3 2 vR32_40 = vR32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_32 : Dense.pack (R.drop 32) 4312 20 3 2 0 = vR32_32 :=
  Dense.suffix (start := 32) (count := 8) qR32_40 pR32_32

private noncomputable def vR32_24 : Nat :=
  sevenBlock! R 4312 20 3 2 24 8 vR32_32

private theorem pR32_24 :
    Dense.pack ((R.drop 24).take 8) 4312 20 3 2 vR32_32 = vR32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_24 : Dense.pack (R.drop 24) 4312 20 3 2 0 = vR32_24 :=
  Dense.suffix (start := 24) (count := 8) qR32_32 pR32_24

private noncomputable def vR32_16 : Nat :=
  sevenBlock! R 4312 20 3 2 16 8 vR32_24

private theorem pR32_16 :
    Dense.pack ((R.drop 16).take 8) 4312 20 3 2 vR32_24 = vR32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_16 : Dense.pack (R.drop 16) 4312 20 3 2 0 = vR32_16 :=
  Dense.suffix (start := 16) (count := 8) qR32_24 pR32_16

private noncomputable def vR32_8 : Nat :=
  sevenBlock! R 4312 20 3 2 8 8 vR32_16

private theorem pR32_8 :
    Dense.pack ((R.drop 8).take 8) 4312 20 3 2 vR32_16 = vR32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_8 : Dense.pack (R.drop 8) 4312 20 3 2 0 = vR32_8 :=
  Dense.suffix (start := 8) (count := 8) qR32_16 pR32_8

private theorem pR32_0 : Dense.pack (R.take 8) 4312 20 3 2 vR32_8 = vL32_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_0 : Dense.pack R 4312 20 3 2 0 = vL32_0 :=
  Dense.first (count := 8) qR32_8 pR32_0

theorem joinedA32 : Dense.widePack L 4312 20 3 2 0 = Dense.widePack R 4312 20 3 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL32_0.trans qR32_0.symm

private noncomputable def vL33_168 : Nat :=
  sevenBlock! L 4312 45 3 3 168 5 0

private theorem qL33_168 : Dense.pack (L.drop 168) 4312 45 3 3 0 = vL33_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL33_160 : Nat :=
  sevenBlock! L 4312 45 3 3 160 8 vL33_168

private theorem pL33_160 :
    Dense.pack ((L.drop 160).take 8) 4312 45 3 3 vL33_168 = vL33_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_160 : Dense.pack (L.drop 160) 4312 45 3 3 0 = vL33_160 :=
  Dense.suffix (start := 160) (count := 8) qL33_168 pL33_160

private noncomputable def vL33_152 : Nat :=
  sevenBlock! L 4312 45 3 3 152 8 vL33_160

private theorem pL33_152 :
    Dense.pack ((L.drop 152).take 8) 4312 45 3 3 vL33_160 = vL33_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_152 : Dense.pack (L.drop 152) 4312 45 3 3 0 = vL33_152 :=
  Dense.suffix (start := 152) (count := 8) qL33_160 pL33_152

private noncomputable def vL33_144 : Nat :=
  sevenBlock! L 4312 45 3 3 144 8 vL33_152

private theorem pL33_144 :
    Dense.pack ((L.drop 144).take 8) 4312 45 3 3 vL33_152 = vL33_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_144 : Dense.pack (L.drop 144) 4312 45 3 3 0 = vL33_144 :=
  Dense.suffix (start := 144) (count := 8) qL33_152 pL33_144

private noncomputable def vL33_136 : Nat :=
  sevenBlock! L 4312 45 3 3 136 8 vL33_144

private theorem pL33_136 :
    Dense.pack ((L.drop 136).take 8) 4312 45 3 3 vL33_144 = vL33_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_136 : Dense.pack (L.drop 136) 4312 45 3 3 0 = vL33_136 :=
  Dense.suffix (start := 136) (count := 8) qL33_144 pL33_136

private noncomputable def vL33_128 : Nat :=
  sevenBlock! L 4312 45 3 3 128 8 vL33_136

private theorem pL33_128 :
    Dense.pack ((L.drop 128).take 8) 4312 45 3 3 vL33_136 = vL33_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_128 : Dense.pack (L.drop 128) 4312 45 3 3 0 = vL33_128 :=
  Dense.suffix (start := 128) (count := 8) qL33_136 pL33_128

private noncomputable def vL33_120 : Nat :=
  sevenBlock! L 4312 45 3 3 120 8 vL33_128

private theorem pL33_120 :
    Dense.pack ((L.drop 120).take 8) 4312 45 3 3 vL33_128 = vL33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_120 : Dense.pack (L.drop 120) 4312 45 3 3 0 = vL33_120 :=
  Dense.suffix (start := 120) (count := 8) qL33_128 pL33_120

private noncomputable def vL33_112 : Nat :=
  sevenBlock! L 4312 45 3 3 112 8 vL33_120

private theorem pL33_112 :
    Dense.pack ((L.drop 112).take 8) 4312 45 3 3 vL33_120 = vL33_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_112 : Dense.pack (L.drop 112) 4312 45 3 3 0 = vL33_112 :=
  Dense.suffix (start := 112) (count := 8) qL33_120 pL33_112

private noncomputable def vL33_104 : Nat :=
  sevenBlock! L 4312 45 3 3 104 8 vL33_112

private theorem pL33_104 :
    Dense.pack ((L.drop 104).take 8) 4312 45 3 3 vL33_112 = vL33_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_104 : Dense.pack (L.drop 104) 4312 45 3 3 0 = vL33_104 :=
  Dense.suffix (start := 104) (count := 8) qL33_112 pL33_104

private noncomputable def vL33_96 : Nat :=
  sevenBlock! L 4312 45 3 3 96 8 vL33_104

private theorem pL33_96 :
    Dense.pack ((L.drop 96).take 8) 4312 45 3 3 vL33_104 = vL33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_96 : Dense.pack (L.drop 96) 4312 45 3 3 0 = vL33_96 :=
  Dense.suffix (start := 96) (count := 8) qL33_104 pL33_96

private noncomputable def vL33_88 : Nat :=
  sevenBlock! L 4312 45 3 3 88 8 vL33_96

private theorem pL33_88 :
    Dense.pack ((L.drop 88).take 8) 4312 45 3 3 vL33_96 = vL33_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_88 : Dense.pack (L.drop 88) 4312 45 3 3 0 = vL33_88 :=
  Dense.suffix (start := 88) (count := 8) qL33_96 pL33_88

private noncomputable def vL33_80 : Nat :=
  sevenBlock! L 4312 45 3 3 80 8 vL33_88

private theorem pL33_80 :
    Dense.pack ((L.drop 80).take 8) 4312 45 3 3 vL33_88 = vL33_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_80 : Dense.pack (L.drop 80) 4312 45 3 3 0 = vL33_80 :=
  Dense.suffix (start := 80) (count := 8) qL33_88 pL33_80

private noncomputable def vL33_72 : Nat :=
  sevenBlock! L 4312 45 3 3 72 8 vL33_80

private theorem pL33_72 :
    Dense.pack ((L.drop 72).take 8) 4312 45 3 3 vL33_80 = vL33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_72 : Dense.pack (L.drop 72) 4312 45 3 3 0 = vL33_72 :=
  Dense.suffix (start := 72) (count := 8) qL33_80 pL33_72

private noncomputable def vL33_64 : Nat :=
  sevenBlock! L 4312 45 3 3 64 8 vL33_72

private theorem pL33_64 :
    Dense.pack ((L.drop 64).take 8) 4312 45 3 3 vL33_72 = vL33_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_64 : Dense.pack (L.drop 64) 4312 45 3 3 0 = vL33_64 :=
  Dense.suffix (start := 64) (count := 8) qL33_72 pL33_64

private noncomputable def vL33_56 : Nat :=
  sevenBlock! L 4312 45 3 3 56 8 vL33_64

private theorem pL33_56 :
    Dense.pack ((L.drop 56).take 8) 4312 45 3 3 vL33_64 = vL33_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_56 : Dense.pack (L.drop 56) 4312 45 3 3 0 = vL33_56 :=
  Dense.suffix (start := 56) (count := 8) qL33_64 pL33_56

private noncomputable def vL33_48 : Nat :=
  sevenBlock! L 4312 45 3 3 48 8 vL33_56

private theorem pL33_48 :
    Dense.pack ((L.drop 48).take 8) 4312 45 3 3 vL33_56 = vL33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_48 : Dense.pack (L.drop 48) 4312 45 3 3 0 = vL33_48 :=
  Dense.suffix (start := 48) (count := 8) qL33_56 pL33_48

private noncomputable def vL33_40 : Nat :=
  sevenBlock! L 4312 45 3 3 40 8 vL33_48

private theorem pL33_40 :
    Dense.pack ((L.drop 40).take 8) 4312 45 3 3 vL33_48 = vL33_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_40 : Dense.pack (L.drop 40) 4312 45 3 3 0 = vL33_40 :=
  Dense.suffix (start := 40) (count := 8) qL33_48 pL33_40

private noncomputable def vL33_32 : Nat :=
  sevenBlock! L 4312 45 3 3 32 8 vL33_40

private theorem pL33_32 :
    Dense.pack ((L.drop 32).take 8) 4312 45 3 3 vL33_40 = vL33_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_32 : Dense.pack (L.drop 32) 4312 45 3 3 0 = vL33_32 :=
  Dense.suffix (start := 32) (count := 8) qL33_40 pL33_32

private noncomputable def vL33_24 : Nat :=
  sevenBlock! L 4312 45 3 3 24 8 vL33_32

private theorem pL33_24 :
    Dense.pack ((L.drop 24).take 8) 4312 45 3 3 vL33_32 = vL33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_24 : Dense.pack (L.drop 24) 4312 45 3 3 0 = vL33_24 :=
  Dense.suffix (start := 24) (count := 8) qL33_32 pL33_24

private noncomputable def vL33_16 : Nat :=
  sevenBlock! L 4312 45 3 3 16 8 vL33_24

private theorem pL33_16 :
    Dense.pack ((L.drop 16).take 8) 4312 45 3 3 vL33_24 = vL33_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_16 : Dense.pack (L.drop 16) 4312 45 3 3 0 = vL33_16 :=
  Dense.suffix (start := 16) (count := 8) qL33_24 pL33_16

private noncomputable def vL33_8 : Nat :=
  sevenBlock! L 4312 45 3 3 8 8 vL33_16

private theorem pL33_8 :
    Dense.pack ((L.drop 8).take 8) 4312 45 3 3 vL33_16 = vL33_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_8 : Dense.pack (L.drop 8) 4312 45 3 3 0 = vL33_8 :=
  Dense.suffix (start := 8) (count := 8) qL33_16 pL33_8

private noncomputable def vL33_0 : Nat :=
  sevenBlock! L 4312 45 3 3 0 8 vL33_8

private theorem pL33_0 : Dense.pack (L.take 8) 4312 45 3 3 vL33_8 = vL33_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_0 : Dense.pack L 4312 45 3 3 0 = vL33_0 :=
  Dense.first (count := 8) qL33_8 pL33_0

private noncomputable def vR33_168 : Nat :=
  sevenBlock! R 4312 45 3 3 168 5 0

private theorem qR33_168 : Dense.pack (R.drop 168) 4312 45 3 3 0 = vR33_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR33_160 : Nat :=
  sevenBlock! R 4312 45 3 3 160 8 vR33_168

private theorem pR33_160 :
    Dense.pack ((R.drop 160).take 8) 4312 45 3 3 vR33_168 = vR33_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_160 : Dense.pack (R.drop 160) 4312 45 3 3 0 = vR33_160 :=
  Dense.suffix (start := 160) (count := 8) qR33_168 pR33_160

private noncomputable def vR33_152 : Nat :=
  sevenBlock! R 4312 45 3 3 152 8 vR33_160

private theorem pR33_152 :
    Dense.pack ((R.drop 152).take 8) 4312 45 3 3 vR33_160 = vR33_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_152 : Dense.pack (R.drop 152) 4312 45 3 3 0 = vR33_152 :=
  Dense.suffix (start := 152) (count := 8) qR33_160 pR33_152

private noncomputable def vR33_144 : Nat :=
  sevenBlock! R 4312 45 3 3 144 8 vR33_152

private theorem pR33_144 :
    Dense.pack ((R.drop 144).take 8) 4312 45 3 3 vR33_152 = vR33_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_144 : Dense.pack (R.drop 144) 4312 45 3 3 0 = vR33_144 :=
  Dense.suffix (start := 144) (count := 8) qR33_152 pR33_144

private noncomputable def vR33_136 : Nat :=
  sevenBlock! R 4312 45 3 3 136 8 vR33_144

private theorem pR33_136 :
    Dense.pack ((R.drop 136).take 8) 4312 45 3 3 vR33_144 = vR33_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_136 : Dense.pack (R.drop 136) 4312 45 3 3 0 = vR33_136 :=
  Dense.suffix (start := 136) (count := 8) qR33_144 pR33_136

private noncomputable def vR33_128 : Nat :=
  sevenBlock! R 4312 45 3 3 128 8 vR33_136

private theorem pR33_128 :
    Dense.pack ((R.drop 128).take 8) 4312 45 3 3 vR33_136 = vR33_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_128 : Dense.pack (R.drop 128) 4312 45 3 3 0 = vR33_128 :=
  Dense.suffix (start := 128) (count := 8) qR33_136 pR33_128

private noncomputable def vR33_120 : Nat :=
  sevenBlock! R 4312 45 3 3 120 8 vR33_128

private theorem pR33_120 :
    Dense.pack ((R.drop 120).take 8) 4312 45 3 3 vR33_128 = vR33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_120 : Dense.pack (R.drop 120) 4312 45 3 3 0 = vR33_120 :=
  Dense.suffix (start := 120) (count := 8) qR33_128 pR33_120

private noncomputable def vR33_112 : Nat :=
  sevenBlock! R 4312 45 3 3 112 8 vR33_120

private theorem pR33_112 :
    Dense.pack ((R.drop 112).take 8) 4312 45 3 3 vR33_120 = vR33_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_112 : Dense.pack (R.drop 112) 4312 45 3 3 0 = vR33_112 :=
  Dense.suffix (start := 112) (count := 8) qR33_120 pR33_112

private noncomputable def vR33_104 : Nat :=
  sevenBlock! R 4312 45 3 3 104 8 vR33_112

private theorem pR33_104 :
    Dense.pack ((R.drop 104).take 8) 4312 45 3 3 vR33_112 = vR33_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_104 : Dense.pack (R.drop 104) 4312 45 3 3 0 = vR33_104 :=
  Dense.suffix (start := 104) (count := 8) qR33_112 pR33_104

private noncomputable def vR33_96 : Nat :=
  sevenBlock! R 4312 45 3 3 96 8 vR33_104

private theorem pR33_96 :
    Dense.pack ((R.drop 96).take 8) 4312 45 3 3 vR33_104 = vR33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_96 : Dense.pack (R.drop 96) 4312 45 3 3 0 = vR33_96 :=
  Dense.suffix (start := 96) (count := 8) qR33_104 pR33_96

private noncomputable def vR33_88 : Nat :=
  sevenBlock! R 4312 45 3 3 88 8 vR33_96

private theorem pR33_88 :
    Dense.pack ((R.drop 88).take 8) 4312 45 3 3 vR33_96 = vR33_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_88 : Dense.pack (R.drop 88) 4312 45 3 3 0 = vR33_88 :=
  Dense.suffix (start := 88) (count := 8) qR33_96 pR33_88

private noncomputable def vR33_80 : Nat :=
  sevenBlock! R 4312 45 3 3 80 8 vR33_88

private theorem pR33_80 :
    Dense.pack ((R.drop 80).take 8) 4312 45 3 3 vR33_88 = vR33_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_80 : Dense.pack (R.drop 80) 4312 45 3 3 0 = vR33_80 :=
  Dense.suffix (start := 80) (count := 8) qR33_88 pR33_80

private noncomputable def vR33_72 : Nat :=
  sevenBlock! R 4312 45 3 3 72 8 vR33_80

private theorem pR33_72 :
    Dense.pack ((R.drop 72).take 8) 4312 45 3 3 vR33_80 = vR33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_72 : Dense.pack (R.drop 72) 4312 45 3 3 0 = vR33_72 :=
  Dense.suffix (start := 72) (count := 8) qR33_80 pR33_72

private noncomputable def vR33_64 : Nat :=
  sevenBlock! R 4312 45 3 3 64 8 vR33_72

private theorem pR33_64 :
    Dense.pack ((R.drop 64).take 8) 4312 45 3 3 vR33_72 = vR33_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_64 : Dense.pack (R.drop 64) 4312 45 3 3 0 = vR33_64 :=
  Dense.suffix (start := 64) (count := 8) qR33_72 pR33_64

private noncomputable def vR33_56 : Nat :=
  sevenBlock! R 4312 45 3 3 56 8 vR33_64

private theorem pR33_56 :
    Dense.pack ((R.drop 56).take 8) 4312 45 3 3 vR33_64 = vR33_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_56 : Dense.pack (R.drop 56) 4312 45 3 3 0 = vR33_56 :=
  Dense.suffix (start := 56) (count := 8) qR33_64 pR33_56

private noncomputable def vR33_48 : Nat :=
  sevenBlock! R 4312 45 3 3 48 8 vR33_56

private theorem pR33_48 :
    Dense.pack ((R.drop 48).take 8) 4312 45 3 3 vR33_56 = vR33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_48 : Dense.pack (R.drop 48) 4312 45 3 3 0 = vR33_48 :=
  Dense.suffix (start := 48) (count := 8) qR33_56 pR33_48

private noncomputable def vR33_40 : Nat :=
  sevenBlock! R 4312 45 3 3 40 8 vR33_48

private theorem pR33_40 :
    Dense.pack ((R.drop 40).take 8) 4312 45 3 3 vR33_48 = vR33_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_40 : Dense.pack (R.drop 40) 4312 45 3 3 0 = vR33_40 :=
  Dense.suffix (start := 40) (count := 8) qR33_48 pR33_40

private noncomputable def vR33_32 : Nat :=
  sevenBlock! R 4312 45 3 3 32 8 vR33_40

private theorem pR33_32 :
    Dense.pack ((R.drop 32).take 8) 4312 45 3 3 vR33_40 = vR33_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_32 : Dense.pack (R.drop 32) 4312 45 3 3 0 = vR33_32 :=
  Dense.suffix (start := 32) (count := 8) qR33_40 pR33_32

private noncomputable def vR33_24 : Nat :=
  sevenBlock! R 4312 45 3 3 24 8 vR33_32

private theorem pR33_24 :
    Dense.pack ((R.drop 24).take 8) 4312 45 3 3 vR33_32 = vR33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_24 : Dense.pack (R.drop 24) 4312 45 3 3 0 = vR33_24 :=
  Dense.suffix (start := 24) (count := 8) qR33_32 pR33_24

private noncomputable def vR33_16 : Nat :=
  sevenBlock! R 4312 45 3 3 16 8 vR33_24

private theorem pR33_16 :
    Dense.pack ((R.drop 16).take 8) 4312 45 3 3 vR33_24 = vR33_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_16 : Dense.pack (R.drop 16) 4312 45 3 3 0 = vR33_16 :=
  Dense.suffix (start := 16) (count := 8) qR33_24 pR33_16

private noncomputable def vR33_8 : Nat :=
  sevenBlock! R 4312 45 3 3 8 8 vR33_16

private theorem pR33_8 :
    Dense.pack ((R.drop 8).take 8) 4312 45 3 3 vR33_16 = vR33_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_8 : Dense.pack (R.drop 8) 4312 45 3 3 0 = vR33_8 :=
  Dense.suffix (start := 8) (count := 8) qR33_16 pR33_8

private theorem pR33_0 : Dense.pack (R.take 8) 4312 45 3 3 vR33_8 = vL33_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_0 : Dense.pack R 4312 45 3 3 0 = vL33_0 :=
  Dense.first (count := 8) qR33_8 pR33_0

theorem joinedA33 : Dense.widePack L 4312 45 3 3 0 = Dense.widePack R 4312 45 3 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL33_0.trans qR33_0.symm

private noncomputable def vL34_168 : Nat :=
  sevenBlock! L 4312 43 3 4 168 5 0

private theorem qL34_168 : Dense.pack (L.drop 168) 4312 43 3 4 0 = vL34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL34_160 : Nat :=
  sevenBlock! L 4312 43 3 4 160 8 vL34_168

private theorem pL34_160 :
    Dense.pack ((L.drop 160).take 8) 4312 43 3 4 vL34_168 = vL34_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_160 : Dense.pack (L.drop 160) 4312 43 3 4 0 = vL34_160 :=
  Dense.suffix (start := 160) (count := 8) qL34_168 pL34_160

private noncomputable def vL34_152 : Nat :=
  sevenBlock! L 4312 43 3 4 152 8 vL34_160

private theorem pL34_152 :
    Dense.pack ((L.drop 152).take 8) 4312 43 3 4 vL34_160 = vL34_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_152 : Dense.pack (L.drop 152) 4312 43 3 4 0 = vL34_152 :=
  Dense.suffix (start := 152) (count := 8) qL34_160 pL34_152

private noncomputable def vL34_144 : Nat :=
  sevenBlock! L 4312 43 3 4 144 8 vL34_152

private theorem pL34_144 :
    Dense.pack ((L.drop 144).take 8) 4312 43 3 4 vL34_152 = vL34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_144 : Dense.pack (L.drop 144) 4312 43 3 4 0 = vL34_144 :=
  Dense.suffix (start := 144) (count := 8) qL34_152 pL34_144

private noncomputable def vL34_136 : Nat :=
  sevenBlock! L 4312 43 3 4 136 8 vL34_144

private theorem pL34_136 :
    Dense.pack ((L.drop 136).take 8) 4312 43 3 4 vL34_144 = vL34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_136 : Dense.pack (L.drop 136) 4312 43 3 4 0 = vL34_136 :=
  Dense.suffix (start := 136) (count := 8) qL34_144 pL34_136

private noncomputable def vL34_128 : Nat :=
  sevenBlock! L 4312 43 3 4 128 8 vL34_136

private theorem pL34_128 :
    Dense.pack ((L.drop 128).take 8) 4312 43 3 4 vL34_136 = vL34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_128 : Dense.pack (L.drop 128) 4312 43 3 4 0 = vL34_128 :=
  Dense.suffix (start := 128) (count := 8) qL34_136 pL34_128

private noncomputable def vL34_120 : Nat :=
  sevenBlock! L 4312 43 3 4 120 8 vL34_128

private theorem pL34_120 :
    Dense.pack ((L.drop 120).take 8) 4312 43 3 4 vL34_128 = vL34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_120 : Dense.pack (L.drop 120) 4312 43 3 4 0 = vL34_120 :=
  Dense.suffix (start := 120) (count := 8) qL34_128 pL34_120

private noncomputable def vL34_112 : Nat :=
  sevenBlock! L 4312 43 3 4 112 8 vL34_120

private theorem pL34_112 :
    Dense.pack ((L.drop 112).take 8) 4312 43 3 4 vL34_120 = vL34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_112 : Dense.pack (L.drop 112) 4312 43 3 4 0 = vL34_112 :=
  Dense.suffix (start := 112) (count := 8) qL34_120 pL34_112

private noncomputable def vL34_104 : Nat :=
  sevenBlock! L 4312 43 3 4 104 8 vL34_112

private theorem pL34_104 :
    Dense.pack ((L.drop 104).take 8) 4312 43 3 4 vL34_112 = vL34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_104 : Dense.pack (L.drop 104) 4312 43 3 4 0 = vL34_104 :=
  Dense.suffix (start := 104) (count := 8) qL34_112 pL34_104

private noncomputable def vL34_96 : Nat :=
  sevenBlock! L 4312 43 3 4 96 8 vL34_104

private theorem pL34_96 :
    Dense.pack ((L.drop 96).take 8) 4312 43 3 4 vL34_104 = vL34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_96 : Dense.pack (L.drop 96) 4312 43 3 4 0 = vL34_96 :=
  Dense.suffix (start := 96) (count := 8) qL34_104 pL34_96

private noncomputable def vL34_88 : Nat :=
  sevenBlock! L 4312 43 3 4 88 8 vL34_96

private theorem pL34_88 :
    Dense.pack ((L.drop 88).take 8) 4312 43 3 4 vL34_96 = vL34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_88 : Dense.pack (L.drop 88) 4312 43 3 4 0 = vL34_88 :=
  Dense.suffix (start := 88) (count := 8) qL34_96 pL34_88

private noncomputable def vL34_80 : Nat :=
  sevenBlock! L 4312 43 3 4 80 8 vL34_88

private theorem pL34_80 :
    Dense.pack ((L.drop 80).take 8) 4312 43 3 4 vL34_88 = vL34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_80 : Dense.pack (L.drop 80) 4312 43 3 4 0 = vL34_80 :=
  Dense.suffix (start := 80) (count := 8) qL34_88 pL34_80

private noncomputable def vL34_72 : Nat :=
  sevenBlock! L 4312 43 3 4 72 8 vL34_80

private theorem pL34_72 :
    Dense.pack ((L.drop 72).take 8) 4312 43 3 4 vL34_80 = vL34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_72 : Dense.pack (L.drop 72) 4312 43 3 4 0 = vL34_72 :=
  Dense.suffix (start := 72) (count := 8) qL34_80 pL34_72

private noncomputable def vL34_64 : Nat :=
  sevenBlock! L 4312 43 3 4 64 8 vL34_72

private theorem pL34_64 :
    Dense.pack ((L.drop 64).take 8) 4312 43 3 4 vL34_72 = vL34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_64 : Dense.pack (L.drop 64) 4312 43 3 4 0 = vL34_64 :=
  Dense.suffix (start := 64) (count := 8) qL34_72 pL34_64

private noncomputable def vL34_56 : Nat :=
  sevenBlock! L 4312 43 3 4 56 8 vL34_64

private theorem pL34_56 :
    Dense.pack ((L.drop 56).take 8) 4312 43 3 4 vL34_64 = vL34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_56 : Dense.pack (L.drop 56) 4312 43 3 4 0 = vL34_56 :=
  Dense.suffix (start := 56) (count := 8) qL34_64 pL34_56

private noncomputable def vL34_48 : Nat :=
  sevenBlock! L 4312 43 3 4 48 8 vL34_56

private theorem pL34_48 :
    Dense.pack ((L.drop 48).take 8) 4312 43 3 4 vL34_56 = vL34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_48 : Dense.pack (L.drop 48) 4312 43 3 4 0 = vL34_48 :=
  Dense.suffix (start := 48) (count := 8) qL34_56 pL34_48

private noncomputable def vL34_40 : Nat :=
  sevenBlock! L 4312 43 3 4 40 8 vL34_48

private theorem pL34_40 :
    Dense.pack ((L.drop 40).take 8) 4312 43 3 4 vL34_48 = vL34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_40 : Dense.pack (L.drop 40) 4312 43 3 4 0 = vL34_40 :=
  Dense.suffix (start := 40) (count := 8) qL34_48 pL34_40

private noncomputable def vL34_32 : Nat :=
  sevenBlock! L 4312 43 3 4 32 8 vL34_40

private theorem pL34_32 :
    Dense.pack ((L.drop 32).take 8) 4312 43 3 4 vL34_40 = vL34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_32 : Dense.pack (L.drop 32) 4312 43 3 4 0 = vL34_32 :=
  Dense.suffix (start := 32) (count := 8) qL34_40 pL34_32

private noncomputable def vL34_24 : Nat :=
  sevenBlock! L 4312 43 3 4 24 8 vL34_32

private theorem pL34_24 :
    Dense.pack ((L.drop 24).take 8) 4312 43 3 4 vL34_32 = vL34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_24 : Dense.pack (L.drop 24) 4312 43 3 4 0 = vL34_24 :=
  Dense.suffix (start := 24) (count := 8) qL34_32 pL34_24

private noncomputable def vL34_16 : Nat :=
  sevenBlock! L 4312 43 3 4 16 8 vL34_24

private theorem pL34_16 :
    Dense.pack ((L.drop 16).take 8) 4312 43 3 4 vL34_24 = vL34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_16 : Dense.pack (L.drop 16) 4312 43 3 4 0 = vL34_16 :=
  Dense.suffix (start := 16) (count := 8) qL34_24 pL34_16

private noncomputable def vL34_8 : Nat :=
  sevenBlock! L 4312 43 3 4 8 8 vL34_16

private theorem pL34_8 :
    Dense.pack ((L.drop 8).take 8) 4312 43 3 4 vL34_16 = vL34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_8 : Dense.pack (L.drop 8) 4312 43 3 4 0 = vL34_8 :=
  Dense.suffix (start := 8) (count := 8) qL34_16 pL34_8

private noncomputable def vL34_0 : Nat :=
  sevenBlock! L 4312 43 3 4 0 8 vL34_8

private theorem pL34_0 : Dense.pack (L.take 8) 4312 43 3 4 vL34_8 = vL34_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_0 : Dense.pack L 4312 43 3 4 0 = vL34_0 :=
  Dense.first (count := 8) qL34_8 pL34_0

private noncomputable def vR34_168 : Nat :=
  sevenBlock! R 4312 43 3 4 168 5 0

private theorem qR34_168 : Dense.pack (R.drop 168) 4312 43 3 4 0 = vR34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR34_160 : Nat :=
  sevenBlock! R 4312 43 3 4 160 8 vR34_168

private theorem pR34_160 :
    Dense.pack ((R.drop 160).take 8) 4312 43 3 4 vR34_168 = vR34_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_160 : Dense.pack (R.drop 160) 4312 43 3 4 0 = vR34_160 :=
  Dense.suffix (start := 160) (count := 8) qR34_168 pR34_160

private noncomputable def vR34_152 : Nat :=
  sevenBlock! R 4312 43 3 4 152 8 vR34_160

private theorem pR34_152 :
    Dense.pack ((R.drop 152).take 8) 4312 43 3 4 vR34_160 = vR34_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_152 : Dense.pack (R.drop 152) 4312 43 3 4 0 = vR34_152 :=
  Dense.suffix (start := 152) (count := 8) qR34_160 pR34_152

private noncomputable def vR34_144 : Nat :=
  sevenBlock! R 4312 43 3 4 144 8 vR34_152

private theorem pR34_144 :
    Dense.pack ((R.drop 144).take 8) 4312 43 3 4 vR34_152 = vR34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_144 : Dense.pack (R.drop 144) 4312 43 3 4 0 = vR34_144 :=
  Dense.suffix (start := 144) (count := 8) qR34_152 pR34_144

private noncomputable def vR34_136 : Nat :=
  sevenBlock! R 4312 43 3 4 136 8 vR34_144

private theorem pR34_136 :
    Dense.pack ((R.drop 136).take 8) 4312 43 3 4 vR34_144 = vR34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_136 : Dense.pack (R.drop 136) 4312 43 3 4 0 = vR34_136 :=
  Dense.suffix (start := 136) (count := 8) qR34_144 pR34_136

private noncomputable def vR34_128 : Nat :=
  sevenBlock! R 4312 43 3 4 128 8 vR34_136

private theorem pR34_128 :
    Dense.pack ((R.drop 128).take 8) 4312 43 3 4 vR34_136 = vR34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_128 : Dense.pack (R.drop 128) 4312 43 3 4 0 = vR34_128 :=
  Dense.suffix (start := 128) (count := 8) qR34_136 pR34_128

private noncomputable def vR34_120 : Nat :=
  sevenBlock! R 4312 43 3 4 120 8 vR34_128

private theorem pR34_120 :
    Dense.pack ((R.drop 120).take 8) 4312 43 3 4 vR34_128 = vR34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_120 : Dense.pack (R.drop 120) 4312 43 3 4 0 = vR34_120 :=
  Dense.suffix (start := 120) (count := 8) qR34_128 pR34_120

private noncomputable def vR34_112 : Nat :=
  sevenBlock! R 4312 43 3 4 112 8 vR34_120

private theorem pR34_112 :
    Dense.pack ((R.drop 112).take 8) 4312 43 3 4 vR34_120 = vR34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_112 : Dense.pack (R.drop 112) 4312 43 3 4 0 = vR34_112 :=
  Dense.suffix (start := 112) (count := 8) qR34_120 pR34_112

private noncomputable def vR34_104 : Nat :=
  sevenBlock! R 4312 43 3 4 104 8 vR34_112

private theorem pR34_104 :
    Dense.pack ((R.drop 104).take 8) 4312 43 3 4 vR34_112 = vR34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_104 : Dense.pack (R.drop 104) 4312 43 3 4 0 = vR34_104 :=
  Dense.suffix (start := 104) (count := 8) qR34_112 pR34_104

private noncomputable def vR34_96 : Nat :=
  sevenBlock! R 4312 43 3 4 96 8 vR34_104

private theorem pR34_96 :
    Dense.pack ((R.drop 96).take 8) 4312 43 3 4 vR34_104 = vR34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_96 : Dense.pack (R.drop 96) 4312 43 3 4 0 = vR34_96 :=
  Dense.suffix (start := 96) (count := 8) qR34_104 pR34_96

private noncomputable def vR34_88 : Nat :=
  sevenBlock! R 4312 43 3 4 88 8 vR34_96

private theorem pR34_88 :
    Dense.pack ((R.drop 88).take 8) 4312 43 3 4 vR34_96 = vR34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_88 : Dense.pack (R.drop 88) 4312 43 3 4 0 = vR34_88 :=
  Dense.suffix (start := 88) (count := 8) qR34_96 pR34_88

private noncomputable def vR34_80 : Nat :=
  sevenBlock! R 4312 43 3 4 80 8 vR34_88

private theorem pR34_80 :
    Dense.pack ((R.drop 80).take 8) 4312 43 3 4 vR34_88 = vR34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_80 : Dense.pack (R.drop 80) 4312 43 3 4 0 = vR34_80 :=
  Dense.suffix (start := 80) (count := 8) qR34_88 pR34_80

private noncomputable def vR34_72 : Nat :=
  sevenBlock! R 4312 43 3 4 72 8 vR34_80

private theorem pR34_72 :
    Dense.pack ((R.drop 72).take 8) 4312 43 3 4 vR34_80 = vR34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_72 : Dense.pack (R.drop 72) 4312 43 3 4 0 = vR34_72 :=
  Dense.suffix (start := 72) (count := 8) qR34_80 pR34_72

private noncomputable def vR34_64 : Nat :=
  sevenBlock! R 4312 43 3 4 64 8 vR34_72

private theorem pR34_64 :
    Dense.pack ((R.drop 64).take 8) 4312 43 3 4 vR34_72 = vR34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_64 : Dense.pack (R.drop 64) 4312 43 3 4 0 = vR34_64 :=
  Dense.suffix (start := 64) (count := 8) qR34_72 pR34_64

private noncomputable def vR34_56 : Nat :=
  sevenBlock! R 4312 43 3 4 56 8 vR34_64

private theorem pR34_56 :
    Dense.pack ((R.drop 56).take 8) 4312 43 3 4 vR34_64 = vR34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_56 : Dense.pack (R.drop 56) 4312 43 3 4 0 = vR34_56 :=
  Dense.suffix (start := 56) (count := 8) qR34_64 pR34_56

private noncomputable def vR34_48 : Nat :=
  sevenBlock! R 4312 43 3 4 48 8 vR34_56

private theorem pR34_48 :
    Dense.pack ((R.drop 48).take 8) 4312 43 3 4 vR34_56 = vR34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_48 : Dense.pack (R.drop 48) 4312 43 3 4 0 = vR34_48 :=
  Dense.suffix (start := 48) (count := 8) qR34_56 pR34_48

private noncomputable def vR34_40 : Nat :=
  sevenBlock! R 4312 43 3 4 40 8 vR34_48

private theorem pR34_40 :
    Dense.pack ((R.drop 40).take 8) 4312 43 3 4 vR34_48 = vR34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_40 : Dense.pack (R.drop 40) 4312 43 3 4 0 = vR34_40 :=
  Dense.suffix (start := 40) (count := 8) qR34_48 pR34_40

private noncomputable def vR34_32 : Nat :=
  sevenBlock! R 4312 43 3 4 32 8 vR34_40

private theorem pR34_32 :
    Dense.pack ((R.drop 32).take 8) 4312 43 3 4 vR34_40 = vR34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_32 : Dense.pack (R.drop 32) 4312 43 3 4 0 = vR34_32 :=
  Dense.suffix (start := 32) (count := 8) qR34_40 pR34_32

private noncomputable def vR34_24 : Nat :=
  sevenBlock! R 4312 43 3 4 24 8 vR34_32

private theorem pR34_24 :
    Dense.pack ((R.drop 24).take 8) 4312 43 3 4 vR34_32 = vR34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_24 : Dense.pack (R.drop 24) 4312 43 3 4 0 = vR34_24 :=
  Dense.suffix (start := 24) (count := 8) qR34_32 pR34_24

private noncomputable def vR34_16 : Nat :=
  sevenBlock! R 4312 43 3 4 16 8 vR34_24

private theorem pR34_16 :
    Dense.pack ((R.drop 16).take 8) 4312 43 3 4 vR34_24 = vR34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_16 : Dense.pack (R.drop 16) 4312 43 3 4 0 = vR34_16 :=
  Dense.suffix (start := 16) (count := 8) qR34_24 pR34_16

private noncomputable def vR34_8 : Nat :=
  sevenBlock! R 4312 43 3 4 8 8 vR34_16

private theorem pR34_8 :
    Dense.pack ((R.drop 8).take 8) 4312 43 3 4 vR34_16 = vR34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_8 : Dense.pack (R.drop 8) 4312 43 3 4 0 = vR34_8 :=
  Dense.suffix (start := 8) (count := 8) qR34_16 pR34_8

private theorem pR34_0 : Dense.pack (R.take 8) 4312 43 3 4 vR34_8 = vL34_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_0 : Dense.pack R 4312 43 3 4 0 = vL34_0 :=
  Dense.first (count := 8) qR34_8 pR34_0

theorem joinedA34 : Dense.widePack L 4312 43 3 4 0 = Dense.widePack R 4312 43 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL34_0.trans qR34_0.symm

end Erdos699.Peaks.Eight.P3150Case172
