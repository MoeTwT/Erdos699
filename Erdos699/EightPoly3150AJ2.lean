module

public import Erdos699.EightPoly3150AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 2
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL20_168 : Nat :=
  sevenBlock! L 4312 58 2 0 168 5 0

private theorem qL20_168 : Dense.pack (L.drop 168) 4312 58 2 0 0 = vL20_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL20_160 : Nat :=
  sevenBlock! L 4312 58 2 0 160 8 vL20_168

private theorem pL20_160 :
    Dense.pack ((L.drop 160).take 8) 4312 58 2 0 vL20_168 = vL20_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_160 : Dense.pack (L.drop 160) 4312 58 2 0 0 = vL20_160 :=
  Dense.suffix (start := 160) (count := 8) qL20_168 pL20_160

private noncomputable def vL20_152 : Nat :=
  sevenBlock! L 4312 58 2 0 152 8 vL20_160

private theorem pL20_152 :
    Dense.pack ((L.drop 152).take 8) 4312 58 2 0 vL20_160 = vL20_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_152 : Dense.pack (L.drop 152) 4312 58 2 0 0 = vL20_152 :=
  Dense.suffix (start := 152) (count := 8) qL20_160 pL20_152

private noncomputable def vL20_144 : Nat :=
  sevenBlock! L 4312 58 2 0 144 8 vL20_152

private theorem pL20_144 :
    Dense.pack ((L.drop 144).take 8) 4312 58 2 0 vL20_152 = vL20_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_144 : Dense.pack (L.drop 144) 4312 58 2 0 0 = vL20_144 :=
  Dense.suffix (start := 144) (count := 8) qL20_152 pL20_144

private noncomputable def vL20_136 : Nat :=
  sevenBlock! L 4312 58 2 0 136 8 vL20_144

private theorem pL20_136 :
    Dense.pack ((L.drop 136).take 8) 4312 58 2 0 vL20_144 = vL20_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_136 : Dense.pack (L.drop 136) 4312 58 2 0 0 = vL20_136 :=
  Dense.suffix (start := 136) (count := 8) qL20_144 pL20_136

private noncomputable def vL20_128 : Nat :=
  sevenBlock! L 4312 58 2 0 128 8 vL20_136

private theorem pL20_128 :
    Dense.pack ((L.drop 128).take 8) 4312 58 2 0 vL20_136 = vL20_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_128 : Dense.pack (L.drop 128) 4312 58 2 0 0 = vL20_128 :=
  Dense.suffix (start := 128) (count := 8) qL20_136 pL20_128

private noncomputable def vL20_120 : Nat :=
  sevenBlock! L 4312 58 2 0 120 8 vL20_128

private theorem pL20_120 :
    Dense.pack ((L.drop 120).take 8) 4312 58 2 0 vL20_128 = vL20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_120 : Dense.pack (L.drop 120) 4312 58 2 0 0 = vL20_120 :=
  Dense.suffix (start := 120) (count := 8) qL20_128 pL20_120

private noncomputable def vL20_112 : Nat :=
  sevenBlock! L 4312 58 2 0 112 8 vL20_120

private theorem pL20_112 :
    Dense.pack ((L.drop 112).take 8) 4312 58 2 0 vL20_120 = vL20_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_112 : Dense.pack (L.drop 112) 4312 58 2 0 0 = vL20_112 :=
  Dense.suffix (start := 112) (count := 8) qL20_120 pL20_112

private noncomputable def vL20_104 : Nat :=
  sevenBlock! L 4312 58 2 0 104 8 vL20_112

private theorem pL20_104 :
    Dense.pack ((L.drop 104).take 8) 4312 58 2 0 vL20_112 = vL20_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_104 : Dense.pack (L.drop 104) 4312 58 2 0 0 = vL20_104 :=
  Dense.suffix (start := 104) (count := 8) qL20_112 pL20_104

private noncomputable def vL20_96 : Nat :=
  sevenBlock! L 4312 58 2 0 96 8 vL20_104

private theorem pL20_96 :
    Dense.pack ((L.drop 96).take 8) 4312 58 2 0 vL20_104 = vL20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_96 : Dense.pack (L.drop 96) 4312 58 2 0 0 = vL20_96 :=
  Dense.suffix (start := 96) (count := 8) qL20_104 pL20_96

private noncomputable def vL20_88 : Nat :=
  sevenBlock! L 4312 58 2 0 88 8 vL20_96

private theorem pL20_88 :
    Dense.pack ((L.drop 88).take 8) 4312 58 2 0 vL20_96 = vL20_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_88 : Dense.pack (L.drop 88) 4312 58 2 0 0 = vL20_88 :=
  Dense.suffix (start := 88) (count := 8) qL20_96 pL20_88

private noncomputable def vL20_80 : Nat :=
  sevenBlock! L 4312 58 2 0 80 8 vL20_88

private theorem pL20_80 :
    Dense.pack ((L.drop 80).take 8) 4312 58 2 0 vL20_88 = vL20_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_80 : Dense.pack (L.drop 80) 4312 58 2 0 0 = vL20_80 :=
  Dense.suffix (start := 80) (count := 8) qL20_88 pL20_80

private noncomputable def vL20_72 : Nat :=
  sevenBlock! L 4312 58 2 0 72 8 vL20_80

private theorem pL20_72 :
    Dense.pack ((L.drop 72).take 8) 4312 58 2 0 vL20_80 = vL20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_72 : Dense.pack (L.drop 72) 4312 58 2 0 0 = vL20_72 :=
  Dense.suffix (start := 72) (count := 8) qL20_80 pL20_72

private noncomputable def vL20_64 : Nat :=
  sevenBlock! L 4312 58 2 0 64 8 vL20_72

private theorem pL20_64 :
    Dense.pack ((L.drop 64).take 8) 4312 58 2 0 vL20_72 = vL20_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_64 : Dense.pack (L.drop 64) 4312 58 2 0 0 = vL20_64 :=
  Dense.suffix (start := 64) (count := 8) qL20_72 pL20_64

private noncomputable def vL20_56 : Nat :=
  sevenBlock! L 4312 58 2 0 56 8 vL20_64

private theorem pL20_56 :
    Dense.pack ((L.drop 56).take 8) 4312 58 2 0 vL20_64 = vL20_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_56 : Dense.pack (L.drop 56) 4312 58 2 0 0 = vL20_56 :=
  Dense.suffix (start := 56) (count := 8) qL20_64 pL20_56

private noncomputable def vL20_48 : Nat :=
  sevenBlock! L 4312 58 2 0 48 8 vL20_56

private theorem pL20_48 :
    Dense.pack ((L.drop 48).take 8) 4312 58 2 0 vL20_56 = vL20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_48 : Dense.pack (L.drop 48) 4312 58 2 0 0 = vL20_48 :=
  Dense.suffix (start := 48) (count := 8) qL20_56 pL20_48

private noncomputable def vL20_40 : Nat :=
  sevenBlock! L 4312 58 2 0 40 8 vL20_48

private theorem pL20_40 :
    Dense.pack ((L.drop 40).take 8) 4312 58 2 0 vL20_48 = vL20_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_40 : Dense.pack (L.drop 40) 4312 58 2 0 0 = vL20_40 :=
  Dense.suffix (start := 40) (count := 8) qL20_48 pL20_40

private noncomputable def vL20_32 : Nat :=
  sevenBlock! L 4312 58 2 0 32 8 vL20_40

private theorem pL20_32 :
    Dense.pack ((L.drop 32).take 8) 4312 58 2 0 vL20_40 = vL20_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_32 : Dense.pack (L.drop 32) 4312 58 2 0 0 = vL20_32 :=
  Dense.suffix (start := 32) (count := 8) qL20_40 pL20_32

private noncomputable def vL20_24 : Nat :=
  sevenBlock! L 4312 58 2 0 24 8 vL20_32

private theorem pL20_24 :
    Dense.pack ((L.drop 24).take 8) 4312 58 2 0 vL20_32 = vL20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_24 : Dense.pack (L.drop 24) 4312 58 2 0 0 = vL20_24 :=
  Dense.suffix (start := 24) (count := 8) qL20_32 pL20_24

private noncomputable def vL20_16 : Nat :=
  sevenBlock! L 4312 58 2 0 16 8 vL20_24

private theorem pL20_16 :
    Dense.pack ((L.drop 16).take 8) 4312 58 2 0 vL20_24 = vL20_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_16 : Dense.pack (L.drop 16) 4312 58 2 0 0 = vL20_16 :=
  Dense.suffix (start := 16) (count := 8) qL20_24 pL20_16

private noncomputable def vL20_8 : Nat :=
  sevenBlock! L 4312 58 2 0 8 8 vL20_16

private theorem pL20_8 :
    Dense.pack ((L.drop 8).take 8) 4312 58 2 0 vL20_16 = vL20_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_8 : Dense.pack (L.drop 8) 4312 58 2 0 0 = vL20_8 :=
  Dense.suffix (start := 8) (count := 8) qL20_16 pL20_8

private noncomputable def vL20_0 : Nat :=
  sevenBlock! L 4312 58 2 0 0 8 vL20_8

private theorem pL20_0 : Dense.pack (L.take 8) 4312 58 2 0 vL20_8 = vL20_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_0 : Dense.pack L 4312 58 2 0 0 = vL20_0 :=
  Dense.first (count := 8) qL20_8 pL20_0

private noncomputable def vR20_168 : Nat :=
  sevenBlock! R 4312 58 2 0 168 5 0

private theorem qR20_168 : Dense.pack (R.drop 168) 4312 58 2 0 0 = vR20_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR20_160 : Nat :=
  sevenBlock! R 4312 58 2 0 160 8 vR20_168

private theorem pR20_160 :
    Dense.pack ((R.drop 160).take 8) 4312 58 2 0 vR20_168 = vR20_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_160 : Dense.pack (R.drop 160) 4312 58 2 0 0 = vR20_160 :=
  Dense.suffix (start := 160) (count := 8) qR20_168 pR20_160

private noncomputable def vR20_152 : Nat :=
  sevenBlock! R 4312 58 2 0 152 8 vR20_160

private theorem pR20_152 :
    Dense.pack ((R.drop 152).take 8) 4312 58 2 0 vR20_160 = vR20_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_152 : Dense.pack (R.drop 152) 4312 58 2 0 0 = vR20_152 :=
  Dense.suffix (start := 152) (count := 8) qR20_160 pR20_152

private noncomputable def vR20_144 : Nat :=
  sevenBlock! R 4312 58 2 0 144 8 vR20_152

private theorem pR20_144 :
    Dense.pack ((R.drop 144).take 8) 4312 58 2 0 vR20_152 = vR20_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_144 : Dense.pack (R.drop 144) 4312 58 2 0 0 = vR20_144 :=
  Dense.suffix (start := 144) (count := 8) qR20_152 pR20_144

private noncomputable def vR20_136 : Nat :=
  sevenBlock! R 4312 58 2 0 136 8 vR20_144

private theorem pR20_136 :
    Dense.pack ((R.drop 136).take 8) 4312 58 2 0 vR20_144 = vR20_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_136 : Dense.pack (R.drop 136) 4312 58 2 0 0 = vR20_136 :=
  Dense.suffix (start := 136) (count := 8) qR20_144 pR20_136

private noncomputable def vR20_128 : Nat :=
  sevenBlock! R 4312 58 2 0 128 8 vR20_136

private theorem pR20_128 :
    Dense.pack ((R.drop 128).take 8) 4312 58 2 0 vR20_136 = vR20_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_128 : Dense.pack (R.drop 128) 4312 58 2 0 0 = vR20_128 :=
  Dense.suffix (start := 128) (count := 8) qR20_136 pR20_128

private noncomputable def vR20_120 : Nat :=
  sevenBlock! R 4312 58 2 0 120 8 vR20_128

private theorem pR20_120 :
    Dense.pack ((R.drop 120).take 8) 4312 58 2 0 vR20_128 = vR20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_120 : Dense.pack (R.drop 120) 4312 58 2 0 0 = vR20_120 :=
  Dense.suffix (start := 120) (count := 8) qR20_128 pR20_120

private noncomputable def vR20_112 : Nat :=
  sevenBlock! R 4312 58 2 0 112 8 vR20_120

private theorem pR20_112 :
    Dense.pack ((R.drop 112).take 8) 4312 58 2 0 vR20_120 = vR20_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_112 : Dense.pack (R.drop 112) 4312 58 2 0 0 = vR20_112 :=
  Dense.suffix (start := 112) (count := 8) qR20_120 pR20_112

private noncomputable def vR20_104 : Nat :=
  sevenBlock! R 4312 58 2 0 104 8 vR20_112

private theorem pR20_104 :
    Dense.pack ((R.drop 104).take 8) 4312 58 2 0 vR20_112 = vR20_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_104 : Dense.pack (R.drop 104) 4312 58 2 0 0 = vR20_104 :=
  Dense.suffix (start := 104) (count := 8) qR20_112 pR20_104

private noncomputable def vR20_96 : Nat :=
  sevenBlock! R 4312 58 2 0 96 8 vR20_104

private theorem pR20_96 :
    Dense.pack ((R.drop 96).take 8) 4312 58 2 0 vR20_104 = vR20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_96 : Dense.pack (R.drop 96) 4312 58 2 0 0 = vR20_96 :=
  Dense.suffix (start := 96) (count := 8) qR20_104 pR20_96

private noncomputable def vR20_88 : Nat :=
  sevenBlock! R 4312 58 2 0 88 8 vR20_96

private theorem pR20_88 :
    Dense.pack ((R.drop 88).take 8) 4312 58 2 0 vR20_96 = vR20_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_88 : Dense.pack (R.drop 88) 4312 58 2 0 0 = vR20_88 :=
  Dense.suffix (start := 88) (count := 8) qR20_96 pR20_88

private noncomputable def vR20_80 : Nat :=
  sevenBlock! R 4312 58 2 0 80 8 vR20_88

private theorem pR20_80 :
    Dense.pack ((R.drop 80).take 8) 4312 58 2 0 vR20_88 = vR20_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_80 : Dense.pack (R.drop 80) 4312 58 2 0 0 = vR20_80 :=
  Dense.suffix (start := 80) (count := 8) qR20_88 pR20_80

private noncomputable def vR20_72 : Nat :=
  sevenBlock! R 4312 58 2 0 72 8 vR20_80

private theorem pR20_72 :
    Dense.pack ((R.drop 72).take 8) 4312 58 2 0 vR20_80 = vR20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_72 : Dense.pack (R.drop 72) 4312 58 2 0 0 = vR20_72 :=
  Dense.suffix (start := 72) (count := 8) qR20_80 pR20_72

private noncomputable def vR20_64 : Nat :=
  sevenBlock! R 4312 58 2 0 64 8 vR20_72

private theorem pR20_64 :
    Dense.pack ((R.drop 64).take 8) 4312 58 2 0 vR20_72 = vR20_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_64 : Dense.pack (R.drop 64) 4312 58 2 0 0 = vR20_64 :=
  Dense.suffix (start := 64) (count := 8) qR20_72 pR20_64

private noncomputable def vR20_56 : Nat :=
  sevenBlock! R 4312 58 2 0 56 8 vR20_64

private theorem pR20_56 :
    Dense.pack ((R.drop 56).take 8) 4312 58 2 0 vR20_64 = vR20_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_56 : Dense.pack (R.drop 56) 4312 58 2 0 0 = vR20_56 :=
  Dense.suffix (start := 56) (count := 8) qR20_64 pR20_56

private noncomputable def vR20_48 : Nat :=
  sevenBlock! R 4312 58 2 0 48 8 vR20_56

private theorem pR20_48 :
    Dense.pack ((R.drop 48).take 8) 4312 58 2 0 vR20_56 = vR20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_48 : Dense.pack (R.drop 48) 4312 58 2 0 0 = vR20_48 :=
  Dense.suffix (start := 48) (count := 8) qR20_56 pR20_48

private noncomputable def vR20_40 : Nat :=
  sevenBlock! R 4312 58 2 0 40 8 vR20_48

private theorem pR20_40 :
    Dense.pack ((R.drop 40).take 8) 4312 58 2 0 vR20_48 = vR20_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_40 : Dense.pack (R.drop 40) 4312 58 2 0 0 = vR20_40 :=
  Dense.suffix (start := 40) (count := 8) qR20_48 pR20_40

private noncomputable def vR20_32 : Nat :=
  sevenBlock! R 4312 58 2 0 32 8 vR20_40

private theorem pR20_32 :
    Dense.pack ((R.drop 32).take 8) 4312 58 2 0 vR20_40 = vR20_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_32 : Dense.pack (R.drop 32) 4312 58 2 0 0 = vR20_32 :=
  Dense.suffix (start := 32) (count := 8) qR20_40 pR20_32

private noncomputable def vR20_24 : Nat :=
  sevenBlock! R 4312 58 2 0 24 8 vR20_32

private theorem pR20_24 :
    Dense.pack ((R.drop 24).take 8) 4312 58 2 0 vR20_32 = vR20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_24 : Dense.pack (R.drop 24) 4312 58 2 0 0 = vR20_24 :=
  Dense.suffix (start := 24) (count := 8) qR20_32 pR20_24

private noncomputable def vR20_16 : Nat :=
  sevenBlock! R 4312 58 2 0 16 8 vR20_24

private theorem pR20_16 :
    Dense.pack ((R.drop 16).take 8) 4312 58 2 0 vR20_24 = vR20_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_16 : Dense.pack (R.drop 16) 4312 58 2 0 0 = vR20_16 :=
  Dense.suffix (start := 16) (count := 8) qR20_24 pR20_16

private noncomputable def vR20_8 : Nat :=
  sevenBlock! R 4312 58 2 0 8 8 vR20_16

private theorem pR20_8 :
    Dense.pack ((R.drop 8).take 8) 4312 58 2 0 vR20_16 = vR20_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_8 : Dense.pack (R.drop 8) 4312 58 2 0 0 = vR20_8 :=
  Dense.suffix (start := 8) (count := 8) qR20_16 pR20_8

private theorem pR20_0 : Dense.pack (R.take 8) 4312 58 2 0 vR20_8 = vL20_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_0 : Dense.pack R 4312 58 2 0 0 = vL20_0 :=
  Dense.first (count := 8) qR20_8 pR20_0

theorem joinedA20 : Dense.widePack L 4312 58 2 0 0 = Dense.widePack R 4312 58 2 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL20_0.trans qR20_0.symm

private noncomputable def vL21_168 : Nat :=
  sevenBlock! L 4312 13 2 1 168 5 0

private theorem qL21_168 : Dense.pack (L.drop 168) 4312 13 2 1 0 = vL21_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL21_160 : Nat :=
  sevenBlock! L 4312 13 2 1 160 8 vL21_168

private theorem pL21_160 :
    Dense.pack ((L.drop 160).take 8) 4312 13 2 1 vL21_168 = vL21_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_160 : Dense.pack (L.drop 160) 4312 13 2 1 0 = vL21_160 :=
  Dense.suffix (start := 160) (count := 8) qL21_168 pL21_160

private noncomputable def vL21_152 : Nat :=
  sevenBlock! L 4312 13 2 1 152 8 vL21_160

private theorem pL21_152 :
    Dense.pack ((L.drop 152).take 8) 4312 13 2 1 vL21_160 = vL21_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_152 : Dense.pack (L.drop 152) 4312 13 2 1 0 = vL21_152 :=
  Dense.suffix (start := 152) (count := 8) qL21_160 pL21_152

private noncomputable def vL21_144 : Nat :=
  sevenBlock! L 4312 13 2 1 144 8 vL21_152

private theorem pL21_144 :
    Dense.pack ((L.drop 144).take 8) 4312 13 2 1 vL21_152 = vL21_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_144 : Dense.pack (L.drop 144) 4312 13 2 1 0 = vL21_144 :=
  Dense.suffix (start := 144) (count := 8) qL21_152 pL21_144

private noncomputable def vL21_136 : Nat :=
  sevenBlock! L 4312 13 2 1 136 8 vL21_144

private theorem pL21_136 :
    Dense.pack ((L.drop 136).take 8) 4312 13 2 1 vL21_144 = vL21_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_136 : Dense.pack (L.drop 136) 4312 13 2 1 0 = vL21_136 :=
  Dense.suffix (start := 136) (count := 8) qL21_144 pL21_136

private noncomputable def vL21_128 : Nat :=
  sevenBlock! L 4312 13 2 1 128 8 vL21_136

private theorem pL21_128 :
    Dense.pack ((L.drop 128).take 8) 4312 13 2 1 vL21_136 = vL21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_128 : Dense.pack (L.drop 128) 4312 13 2 1 0 = vL21_128 :=
  Dense.suffix (start := 128) (count := 8) qL21_136 pL21_128

private noncomputable def vL21_120 : Nat :=
  sevenBlock! L 4312 13 2 1 120 8 vL21_128

private theorem pL21_120 :
    Dense.pack ((L.drop 120).take 8) 4312 13 2 1 vL21_128 = vL21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_120 : Dense.pack (L.drop 120) 4312 13 2 1 0 = vL21_120 :=
  Dense.suffix (start := 120) (count := 8) qL21_128 pL21_120

private noncomputable def vL21_112 : Nat :=
  sevenBlock! L 4312 13 2 1 112 8 vL21_120

private theorem pL21_112 :
    Dense.pack ((L.drop 112).take 8) 4312 13 2 1 vL21_120 = vL21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_112 : Dense.pack (L.drop 112) 4312 13 2 1 0 = vL21_112 :=
  Dense.suffix (start := 112) (count := 8) qL21_120 pL21_112

private noncomputable def vL21_104 : Nat :=
  sevenBlock! L 4312 13 2 1 104 8 vL21_112

private theorem pL21_104 :
    Dense.pack ((L.drop 104).take 8) 4312 13 2 1 vL21_112 = vL21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_104 : Dense.pack (L.drop 104) 4312 13 2 1 0 = vL21_104 :=
  Dense.suffix (start := 104) (count := 8) qL21_112 pL21_104

private noncomputable def vL21_96 : Nat :=
  sevenBlock! L 4312 13 2 1 96 8 vL21_104

private theorem pL21_96 :
    Dense.pack ((L.drop 96).take 8) 4312 13 2 1 vL21_104 = vL21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_96 : Dense.pack (L.drop 96) 4312 13 2 1 0 = vL21_96 :=
  Dense.suffix (start := 96) (count := 8) qL21_104 pL21_96

private noncomputable def vL21_88 : Nat :=
  sevenBlock! L 4312 13 2 1 88 8 vL21_96

private theorem pL21_88 :
    Dense.pack ((L.drop 88).take 8) 4312 13 2 1 vL21_96 = vL21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_88 : Dense.pack (L.drop 88) 4312 13 2 1 0 = vL21_88 :=
  Dense.suffix (start := 88) (count := 8) qL21_96 pL21_88

private noncomputable def vL21_80 : Nat :=
  sevenBlock! L 4312 13 2 1 80 8 vL21_88

private theorem pL21_80 :
    Dense.pack ((L.drop 80).take 8) 4312 13 2 1 vL21_88 = vL21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_80 : Dense.pack (L.drop 80) 4312 13 2 1 0 = vL21_80 :=
  Dense.suffix (start := 80) (count := 8) qL21_88 pL21_80

private noncomputable def vL21_72 : Nat :=
  sevenBlock! L 4312 13 2 1 72 8 vL21_80

private theorem pL21_72 :
    Dense.pack ((L.drop 72).take 8) 4312 13 2 1 vL21_80 = vL21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_72 : Dense.pack (L.drop 72) 4312 13 2 1 0 = vL21_72 :=
  Dense.suffix (start := 72) (count := 8) qL21_80 pL21_72

private noncomputable def vL21_64 : Nat :=
  sevenBlock! L 4312 13 2 1 64 8 vL21_72

private theorem pL21_64 :
    Dense.pack ((L.drop 64).take 8) 4312 13 2 1 vL21_72 = vL21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_64 : Dense.pack (L.drop 64) 4312 13 2 1 0 = vL21_64 :=
  Dense.suffix (start := 64) (count := 8) qL21_72 pL21_64

private noncomputable def vL21_56 : Nat :=
  sevenBlock! L 4312 13 2 1 56 8 vL21_64

private theorem pL21_56 :
    Dense.pack ((L.drop 56).take 8) 4312 13 2 1 vL21_64 = vL21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_56 : Dense.pack (L.drop 56) 4312 13 2 1 0 = vL21_56 :=
  Dense.suffix (start := 56) (count := 8) qL21_64 pL21_56

private noncomputable def vL21_48 : Nat :=
  sevenBlock! L 4312 13 2 1 48 8 vL21_56

private theorem pL21_48 :
    Dense.pack ((L.drop 48).take 8) 4312 13 2 1 vL21_56 = vL21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_48 : Dense.pack (L.drop 48) 4312 13 2 1 0 = vL21_48 :=
  Dense.suffix (start := 48) (count := 8) qL21_56 pL21_48

private noncomputable def vL21_40 : Nat :=
  sevenBlock! L 4312 13 2 1 40 8 vL21_48

private theorem pL21_40 :
    Dense.pack ((L.drop 40).take 8) 4312 13 2 1 vL21_48 = vL21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_40 : Dense.pack (L.drop 40) 4312 13 2 1 0 = vL21_40 :=
  Dense.suffix (start := 40) (count := 8) qL21_48 pL21_40

private noncomputable def vL21_32 : Nat :=
  sevenBlock! L 4312 13 2 1 32 8 vL21_40

private theorem pL21_32 :
    Dense.pack ((L.drop 32).take 8) 4312 13 2 1 vL21_40 = vL21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_32 : Dense.pack (L.drop 32) 4312 13 2 1 0 = vL21_32 :=
  Dense.suffix (start := 32) (count := 8) qL21_40 pL21_32

private noncomputable def vL21_24 : Nat :=
  sevenBlock! L 4312 13 2 1 24 8 vL21_32

private theorem pL21_24 :
    Dense.pack ((L.drop 24).take 8) 4312 13 2 1 vL21_32 = vL21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_24 : Dense.pack (L.drop 24) 4312 13 2 1 0 = vL21_24 :=
  Dense.suffix (start := 24) (count := 8) qL21_32 pL21_24

private noncomputable def vL21_16 : Nat :=
  sevenBlock! L 4312 13 2 1 16 8 vL21_24

private theorem pL21_16 :
    Dense.pack ((L.drop 16).take 8) 4312 13 2 1 vL21_24 = vL21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_16 : Dense.pack (L.drop 16) 4312 13 2 1 0 = vL21_16 :=
  Dense.suffix (start := 16) (count := 8) qL21_24 pL21_16

private noncomputable def vL21_8 : Nat :=
  sevenBlock! L 4312 13 2 1 8 8 vL21_16

private theorem pL21_8 :
    Dense.pack ((L.drop 8).take 8) 4312 13 2 1 vL21_16 = vL21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_8 : Dense.pack (L.drop 8) 4312 13 2 1 0 = vL21_8 :=
  Dense.suffix (start := 8) (count := 8) qL21_16 pL21_8

private noncomputable def vL21_0 : Nat :=
  sevenBlock! L 4312 13 2 1 0 8 vL21_8

private theorem pL21_0 : Dense.pack (L.take 8) 4312 13 2 1 vL21_8 = vL21_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_0 : Dense.pack L 4312 13 2 1 0 = vL21_0 :=
  Dense.first (count := 8) qL21_8 pL21_0

private noncomputable def vR21_168 : Nat :=
  sevenBlock! R 4312 13 2 1 168 5 0

private theorem qR21_168 : Dense.pack (R.drop 168) 4312 13 2 1 0 = vR21_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR21_160 : Nat :=
  sevenBlock! R 4312 13 2 1 160 8 vR21_168

private theorem pR21_160 :
    Dense.pack ((R.drop 160).take 8) 4312 13 2 1 vR21_168 = vR21_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_160 : Dense.pack (R.drop 160) 4312 13 2 1 0 = vR21_160 :=
  Dense.suffix (start := 160) (count := 8) qR21_168 pR21_160

private noncomputable def vR21_152 : Nat :=
  sevenBlock! R 4312 13 2 1 152 8 vR21_160

private theorem pR21_152 :
    Dense.pack ((R.drop 152).take 8) 4312 13 2 1 vR21_160 = vR21_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_152 : Dense.pack (R.drop 152) 4312 13 2 1 0 = vR21_152 :=
  Dense.suffix (start := 152) (count := 8) qR21_160 pR21_152

private noncomputable def vR21_144 : Nat :=
  sevenBlock! R 4312 13 2 1 144 8 vR21_152

private theorem pR21_144 :
    Dense.pack ((R.drop 144).take 8) 4312 13 2 1 vR21_152 = vR21_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_144 : Dense.pack (R.drop 144) 4312 13 2 1 0 = vR21_144 :=
  Dense.suffix (start := 144) (count := 8) qR21_152 pR21_144

private noncomputable def vR21_136 : Nat :=
  sevenBlock! R 4312 13 2 1 136 8 vR21_144

private theorem pR21_136 :
    Dense.pack ((R.drop 136).take 8) 4312 13 2 1 vR21_144 = vR21_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_136 : Dense.pack (R.drop 136) 4312 13 2 1 0 = vR21_136 :=
  Dense.suffix (start := 136) (count := 8) qR21_144 pR21_136

private noncomputable def vR21_128 : Nat :=
  sevenBlock! R 4312 13 2 1 128 8 vR21_136

private theorem pR21_128 :
    Dense.pack ((R.drop 128).take 8) 4312 13 2 1 vR21_136 = vR21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_128 : Dense.pack (R.drop 128) 4312 13 2 1 0 = vR21_128 :=
  Dense.suffix (start := 128) (count := 8) qR21_136 pR21_128

private noncomputable def vR21_120 : Nat :=
  sevenBlock! R 4312 13 2 1 120 8 vR21_128

private theorem pR21_120 :
    Dense.pack ((R.drop 120).take 8) 4312 13 2 1 vR21_128 = vR21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_120 : Dense.pack (R.drop 120) 4312 13 2 1 0 = vR21_120 :=
  Dense.suffix (start := 120) (count := 8) qR21_128 pR21_120

private noncomputable def vR21_112 : Nat :=
  sevenBlock! R 4312 13 2 1 112 8 vR21_120

private theorem pR21_112 :
    Dense.pack ((R.drop 112).take 8) 4312 13 2 1 vR21_120 = vR21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_112 : Dense.pack (R.drop 112) 4312 13 2 1 0 = vR21_112 :=
  Dense.suffix (start := 112) (count := 8) qR21_120 pR21_112

private noncomputable def vR21_104 : Nat :=
  sevenBlock! R 4312 13 2 1 104 8 vR21_112

private theorem pR21_104 :
    Dense.pack ((R.drop 104).take 8) 4312 13 2 1 vR21_112 = vR21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_104 : Dense.pack (R.drop 104) 4312 13 2 1 0 = vR21_104 :=
  Dense.suffix (start := 104) (count := 8) qR21_112 pR21_104

private noncomputable def vR21_96 : Nat :=
  sevenBlock! R 4312 13 2 1 96 8 vR21_104

private theorem pR21_96 :
    Dense.pack ((R.drop 96).take 8) 4312 13 2 1 vR21_104 = vR21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_96 : Dense.pack (R.drop 96) 4312 13 2 1 0 = vR21_96 :=
  Dense.suffix (start := 96) (count := 8) qR21_104 pR21_96

private noncomputable def vR21_88 : Nat :=
  sevenBlock! R 4312 13 2 1 88 8 vR21_96

private theorem pR21_88 :
    Dense.pack ((R.drop 88).take 8) 4312 13 2 1 vR21_96 = vR21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_88 : Dense.pack (R.drop 88) 4312 13 2 1 0 = vR21_88 :=
  Dense.suffix (start := 88) (count := 8) qR21_96 pR21_88

private noncomputable def vR21_80 : Nat :=
  sevenBlock! R 4312 13 2 1 80 8 vR21_88

private theorem pR21_80 :
    Dense.pack ((R.drop 80).take 8) 4312 13 2 1 vR21_88 = vR21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_80 : Dense.pack (R.drop 80) 4312 13 2 1 0 = vR21_80 :=
  Dense.suffix (start := 80) (count := 8) qR21_88 pR21_80

private noncomputable def vR21_72 : Nat :=
  sevenBlock! R 4312 13 2 1 72 8 vR21_80

private theorem pR21_72 :
    Dense.pack ((R.drop 72).take 8) 4312 13 2 1 vR21_80 = vR21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_72 : Dense.pack (R.drop 72) 4312 13 2 1 0 = vR21_72 :=
  Dense.suffix (start := 72) (count := 8) qR21_80 pR21_72

private noncomputable def vR21_64 : Nat :=
  sevenBlock! R 4312 13 2 1 64 8 vR21_72

private theorem pR21_64 :
    Dense.pack ((R.drop 64).take 8) 4312 13 2 1 vR21_72 = vR21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_64 : Dense.pack (R.drop 64) 4312 13 2 1 0 = vR21_64 :=
  Dense.suffix (start := 64) (count := 8) qR21_72 pR21_64

private noncomputable def vR21_56 : Nat :=
  sevenBlock! R 4312 13 2 1 56 8 vR21_64

private theorem pR21_56 :
    Dense.pack ((R.drop 56).take 8) 4312 13 2 1 vR21_64 = vR21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_56 : Dense.pack (R.drop 56) 4312 13 2 1 0 = vR21_56 :=
  Dense.suffix (start := 56) (count := 8) qR21_64 pR21_56

private noncomputable def vR21_48 : Nat :=
  sevenBlock! R 4312 13 2 1 48 8 vR21_56

private theorem pR21_48 :
    Dense.pack ((R.drop 48).take 8) 4312 13 2 1 vR21_56 = vR21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_48 : Dense.pack (R.drop 48) 4312 13 2 1 0 = vR21_48 :=
  Dense.suffix (start := 48) (count := 8) qR21_56 pR21_48

private noncomputable def vR21_40 : Nat :=
  sevenBlock! R 4312 13 2 1 40 8 vR21_48

private theorem pR21_40 :
    Dense.pack ((R.drop 40).take 8) 4312 13 2 1 vR21_48 = vR21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_40 : Dense.pack (R.drop 40) 4312 13 2 1 0 = vR21_40 :=
  Dense.suffix (start := 40) (count := 8) qR21_48 pR21_40

private noncomputable def vR21_32 : Nat :=
  sevenBlock! R 4312 13 2 1 32 8 vR21_40

private theorem pR21_32 :
    Dense.pack ((R.drop 32).take 8) 4312 13 2 1 vR21_40 = vR21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_32 : Dense.pack (R.drop 32) 4312 13 2 1 0 = vR21_32 :=
  Dense.suffix (start := 32) (count := 8) qR21_40 pR21_32

private noncomputable def vR21_24 : Nat :=
  sevenBlock! R 4312 13 2 1 24 8 vR21_32

private theorem pR21_24 :
    Dense.pack ((R.drop 24).take 8) 4312 13 2 1 vR21_32 = vR21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_24 : Dense.pack (R.drop 24) 4312 13 2 1 0 = vR21_24 :=
  Dense.suffix (start := 24) (count := 8) qR21_32 pR21_24

private noncomputable def vR21_16 : Nat :=
  sevenBlock! R 4312 13 2 1 16 8 vR21_24

private theorem pR21_16 :
    Dense.pack ((R.drop 16).take 8) 4312 13 2 1 vR21_24 = vR21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_16 : Dense.pack (R.drop 16) 4312 13 2 1 0 = vR21_16 :=
  Dense.suffix (start := 16) (count := 8) qR21_24 pR21_16

private noncomputable def vR21_8 : Nat :=
  sevenBlock! R 4312 13 2 1 8 8 vR21_16

private theorem pR21_8 :
    Dense.pack ((R.drop 8).take 8) 4312 13 2 1 vR21_16 = vR21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_8 : Dense.pack (R.drop 8) 4312 13 2 1 0 = vR21_8 :=
  Dense.suffix (start := 8) (count := 8) qR21_16 pR21_8

private theorem pR21_0 : Dense.pack (R.take 8) 4312 13 2 1 vR21_8 = vL21_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_0 : Dense.pack R 4312 13 2 1 0 = vL21_0 :=
  Dense.first (count := 8) qR21_8 pR21_0

theorem joinedA21 : Dense.widePack L 4312 13 2 1 0 = Dense.widePack R 4312 13 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL21_0.trans qR21_0.symm

private noncomputable def vL22_168 : Nat :=
  sevenBlock! L 4312 27 2 2 168 5 0

private theorem qL22_168 : Dense.pack (L.drop 168) 4312 27 2 2 0 = vL22_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL22_160 : Nat :=
  sevenBlock! L 4312 27 2 2 160 8 vL22_168

private theorem pL22_160 :
    Dense.pack ((L.drop 160).take 8) 4312 27 2 2 vL22_168 = vL22_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_160 : Dense.pack (L.drop 160) 4312 27 2 2 0 = vL22_160 :=
  Dense.suffix (start := 160) (count := 8) qL22_168 pL22_160

private noncomputable def vL22_152 : Nat :=
  sevenBlock! L 4312 27 2 2 152 8 vL22_160

private theorem pL22_152 :
    Dense.pack ((L.drop 152).take 8) 4312 27 2 2 vL22_160 = vL22_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_152 : Dense.pack (L.drop 152) 4312 27 2 2 0 = vL22_152 :=
  Dense.suffix (start := 152) (count := 8) qL22_160 pL22_152

private noncomputable def vL22_144 : Nat :=
  sevenBlock! L 4312 27 2 2 144 8 vL22_152

private theorem pL22_144 :
    Dense.pack ((L.drop 144).take 8) 4312 27 2 2 vL22_152 = vL22_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_144 : Dense.pack (L.drop 144) 4312 27 2 2 0 = vL22_144 :=
  Dense.suffix (start := 144) (count := 8) qL22_152 pL22_144

private noncomputable def vL22_136 : Nat :=
  sevenBlock! L 4312 27 2 2 136 8 vL22_144

private theorem pL22_136 :
    Dense.pack ((L.drop 136).take 8) 4312 27 2 2 vL22_144 = vL22_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_136 : Dense.pack (L.drop 136) 4312 27 2 2 0 = vL22_136 :=
  Dense.suffix (start := 136) (count := 8) qL22_144 pL22_136

private noncomputable def vL22_128 : Nat :=
  sevenBlock! L 4312 27 2 2 128 8 vL22_136

private theorem pL22_128 :
    Dense.pack ((L.drop 128).take 8) 4312 27 2 2 vL22_136 = vL22_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_128 : Dense.pack (L.drop 128) 4312 27 2 2 0 = vL22_128 :=
  Dense.suffix (start := 128) (count := 8) qL22_136 pL22_128

private noncomputable def vL22_120 : Nat :=
  sevenBlock! L 4312 27 2 2 120 8 vL22_128

private theorem pL22_120 :
    Dense.pack ((L.drop 120).take 8) 4312 27 2 2 vL22_128 = vL22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_120 : Dense.pack (L.drop 120) 4312 27 2 2 0 = vL22_120 :=
  Dense.suffix (start := 120) (count := 8) qL22_128 pL22_120

private noncomputable def vL22_112 : Nat :=
  sevenBlock! L 4312 27 2 2 112 8 vL22_120

private theorem pL22_112 :
    Dense.pack ((L.drop 112).take 8) 4312 27 2 2 vL22_120 = vL22_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_112 : Dense.pack (L.drop 112) 4312 27 2 2 0 = vL22_112 :=
  Dense.suffix (start := 112) (count := 8) qL22_120 pL22_112

private noncomputable def vL22_104 : Nat :=
  sevenBlock! L 4312 27 2 2 104 8 vL22_112

private theorem pL22_104 :
    Dense.pack ((L.drop 104).take 8) 4312 27 2 2 vL22_112 = vL22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_104 : Dense.pack (L.drop 104) 4312 27 2 2 0 = vL22_104 :=
  Dense.suffix (start := 104) (count := 8) qL22_112 pL22_104

private noncomputable def vL22_96 : Nat :=
  sevenBlock! L 4312 27 2 2 96 8 vL22_104

private theorem pL22_96 :
    Dense.pack ((L.drop 96).take 8) 4312 27 2 2 vL22_104 = vL22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_96 : Dense.pack (L.drop 96) 4312 27 2 2 0 = vL22_96 :=
  Dense.suffix (start := 96) (count := 8) qL22_104 pL22_96

private noncomputable def vL22_88 : Nat :=
  sevenBlock! L 4312 27 2 2 88 8 vL22_96

private theorem pL22_88 :
    Dense.pack ((L.drop 88).take 8) 4312 27 2 2 vL22_96 = vL22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_88 : Dense.pack (L.drop 88) 4312 27 2 2 0 = vL22_88 :=
  Dense.suffix (start := 88) (count := 8) qL22_96 pL22_88

private noncomputable def vL22_80 : Nat :=
  sevenBlock! L 4312 27 2 2 80 8 vL22_88

private theorem pL22_80 :
    Dense.pack ((L.drop 80).take 8) 4312 27 2 2 vL22_88 = vL22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_80 : Dense.pack (L.drop 80) 4312 27 2 2 0 = vL22_80 :=
  Dense.suffix (start := 80) (count := 8) qL22_88 pL22_80

private noncomputable def vL22_72 : Nat :=
  sevenBlock! L 4312 27 2 2 72 8 vL22_80

private theorem pL22_72 :
    Dense.pack ((L.drop 72).take 8) 4312 27 2 2 vL22_80 = vL22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_72 : Dense.pack (L.drop 72) 4312 27 2 2 0 = vL22_72 :=
  Dense.suffix (start := 72) (count := 8) qL22_80 pL22_72

private noncomputable def vL22_64 : Nat :=
  sevenBlock! L 4312 27 2 2 64 8 vL22_72

private theorem pL22_64 :
    Dense.pack ((L.drop 64).take 8) 4312 27 2 2 vL22_72 = vL22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_64 : Dense.pack (L.drop 64) 4312 27 2 2 0 = vL22_64 :=
  Dense.suffix (start := 64) (count := 8) qL22_72 pL22_64

private noncomputable def vL22_56 : Nat :=
  sevenBlock! L 4312 27 2 2 56 8 vL22_64

private theorem pL22_56 :
    Dense.pack ((L.drop 56).take 8) 4312 27 2 2 vL22_64 = vL22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_56 : Dense.pack (L.drop 56) 4312 27 2 2 0 = vL22_56 :=
  Dense.suffix (start := 56) (count := 8) qL22_64 pL22_56

private noncomputable def vL22_48 : Nat :=
  sevenBlock! L 4312 27 2 2 48 8 vL22_56

private theorem pL22_48 :
    Dense.pack ((L.drop 48).take 8) 4312 27 2 2 vL22_56 = vL22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_48 : Dense.pack (L.drop 48) 4312 27 2 2 0 = vL22_48 :=
  Dense.suffix (start := 48) (count := 8) qL22_56 pL22_48

private noncomputable def vL22_40 : Nat :=
  sevenBlock! L 4312 27 2 2 40 8 vL22_48

private theorem pL22_40 :
    Dense.pack ((L.drop 40).take 8) 4312 27 2 2 vL22_48 = vL22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_40 : Dense.pack (L.drop 40) 4312 27 2 2 0 = vL22_40 :=
  Dense.suffix (start := 40) (count := 8) qL22_48 pL22_40

private noncomputable def vL22_32 : Nat :=
  sevenBlock! L 4312 27 2 2 32 8 vL22_40

private theorem pL22_32 :
    Dense.pack ((L.drop 32).take 8) 4312 27 2 2 vL22_40 = vL22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_32 : Dense.pack (L.drop 32) 4312 27 2 2 0 = vL22_32 :=
  Dense.suffix (start := 32) (count := 8) qL22_40 pL22_32

private noncomputable def vL22_24 : Nat :=
  sevenBlock! L 4312 27 2 2 24 8 vL22_32

private theorem pL22_24 :
    Dense.pack ((L.drop 24).take 8) 4312 27 2 2 vL22_32 = vL22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_24 : Dense.pack (L.drop 24) 4312 27 2 2 0 = vL22_24 :=
  Dense.suffix (start := 24) (count := 8) qL22_32 pL22_24

private noncomputable def vL22_16 : Nat :=
  sevenBlock! L 4312 27 2 2 16 8 vL22_24

private theorem pL22_16 :
    Dense.pack ((L.drop 16).take 8) 4312 27 2 2 vL22_24 = vL22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_16 : Dense.pack (L.drop 16) 4312 27 2 2 0 = vL22_16 :=
  Dense.suffix (start := 16) (count := 8) qL22_24 pL22_16

private noncomputable def vL22_8 : Nat :=
  sevenBlock! L 4312 27 2 2 8 8 vL22_16

private theorem pL22_8 :
    Dense.pack ((L.drop 8).take 8) 4312 27 2 2 vL22_16 = vL22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_8 : Dense.pack (L.drop 8) 4312 27 2 2 0 = vL22_8 :=
  Dense.suffix (start := 8) (count := 8) qL22_16 pL22_8

private noncomputable def vL22_0 : Nat :=
  sevenBlock! L 4312 27 2 2 0 8 vL22_8

private theorem pL22_0 : Dense.pack (L.take 8) 4312 27 2 2 vL22_8 = vL22_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_0 : Dense.pack L 4312 27 2 2 0 = vL22_0 :=
  Dense.first (count := 8) qL22_8 pL22_0

private noncomputable def vR22_168 : Nat :=
  sevenBlock! R 4312 27 2 2 168 5 0

private theorem qR22_168 : Dense.pack (R.drop 168) 4312 27 2 2 0 = vR22_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR22_160 : Nat :=
  sevenBlock! R 4312 27 2 2 160 8 vR22_168

private theorem pR22_160 :
    Dense.pack ((R.drop 160).take 8) 4312 27 2 2 vR22_168 = vR22_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_160 : Dense.pack (R.drop 160) 4312 27 2 2 0 = vR22_160 :=
  Dense.suffix (start := 160) (count := 8) qR22_168 pR22_160

private noncomputable def vR22_152 : Nat :=
  sevenBlock! R 4312 27 2 2 152 8 vR22_160

private theorem pR22_152 :
    Dense.pack ((R.drop 152).take 8) 4312 27 2 2 vR22_160 = vR22_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_152 : Dense.pack (R.drop 152) 4312 27 2 2 0 = vR22_152 :=
  Dense.suffix (start := 152) (count := 8) qR22_160 pR22_152

private noncomputable def vR22_144 : Nat :=
  sevenBlock! R 4312 27 2 2 144 8 vR22_152

private theorem pR22_144 :
    Dense.pack ((R.drop 144).take 8) 4312 27 2 2 vR22_152 = vR22_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_144 : Dense.pack (R.drop 144) 4312 27 2 2 0 = vR22_144 :=
  Dense.suffix (start := 144) (count := 8) qR22_152 pR22_144

private noncomputable def vR22_136 : Nat :=
  sevenBlock! R 4312 27 2 2 136 8 vR22_144

private theorem pR22_136 :
    Dense.pack ((R.drop 136).take 8) 4312 27 2 2 vR22_144 = vR22_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_136 : Dense.pack (R.drop 136) 4312 27 2 2 0 = vR22_136 :=
  Dense.suffix (start := 136) (count := 8) qR22_144 pR22_136

private noncomputable def vR22_128 : Nat :=
  sevenBlock! R 4312 27 2 2 128 8 vR22_136

private theorem pR22_128 :
    Dense.pack ((R.drop 128).take 8) 4312 27 2 2 vR22_136 = vR22_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_128 : Dense.pack (R.drop 128) 4312 27 2 2 0 = vR22_128 :=
  Dense.suffix (start := 128) (count := 8) qR22_136 pR22_128

private noncomputable def vR22_120 : Nat :=
  sevenBlock! R 4312 27 2 2 120 8 vR22_128

private theorem pR22_120 :
    Dense.pack ((R.drop 120).take 8) 4312 27 2 2 vR22_128 = vR22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_120 : Dense.pack (R.drop 120) 4312 27 2 2 0 = vR22_120 :=
  Dense.suffix (start := 120) (count := 8) qR22_128 pR22_120

private noncomputable def vR22_112 : Nat :=
  sevenBlock! R 4312 27 2 2 112 8 vR22_120

private theorem pR22_112 :
    Dense.pack ((R.drop 112).take 8) 4312 27 2 2 vR22_120 = vR22_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_112 : Dense.pack (R.drop 112) 4312 27 2 2 0 = vR22_112 :=
  Dense.suffix (start := 112) (count := 8) qR22_120 pR22_112

private noncomputable def vR22_104 : Nat :=
  sevenBlock! R 4312 27 2 2 104 8 vR22_112

private theorem pR22_104 :
    Dense.pack ((R.drop 104).take 8) 4312 27 2 2 vR22_112 = vR22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_104 : Dense.pack (R.drop 104) 4312 27 2 2 0 = vR22_104 :=
  Dense.suffix (start := 104) (count := 8) qR22_112 pR22_104

private noncomputable def vR22_96 : Nat :=
  sevenBlock! R 4312 27 2 2 96 8 vR22_104

private theorem pR22_96 :
    Dense.pack ((R.drop 96).take 8) 4312 27 2 2 vR22_104 = vR22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_96 : Dense.pack (R.drop 96) 4312 27 2 2 0 = vR22_96 :=
  Dense.suffix (start := 96) (count := 8) qR22_104 pR22_96

private noncomputable def vR22_88 : Nat :=
  sevenBlock! R 4312 27 2 2 88 8 vR22_96

private theorem pR22_88 :
    Dense.pack ((R.drop 88).take 8) 4312 27 2 2 vR22_96 = vR22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_88 : Dense.pack (R.drop 88) 4312 27 2 2 0 = vR22_88 :=
  Dense.suffix (start := 88) (count := 8) qR22_96 pR22_88

private noncomputable def vR22_80 : Nat :=
  sevenBlock! R 4312 27 2 2 80 8 vR22_88

private theorem pR22_80 :
    Dense.pack ((R.drop 80).take 8) 4312 27 2 2 vR22_88 = vR22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_80 : Dense.pack (R.drop 80) 4312 27 2 2 0 = vR22_80 :=
  Dense.suffix (start := 80) (count := 8) qR22_88 pR22_80

private noncomputable def vR22_72 : Nat :=
  sevenBlock! R 4312 27 2 2 72 8 vR22_80

private theorem pR22_72 :
    Dense.pack ((R.drop 72).take 8) 4312 27 2 2 vR22_80 = vR22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_72 : Dense.pack (R.drop 72) 4312 27 2 2 0 = vR22_72 :=
  Dense.suffix (start := 72) (count := 8) qR22_80 pR22_72

private noncomputable def vR22_64 : Nat :=
  sevenBlock! R 4312 27 2 2 64 8 vR22_72

private theorem pR22_64 :
    Dense.pack ((R.drop 64).take 8) 4312 27 2 2 vR22_72 = vR22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_64 : Dense.pack (R.drop 64) 4312 27 2 2 0 = vR22_64 :=
  Dense.suffix (start := 64) (count := 8) qR22_72 pR22_64

private noncomputable def vR22_56 : Nat :=
  sevenBlock! R 4312 27 2 2 56 8 vR22_64

private theorem pR22_56 :
    Dense.pack ((R.drop 56).take 8) 4312 27 2 2 vR22_64 = vR22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_56 : Dense.pack (R.drop 56) 4312 27 2 2 0 = vR22_56 :=
  Dense.suffix (start := 56) (count := 8) qR22_64 pR22_56

private noncomputable def vR22_48 : Nat :=
  sevenBlock! R 4312 27 2 2 48 8 vR22_56

private theorem pR22_48 :
    Dense.pack ((R.drop 48).take 8) 4312 27 2 2 vR22_56 = vR22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_48 : Dense.pack (R.drop 48) 4312 27 2 2 0 = vR22_48 :=
  Dense.suffix (start := 48) (count := 8) qR22_56 pR22_48

private noncomputable def vR22_40 : Nat :=
  sevenBlock! R 4312 27 2 2 40 8 vR22_48

private theorem pR22_40 :
    Dense.pack ((R.drop 40).take 8) 4312 27 2 2 vR22_48 = vR22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_40 : Dense.pack (R.drop 40) 4312 27 2 2 0 = vR22_40 :=
  Dense.suffix (start := 40) (count := 8) qR22_48 pR22_40

private noncomputable def vR22_32 : Nat :=
  sevenBlock! R 4312 27 2 2 32 8 vR22_40

private theorem pR22_32 :
    Dense.pack ((R.drop 32).take 8) 4312 27 2 2 vR22_40 = vR22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_32 : Dense.pack (R.drop 32) 4312 27 2 2 0 = vR22_32 :=
  Dense.suffix (start := 32) (count := 8) qR22_40 pR22_32

private noncomputable def vR22_24 : Nat :=
  sevenBlock! R 4312 27 2 2 24 8 vR22_32

private theorem pR22_24 :
    Dense.pack ((R.drop 24).take 8) 4312 27 2 2 vR22_32 = vR22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_24 : Dense.pack (R.drop 24) 4312 27 2 2 0 = vR22_24 :=
  Dense.suffix (start := 24) (count := 8) qR22_32 pR22_24

private noncomputable def vR22_16 : Nat :=
  sevenBlock! R 4312 27 2 2 16 8 vR22_24

private theorem pR22_16 :
    Dense.pack ((R.drop 16).take 8) 4312 27 2 2 vR22_24 = vR22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_16 : Dense.pack (R.drop 16) 4312 27 2 2 0 = vR22_16 :=
  Dense.suffix (start := 16) (count := 8) qR22_24 pR22_16

private noncomputable def vR22_8 : Nat :=
  sevenBlock! R 4312 27 2 2 8 8 vR22_16

private theorem pR22_8 :
    Dense.pack ((R.drop 8).take 8) 4312 27 2 2 vR22_16 = vR22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_8 : Dense.pack (R.drop 8) 4312 27 2 2 0 = vR22_8 :=
  Dense.suffix (start := 8) (count := 8) qR22_16 pR22_8

private theorem pR22_0 : Dense.pack (R.take 8) 4312 27 2 2 vR22_8 = vL22_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_0 : Dense.pack R 4312 27 2 2 0 = vL22_0 :=
  Dense.first (count := 8) qR22_8 pR22_0

theorem joinedA22 : Dense.widePack L 4312 27 2 2 0 = Dense.widePack R 4312 27 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL22_0.trans qR22_0.symm

private noncomputable def vL23_168 : Nat :=
  sevenBlock! L 4312 20 2 3 168 5 0

private theorem qL23_168 : Dense.pack (L.drop 168) 4312 20 2 3 0 = vL23_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL23_160 : Nat :=
  sevenBlock! L 4312 20 2 3 160 8 vL23_168

private theorem pL23_160 :
    Dense.pack ((L.drop 160).take 8) 4312 20 2 3 vL23_168 = vL23_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_160 : Dense.pack (L.drop 160) 4312 20 2 3 0 = vL23_160 :=
  Dense.suffix (start := 160) (count := 8) qL23_168 pL23_160

private noncomputable def vL23_152 : Nat :=
  sevenBlock! L 4312 20 2 3 152 8 vL23_160

private theorem pL23_152 :
    Dense.pack ((L.drop 152).take 8) 4312 20 2 3 vL23_160 = vL23_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_152 : Dense.pack (L.drop 152) 4312 20 2 3 0 = vL23_152 :=
  Dense.suffix (start := 152) (count := 8) qL23_160 pL23_152

private noncomputable def vL23_144 : Nat :=
  sevenBlock! L 4312 20 2 3 144 8 vL23_152

private theorem pL23_144 :
    Dense.pack ((L.drop 144).take 8) 4312 20 2 3 vL23_152 = vL23_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_144 : Dense.pack (L.drop 144) 4312 20 2 3 0 = vL23_144 :=
  Dense.suffix (start := 144) (count := 8) qL23_152 pL23_144

private noncomputable def vL23_136 : Nat :=
  sevenBlock! L 4312 20 2 3 136 8 vL23_144

private theorem pL23_136 :
    Dense.pack ((L.drop 136).take 8) 4312 20 2 3 vL23_144 = vL23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_136 : Dense.pack (L.drop 136) 4312 20 2 3 0 = vL23_136 :=
  Dense.suffix (start := 136) (count := 8) qL23_144 pL23_136

private noncomputable def vL23_128 : Nat :=
  sevenBlock! L 4312 20 2 3 128 8 vL23_136

private theorem pL23_128 :
    Dense.pack ((L.drop 128).take 8) 4312 20 2 3 vL23_136 = vL23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_128 : Dense.pack (L.drop 128) 4312 20 2 3 0 = vL23_128 :=
  Dense.suffix (start := 128) (count := 8) qL23_136 pL23_128

private noncomputable def vL23_120 : Nat :=
  sevenBlock! L 4312 20 2 3 120 8 vL23_128

private theorem pL23_120 :
    Dense.pack ((L.drop 120).take 8) 4312 20 2 3 vL23_128 = vL23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_120 : Dense.pack (L.drop 120) 4312 20 2 3 0 = vL23_120 :=
  Dense.suffix (start := 120) (count := 8) qL23_128 pL23_120

private noncomputable def vL23_112 : Nat :=
  sevenBlock! L 4312 20 2 3 112 8 vL23_120

private theorem pL23_112 :
    Dense.pack ((L.drop 112).take 8) 4312 20 2 3 vL23_120 = vL23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_112 : Dense.pack (L.drop 112) 4312 20 2 3 0 = vL23_112 :=
  Dense.suffix (start := 112) (count := 8) qL23_120 pL23_112

private noncomputable def vL23_104 : Nat :=
  sevenBlock! L 4312 20 2 3 104 8 vL23_112

private theorem pL23_104 :
    Dense.pack ((L.drop 104).take 8) 4312 20 2 3 vL23_112 = vL23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_104 : Dense.pack (L.drop 104) 4312 20 2 3 0 = vL23_104 :=
  Dense.suffix (start := 104) (count := 8) qL23_112 pL23_104

private noncomputable def vL23_96 : Nat :=
  sevenBlock! L 4312 20 2 3 96 8 vL23_104

private theorem pL23_96 :
    Dense.pack ((L.drop 96).take 8) 4312 20 2 3 vL23_104 = vL23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_96 : Dense.pack (L.drop 96) 4312 20 2 3 0 = vL23_96 :=
  Dense.suffix (start := 96) (count := 8) qL23_104 pL23_96

private noncomputable def vL23_88 : Nat :=
  sevenBlock! L 4312 20 2 3 88 8 vL23_96

private theorem pL23_88 :
    Dense.pack ((L.drop 88).take 8) 4312 20 2 3 vL23_96 = vL23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_88 : Dense.pack (L.drop 88) 4312 20 2 3 0 = vL23_88 :=
  Dense.suffix (start := 88) (count := 8) qL23_96 pL23_88

private noncomputable def vL23_80 : Nat :=
  sevenBlock! L 4312 20 2 3 80 8 vL23_88

private theorem pL23_80 :
    Dense.pack ((L.drop 80).take 8) 4312 20 2 3 vL23_88 = vL23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_80 : Dense.pack (L.drop 80) 4312 20 2 3 0 = vL23_80 :=
  Dense.suffix (start := 80) (count := 8) qL23_88 pL23_80

private noncomputable def vL23_72 : Nat :=
  sevenBlock! L 4312 20 2 3 72 8 vL23_80

private theorem pL23_72 :
    Dense.pack ((L.drop 72).take 8) 4312 20 2 3 vL23_80 = vL23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_72 : Dense.pack (L.drop 72) 4312 20 2 3 0 = vL23_72 :=
  Dense.suffix (start := 72) (count := 8) qL23_80 pL23_72

private noncomputable def vL23_64 : Nat :=
  sevenBlock! L 4312 20 2 3 64 8 vL23_72

private theorem pL23_64 :
    Dense.pack ((L.drop 64).take 8) 4312 20 2 3 vL23_72 = vL23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_64 : Dense.pack (L.drop 64) 4312 20 2 3 0 = vL23_64 :=
  Dense.suffix (start := 64) (count := 8) qL23_72 pL23_64

private noncomputable def vL23_56 : Nat :=
  sevenBlock! L 4312 20 2 3 56 8 vL23_64

private theorem pL23_56 :
    Dense.pack ((L.drop 56).take 8) 4312 20 2 3 vL23_64 = vL23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_56 : Dense.pack (L.drop 56) 4312 20 2 3 0 = vL23_56 :=
  Dense.suffix (start := 56) (count := 8) qL23_64 pL23_56

private noncomputable def vL23_48 : Nat :=
  sevenBlock! L 4312 20 2 3 48 8 vL23_56

private theorem pL23_48 :
    Dense.pack ((L.drop 48).take 8) 4312 20 2 3 vL23_56 = vL23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_48 : Dense.pack (L.drop 48) 4312 20 2 3 0 = vL23_48 :=
  Dense.suffix (start := 48) (count := 8) qL23_56 pL23_48

private noncomputable def vL23_40 : Nat :=
  sevenBlock! L 4312 20 2 3 40 8 vL23_48

private theorem pL23_40 :
    Dense.pack ((L.drop 40).take 8) 4312 20 2 3 vL23_48 = vL23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_40 : Dense.pack (L.drop 40) 4312 20 2 3 0 = vL23_40 :=
  Dense.suffix (start := 40) (count := 8) qL23_48 pL23_40

private noncomputable def vL23_32 : Nat :=
  sevenBlock! L 4312 20 2 3 32 8 vL23_40

private theorem pL23_32 :
    Dense.pack ((L.drop 32).take 8) 4312 20 2 3 vL23_40 = vL23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_32 : Dense.pack (L.drop 32) 4312 20 2 3 0 = vL23_32 :=
  Dense.suffix (start := 32) (count := 8) qL23_40 pL23_32

private noncomputable def vL23_24 : Nat :=
  sevenBlock! L 4312 20 2 3 24 8 vL23_32

private theorem pL23_24 :
    Dense.pack ((L.drop 24).take 8) 4312 20 2 3 vL23_32 = vL23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_24 : Dense.pack (L.drop 24) 4312 20 2 3 0 = vL23_24 :=
  Dense.suffix (start := 24) (count := 8) qL23_32 pL23_24

private noncomputable def vL23_16 : Nat :=
  sevenBlock! L 4312 20 2 3 16 8 vL23_24

private theorem pL23_16 :
    Dense.pack ((L.drop 16).take 8) 4312 20 2 3 vL23_24 = vL23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_16 : Dense.pack (L.drop 16) 4312 20 2 3 0 = vL23_16 :=
  Dense.suffix (start := 16) (count := 8) qL23_24 pL23_16

private noncomputable def vL23_8 : Nat :=
  sevenBlock! L 4312 20 2 3 8 8 vL23_16

private theorem pL23_8 :
    Dense.pack ((L.drop 8).take 8) 4312 20 2 3 vL23_16 = vL23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_8 : Dense.pack (L.drop 8) 4312 20 2 3 0 = vL23_8 :=
  Dense.suffix (start := 8) (count := 8) qL23_16 pL23_8

private noncomputable def vL23_0 : Nat :=
  sevenBlock! L 4312 20 2 3 0 8 vL23_8

private theorem pL23_0 : Dense.pack (L.take 8) 4312 20 2 3 vL23_8 = vL23_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_0 : Dense.pack L 4312 20 2 3 0 = vL23_0 :=
  Dense.first (count := 8) qL23_8 pL23_0

private noncomputable def vR23_168 : Nat :=
  sevenBlock! R 4312 20 2 3 168 5 0

private theorem qR23_168 : Dense.pack (R.drop 168) 4312 20 2 3 0 = vR23_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR23_160 : Nat :=
  sevenBlock! R 4312 20 2 3 160 8 vR23_168

private theorem pR23_160 :
    Dense.pack ((R.drop 160).take 8) 4312 20 2 3 vR23_168 = vR23_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_160 : Dense.pack (R.drop 160) 4312 20 2 3 0 = vR23_160 :=
  Dense.suffix (start := 160) (count := 8) qR23_168 pR23_160

private noncomputable def vR23_152 : Nat :=
  sevenBlock! R 4312 20 2 3 152 8 vR23_160

private theorem pR23_152 :
    Dense.pack ((R.drop 152).take 8) 4312 20 2 3 vR23_160 = vR23_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_152 : Dense.pack (R.drop 152) 4312 20 2 3 0 = vR23_152 :=
  Dense.suffix (start := 152) (count := 8) qR23_160 pR23_152

private noncomputable def vR23_144 : Nat :=
  sevenBlock! R 4312 20 2 3 144 8 vR23_152

private theorem pR23_144 :
    Dense.pack ((R.drop 144).take 8) 4312 20 2 3 vR23_152 = vR23_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_144 : Dense.pack (R.drop 144) 4312 20 2 3 0 = vR23_144 :=
  Dense.suffix (start := 144) (count := 8) qR23_152 pR23_144

private noncomputable def vR23_136 : Nat :=
  sevenBlock! R 4312 20 2 3 136 8 vR23_144

private theorem pR23_136 :
    Dense.pack ((R.drop 136).take 8) 4312 20 2 3 vR23_144 = vR23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_136 : Dense.pack (R.drop 136) 4312 20 2 3 0 = vR23_136 :=
  Dense.suffix (start := 136) (count := 8) qR23_144 pR23_136

private noncomputable def vR23_128 : Nat :=
  sevenBlock! R 4312 20 2 3 128 8 vR23_136

private theorem pR23_128 :
    Dense.pack ((R.drop 128).take 8) 4312 20 2 3 vR23_136 = vR23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_128 : Dense.pack (R.drop 128) 4312 20 2 3 0 = vR23_128 :=
  Dense.suffix (start := 128) (count := 8) qR23_136 pR23_128

private noncomputable def vR23_120 : Nat :=
  sevenBlock! R 4312 20 2 3 120 8 vR23_128

private theorem pR23_120 :
    Dense.pack ((R.drop 120).take 8) 4312 20 2 3 vR23_128 = vR23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_120 : Dense.pack (R.drop 120) 4312 20 2 3 0 = vR23_120 :=
  Dense.suffix (start := 120) (count := 8) qR23_128 pR23_120

private noncomputable def vR23_112 : Nat :=
  sevenBlock! R 4312 20 2 3 112 8 vR23_120

private theorem pR23_112 :
    Dense.pack ((R.drop 112).take 8) 4312 20 2 3 vR23_120 = vR23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_112 : Dense.pack (R.drop 112) 4312 20 2 3 0 = vR23_112 :=
  Dense.suffix (start := 112) (count := 8) qR23_120 pR23_112

private noncomputable def vR23_104 : Nat :=
  sevenBlock! R 4312 20 2 3 104 8 vR23_112

private theorem pR23_104 :
    Dense.pack ((R.drop 104).take 8) 4312 20 2 3 vR23_112 = vR23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_104 : Dense.pack (R.drop 104) 4312 20 2 3 0 = vR23_104 :=
  Dense.suffix (start := 104) (count := 8) qR23_112 pR23_104

private noncomputable def vR23_96 : Nat :=
  sevenBlock! R 4312 20 2 3 96 8 vR23_104

private theorem pR23_96 :
    Dense.pack ((R.drop 96).take 8) 4312 20 2 3 vR23_104 = vR23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_96 : Dense.pack (R.drop 96) 4312 20 2 3 0 = vR23_96 :=
  Dense.suffix (start := 96) (count := 8) qR23_104 pR23_96

private noncomputable def vR23_88 : Nat :=
  sevenBlock! R 4312 20 2 3 88 8 vR23_96

private theorem pR23_88 :
    Dense.pack ((R.drop 88).take 8) 4312 20 2 3 vR23_96 = vR23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_88 : Dense.pack (R.drop 88) 4312 20 2 3 0 = vR23_88 :=
  Dense.suffix (start := 88) (count := 8) qR23_96 pR23_88

private noncomputable def vR23_80 : Nat :=
  sevenBlock! R 4312 20 2 3 80 8 vR23_88

private theorem pR23_80 :
    Dense.pack ((R.drop 80).take 8) 4312 20 2 3 vR23_88 = vR23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_80 : Dense.pack (R.drop 80) 4312 20 2 3 0 = vR23_80 :=
  Dense.suffix (start := 80) (count := 8) qR23_88 pR23_80

private noncomputable def vR23_72 : Nat :=
  sevenBlock! R 4312 20 2 3 72 8 vR23_80

private theorem pR23_72 :
    Dense.pack ((R.drop 72).take 8) 4312 20 2 3 vR23_80 = vR23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_72 : Dense.pack (R.drop 72) 4312 20 2 3 0 = vR23_72 :=
  Dense.suffix (start := 72) (count := 8) qR23_80 pR23_72

private noncomputable def vR23_64 : Nat :=
  sevenBlock! R 4312 20 2 3 64 8 vR23_72

private theorem pR23_64 :
    Dense.pack ((R.drop 64).take 8) 4312 20 2 3 vR23_72 = vR23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_64 : Dense.pack (R.drop 64) 4312 20 2 3 0 = vR23_64 :=
  Dense.suffix (start := 64) (count := 8) qR23_72 pR23_64

private noncomputable def vR23_56 : Nat :=
  sevenBlock! R 4312 20 2 3 56 8 vR23_64

private theorem pR23_56 :
    Dense.pack ((R.drop 56).take 8) 4312 20 2 3 vR23_64 = vR23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_56 : Dense.pack (R.drop 56) 4312 20 2 3 0 = vR23_56 :=
  Dense.suffix (start := 56) (count := 8) qR23_64 pR23_56

private noncomputable def vR23_48 : Nat :=
  sevenBlock! R 4312 20 2 3 48 8 vR23_56

private theorem pR23_48 :
    Dense.pack ((R.drop 48).take 8) 4312 20 2 3 vR23_56 = vR23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_48 : Dense.pack (R.drop 48) 4312 20 2 3 0 = vR23_48 :=
  Dense.suffix (start := 48) (count := 8) qR23_56 pR23_48

private noncomputable def vR23_40 : Nat :=
  sevenBlock! R 4312 20 2 3 40 8 vR23_48

private theorem pR23_40 :
    Dense.pack ((R.drop 40).take 8) 4312 20 2 3 vR23_48 = vR23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_40 : Dense.pack (R.drop 40) 4312 20 2 3 0 = vR23_40 :=
  Dense.suffix (start := 40) (count := 8) qR23_48 pR23_40

private noncomputable def vR23_32 : Nat :=
  sevenBlock! R 4312 20 2 3 32 8 vR23_40

private theorem pR23_32 :
    Dense.pack ((R.drop 32).take 8) 4312 20 2 3 vR23_40 = vR23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_32 : Dense.pack (R.drop 32) 4312 20 2 3 0 = vR23_32 :=
  Dense.suffix (start := 32) (count := 8) qR23_40 pR23_32

private noncomputable def vR23_24 : Nat :=
  sevenBlock! R 4312 20 2 3 24 8 vR23_32

private theorem pR23_24 :
    Dense.pack ((R.drop 24).take 8) 4312 20 2 3 vR23_32 = vR23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_24 : Dense.pack (R.drop 24) 4312 20 2 3 0 = vR23_24 :=
  Dense.suffix (start := 24) (count := 8) qR23_32 pR23_24

private noncomputable def vR23_16 : Nat :=
  sevenBlock! R 4312 20 2 3 16 8 vR23_24

private theorem pR23_16 :
    Dense.pack ((R.drop 16).take 8) 4312 20 2 3 vR23_24 = vR23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_16 : Dense.pack (R.drop 16) 4312 20 2 3 0 = vR23_16 :=
  Dense.suffix (start := 16) (count := 8) qR23_24 pR23_16

private noncomputable def vR23_8 : Nat :=
  sevenBlock! R 4312 20 2 3 8 8 vR23_16

private theorem pR23_8 :
    Dense.pack ((R.drop 8).take 8) 4312 20 2 3 vR23_16 = vR23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_8 : Dense.pack (R.drop 8) 4312 20 2 3 0 = vR23_8 :=
  Dense.suffix (start := 8) (count := 8) qR23_16 pR23_8

private theorem pR23_0 : Dense.pack (R.take 8) 4312 20 2 3 vR23_8 = vL23_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_0 : Dense.pack R 4312 20 2 3 0 = vL23_0 :=
  Dense.first (count := 8) qR23_8 pR23_0

theorem joinedA23 : Dense.widePack L 4312 20 2 3 0 = Dense.widePack R 4312 20 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL23_0.trans qR23_0.symm

private noncomputable def vL24_168 : Nat :=
  sevenBlock! L 4312 30 2 4 168 5 0

private theorem qL24_168 : Dense.pack (L.drop 168) 4312 30 2 4 0 = vL24_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL24_160 : Nat :=
  sevenBlock! L 4312 30 2 4 160 8 vL24_168

private theorem pL24_160 :
    Dense.pack ((L.drop 160).take 8) 4312 30 2 4 vL24_168 = vL24_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_160 : Dense.pack (L.drop 160) 4312 30 2 4 0 = vL24_160 :=
  Dense.suffix (start := 160) (count := 8) qL24_168 pL24_160

private noncomputable def vL24_152 : Nat :=
  sevenBlock! L 4312 30 2 4 152 8 vL24_160

private theorem pL24_152 :
    Dense.pack ((L.drop 152).take 8) 4312 30 2 4 vL24_160 = vL24_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_152 : Dense.pack (L.drop 152) 4312 30 2 4 0 = vL24_152 :=
  Dense.suffix (start := 152) (count := 8) qL24_160 pL24_152

private noncomputable def vL24_144 : Nat :=
  sevenBlock! L 4312 30 2 4 144 8 vL24_152

private theorem pL24_144 :
    Dense.pack ((L.drop 144).take 8) 4312 30 2 4 vL24_152 = vL24_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_144 : Dense.pack (L.drop 144) 4312 30 2 4 0 = vL24_144 :=
  Dense.suffix (start := 144) (count := 8) qL24_152 pL24_144

private noncomputable def vL24_136 : Nat :=
  sevenBlock! L 4312 30 2 4 136 8 vL24_144

private theorem pL24_136 :
    Dense.pack ((L.drop 136).take 8) 4312 30 2 4 vL24_144 = vL24_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_136 : Dense.pack (L.drop 136) 4312 30 2 4 0 = vL24_136 :=
  Dense.suffix (start := 136) (count := 8) qL24_144 pL24_136

private noncomputable def vL24_128 : Nat :=
  sevenBlock! L 4312 30 2 4 128 8 vL24_136

private theorem pL24_128 :
    Dense.pack ((L.drop 128).take 8) 4312 30 2 4 vL24_136 = vL24_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_128 : Dense.pack (L.drop 128) 4312 30 2 4 0 = vL24_128 :=
  Dense.suffix (start := 128) (count := 8) qL24_136 pL24_128

private noncomputable def vL24_120 : Nat :=
  sevenBlock! L 4312 30 2 4 120 8 vL24_128

private theorem pL24_120 :
    Dense.pack ((L.drop 120).take 8) 4312 30 2 4 vL24_128 = vL24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_120 : Dense.pack (L.drop 120) 4312 30 2 4 0 = vL24_120 :=
  Dense.suffix (start := 120) (count := 8) qL24_128 pL24_120

private noncomputable def vL24_112 : Nat :=
  sevenBlock! L 4312 30 2 4 112 8 vL24_120

private theorem pL24_112 :
    Dense.pack ((L.drop 112).take 8) 4312 30 2 4 vL24_120 = vL24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_112 : Dense.pack (L.drop 112) 4312 30 2 4 0 = vL24_112 :=
  Dense.suffix (start := 112) (count := 8) qL24_120 pL24_112

private noncomputable def vL24_104 : Nat :=
  sevenBlock! L 4312 30 2 4 104 8 vL24_112

private theorem pL24_104 :
    Dense.pack ((L.drop 104).take 8) 4312 30 2 4 vL24_112 = vL24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_104 : Dense.pack (L.drop 104) 4312 30 2 4 0 = vL24_104 :=
  Dense.suffix (start := 104) (count := 8) qL24_112 pL24_104

private noncomputable def vL24_96 : Nat :=
  sevenBlock! L 4312 30 2 4 96 8 vL24_104

private theorem pL24_96 :
    Dense.pack ((L.drop 96).take 8) 4312 30 2 4 vL24_104 = vL24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_96 : Dense.pack (L.drop 96) 4312 30 2 4 0 = vL24_96 :=
  Dense.suffix (start := 96) (count := 8) qL24_104 pL24_96

private noncomputable def vL24_88 : Nat :=
  sevenBlock! L 4312 30 2 4 88 8 vL24_96

private theorem pL24_88 :
    Dense.pack ((L.drop 88).take 8) 4312 30 2 4 vL24_96 = vL24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_88 : Dense.pack (L.drop 88) 4312 30 2 4 0 = vL24_88 :=
  Dense.suffix (start := 88) (count := 8) qL24_96 pL24_88

private noncomputable def vL24_80 : Nat :=
  sevenBlock! L 4312 30 2 4 80 8 vL24_88

private theorem pL24_80 :
    Dense.pack ((L.drop 80).take 8) 4312 30 2 4 vL24_88 = vL24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_80 : Dense.pack (L.drop 80) 4312 30 2 4 0 = vL24_80 :=
  Dense.suffix (start := 80) (count := 8) qL24_88 pL24_80

private noncomputable def vL24_72 : Nat :=
  sevenBlock! L 4312 30 2 4 72 8 vL24_80

private theorem pL24_72 :
    Dense.pack ((L.drop 72).take 8) 4312 30 2 4 vL24_80 = vL24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_72 : Dense.pack (L.drop 72) 4312 30 2 4 0 = vL24_72 :=
  Dense.suffix (start := 72) (count := 8) qL24_80 pL24_72

private noncomputable def vL24_64 : Nat :=
  sevenBlock! L 4312 30 2 4 64 8 vL24_72

private theorem pL24_64 :
    Dense.pack ((L.drop 64).take 8) 4312 30 2 4 vL24_72 = vL24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_64 : Dense.pack (L.drop 64) 4312 30 2 4 0 = vL24_64 :=
  Dense.suffix (start := 64) (count := 8) qL24_72 pL24_64

private noncomputable def vL24_56 : Nat :=
  sevenBlock! L 4312 30 2 4 56 8 vL24_64

private theorem pL24_56 :
    Dense.pack ((L.drop 56).take 8) 4312 30 2 4 vL24_64 = vL24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_56 : Dense.pack (L.drop 56) 4312 30 2 4 0 = vL24_56 :=
  Dense.suffix (start := 56) (count := 8) qL24_64 pL24_56

private noncomputable def vL24_48 : Nat :=
  sevenBlock! L 4312 30 2 4 48 8 vL24_56

private theorem pL24_48 :
    Dense.pack ((L.drop 48).take 8) 4312 30 2 4 vL24_56 = vL24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_48 : Dense.pack (L.drop 48) 4312 30 2 4 0 = vL24_48 :=
  Dense.suffix (start := 48) (count := 8) qL24_56 pL24_48

private noncomputable def vL24_40 : Nat :=
  sevenBlock! L 4312 30 2 4 40 8 vL24_48

private theorem pL24_40 :
    Dense.pack ((L.drop 40).take 8) 4312 30 2 4 vL24_48 = vL24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_40 : Dense.pack (L.drop 40) 4312 30 2 4 0 = vL24_40 :=
  Dense.suffix (start := 40) (count := 8) qL24_48 pL24_40

private noncomputable def vL24_32 : Nat :=
  sevenBlock! L 4312 30 2 4 32 8 vL24_40

private theorem pL24_32 :
    Dense.pack ((L.drop 32).take 8) 4312 30 2 4 vL24_40 = vL24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_32 : Dense.pack (L.drop 32) 4312 30 2 4 0 = vL24_32 :=
  Dense.suffix (start := 32) (count := 8) qL24_40 pL24_32

private noncomputable def vL24_24 : Nat :=
  sevenBlock! L 4312 30 2 4 24 8 vL24_32

private theorem pL24_24 :
    Dense.pack ((L.drop 24).take 8) 4312 30 2 4 vL24_32 = vL24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_24 : Dense.pack (L.drop 24) 4312 30 2 4 0 = vL24_24 :=
  Dense.suffix (start := 24) (count := 8) qL24_32 pL24_24

private noncomputable def vL24_16 : Nat :=
  sevenBlock! L 4312 30 2 4 16 8 vL24_24

private theorem pL24_16 :
    Dense.pack ((L.drop 16).take 8) 4312 30 2 4 vL24_24 = vL24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_16 : Dense.pack (L.drop 16) 4312 30 2 4 0 = vL24_16 :=
  Dense.suffix (start := 16) (count := 8) qL24_24 pL24_16

private noncomputable def vL24_8 : Nat :=
  sevenBlock! L 4312 30 2 4 8 8 vL24_16

private theorem pL24_8 :
    Dense.pack ((L.drop 8).take 8) 4312 30 2 4 vL24_16 = vL24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_8 : Dense.pack (L.drop 8) 4312 30 2 4 0 = vL24_8 :=
  Dense.suffix (start := 8) (count := 8) qL24_16 pL24_8

private noncomputable def vL24_0 : Nat :=
  sevenBlock! L 4312 30 2 4 0 8 vL24_8

private theorem pL24_0 : Dense.pack (L.take 8) 4312 30 2 4 vL24_8 = vL24_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_0 : Dense.pack L 4312 30 2 4 0 = vL24_0 :=
  Dense.first (count := 8) qL24_8 pL24_0

private noncomputable def vR24_168 : Nat :=
  sevenBlock! R 4312 30 2 4 168 5 0

private theorem qR24_168 : Dense.pack (R.drop 168) 4312 30 2 4 0 = vR24_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR24_160 : Nat :=
  sevenBlock! R 4312 30 2 4 160 8 vR24_168

private theorem pR24_160 :
    Dense.pack ((R.drop 160).take 8) 4312 30 2 4 vR24_168 = vR24_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_160 : Dense.pack (R.drop 160) 4312 30 2 4 0 = vR24_160 :=
  Dense.suffix (start := 160) (count := 8) qR24_168 pR24_160

private noncomputable def vR24_152 : Nat :=
  sevenBlock! R 4312 30 2 4 152 8 vR24_160

private theorem pR24_152 :
    Dense.pack ((R.drop 152).take 8) 4312 30 2 4 vR24_160 = vR24_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_152 : Dense.pack (R.drop 152) 4312 30 2 4 0 = vR24_152 :=
  Dense.suffix (start := 152) (count := 8) qR24_160 pR24_152

private noncomputable def vR24_144 : Nat :=
  sevenBlock! R 4312 30 2 4 144 8 vR24_152

private theorem pR24_144 :
    Dense.pack ((R.drop 144).take 8) 4312 30 2 4 vR24_152 = vR24_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_144 : Dense.pack (R.drop 144) 4312 30 2 4 0 = vR24_144 :=
  Dense.suffix (start := 144) (count := 8) qR24_152 pR24_144

private noncomputable def vR24_136 : Nat :=
  sevenBlock! R 4312 30 2 4 136 8 vR24_144

private theorem pR24_136 :
    Dense.pack ((R.drop 136).take 8) 4312 30 2 4 vR24_144 = vR24_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_136 : Dense.pack (R.drop 136) 4312 30 2 4 0 = vR24_136 :=
  Dense.suffix (start := 136) (count := 8) qR24_144 pR24_136

private noncomputable def vR24_128 : Nat :=
  sevenBlock! R 4312 30 2 4 128 8 vR24_136

private theorem pR24_128 :
    Dense.pack ((R.drop 128).take 8) 4312 30 2 4 vR24_136 = vR24_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_128 : Dense.pack (R.drop 128) 4312 30 2 4 0 = vR24_128 :=
  Dense.suffix (start := 128) (count := 8) qR24_136 pR24_128

private noncomputable def vR24_120 : Nat :=
  sevenBlock! R 4312 30 2 4 120 8 vR24_128

private theorem pR24_120 :
    Dense.pack ((R.drop 120).take 8) 4312 30 2 4 vR24_128 = vR24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_120 : Dense.pack (R.drop 120) 4312 30 2 4 0 = vR24_120 :=
  Dense.suffix (start := 120) (count := 8) qR24_128 pR24_120

private noncomputable def vR24_112 : Nat :=
  sevenBlock! R 4312 30 2 4 112 8 vR24_120

private theorem pR24_112 :
    Dense.pack ((R.drop 112).take 8) 4312 30 2 4 vR24_120 = vR24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_112 : Dense.pack (R.drop 112) 4312 30 2 4 0 = vR24_112 :=
  Dense.suffix (start := 112) (count := 8) qR24_120 pR24_112

private noncomputable def vR24_104 : Nat :=
  sevenBlock! R 4312 30 2 4 104 8 vR24_112

private theorem pR24_104 :
    Dense.pack ((R.drop 104).take 8) 4312 30 2 4 vR24_112 = vR24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_104 : Dense.pack (R.drop 104) 4312 30 2 4 0 = vR24_104 :=
  Dense.suffix (start := 104) (count := 8) qR24_112 pR24_104

private noncomputable def vR24_96 : Nat :=
  sevenBlock! R 4312 30 2 4 96 8 vR24_104

private theorem pR24_96 :
    Dense.pack ((R.drop 96).take 8) 4312 30 2 4 vR24_104 = vR24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_96 : Dense.pack (R.drop 96) 4312 30 2 4 0 = vR24_96 :=
  Dense.suffix (start := 96) (count := 8) qR24_104 pR24_96

private noncomputable def vR24_88 : Nat :=
  sevenBlock! R 4312 30 2 4 88 8 vR24_96

private theorem pR24_88 :
    Dense.pack ((R.drop 88).take 8) 4312 30 2 4 vR24_96 = vR24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_88 : Dense.pack (R.drop 88) 4312 30 2 4 0 = vR24_88 :=
  Dense.suffix (start := 88) (count := 8) qR24_96 pR24_88

private noncomputable def vR24_80 : Nat :=
  sevenBlock! R 4312 30 2 4 80 8 vR24_88

private theorem pR24_80 :
    Dense.pack ((R.drop 80).take 8) 4312 30 2 4 vR24_88 = vR24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_80 : Dense.pack (R.drop 80) 4312 30 2 4 0 = vR24_80 :=
  Dense.suffix (start := 80) (count := 8) qR24_88 pR24_80

private noncomputable def vR24_72 : Nat :=
  sevenBlock! R 4312 30 2 4 72 8 vR24_80

private theorem pR24_72 :
    Dense.pack ((R.drop 72).take 8) 4312 30 2 4 vR24_80 = vR24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_72 : Dense.pack (R.drop 72) 4312 30 2 4 0 = vR24_72 :=
  Dense.suffix (start := 72) (count := 8) qR24_80 pR24_72

private noncomputable def vR24_64 : Nat :=
  sevenBlock! R 4312 30 2 4 64 8 vR24_72

private theorem pR24_64 :
    Dense.pack ((R.drop 64).take 8) 4312 30 2 4 vR24_72 = vR24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_64 : Dense.pack (R.drop 64) 4312 30 2 4 0 = vR24_64 :=
  Dense.suffix (start := 64) (count := 8) qR24_72 pR24_64

private noncomputable def vR24_56 : Nat :=
  sevenBlock! R 4312 30 2 4 56 8 vR24_64

private theorem pR24_56 :
    Dense.pack ((R.drop 56).take 8) 4312 30 2 4 vR24_64 = vR24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_56 : Dense.pack (R.drop 56) 4312 30 2 4 0 = vR24_56 :=
  Dense.suffix (start := 56) (count := 8) qR24_64 pR24_56

private noncomputable def vR24_48 : Nat :=
  sevenBlock! R 4312 30 2 4 48 8 vR24_56

private theorem pR24_48 :
    Dense.pack ((R.drop 48).take 8) 4312 30 2 4 vR24_56 = vR24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_48 : Dense.pack (R.drop 48) 4312 30 2 4 0 = vR24_48 :=
  Dense.suffix (start := 48) (count := 8) qR24_56 pR24_48

private noncomputable def vR24_40 : Nat :=
  sevenBlock! R 4312 30 2 4 40 8 vR24_48

private theorem pR24_40 :
    Dense.pack ((R.drop 40).take 8) 4312 30 2 4 vR24_48 = vR24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_40 : Dense.pack (R.drop 40) 4312 30 2 4 0 = vR24_40 :=
  Dense.suffix (start := 40) (count := 8) qR24_48 pR24_40

private noncomputable def vR24_32 : Nat :=
  sevenBlock! R 4312 30 2 4 32 8 vR24_40

private theorem pR24_32 :
    Dense.pack ((R.drop 32).take 8) 4312 30 2 4 vR24_40 = vR24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_32 : Dense.pack (R.drop 32) 4312 30 2 4 0 = vR24_32 :=
  Dense.suffix (start := 32) (count := 8) qR24_40 pR24_32

private noncomputable def vR24_24 : Nat :=
  sevenBlock! R 4312 30 2 4 24 8 vR24_32

private theorem pR24_24 :
    Dense.pack ((R.drop 24).take 8) 4312 30 2 4 vR24_32 = vR24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_24 : Dense.pack (R.drop 24) 4312 30 2 4 0 = vR24_24 :=
  Dense.suffix (start := 24) (count := 8) qR24_32 pR24_24

private noncomputable def vR24_16 : Nat :=
  sevenBlock! R 4312 30 2 4 16 8 vR24_24

private theorem pR24_16 :
    Dense.pack ((R.drop 16).take 8) 4312 30 2 4 vR24_24 = vR24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_16 : Dense.pack (R.drop 16) 4312 30 2 4 0 = vR24_16 :=
  Dense.suffix (start := 16) (count := 8) qR24_24 pR24_16

private noncomputable def vR24_8 : Nat :=
  sevenBlock! R 4312 30 2 4 8 8 vR24_16

private theorem pR24_8 :
    Dense.pack ((R.drop 8).take 8) 4312 30 2 4 vR24_16 = vR24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_8 : Dense.pack (R.drop 8) 4312 30 2 4 0 = vR24_8 :=
  Dense.suffix (start := 8) (count := 8) qR24_16 pR24_8

private theorem pR24_0 : Dense.pack (R.take 8) 4312 30 2 4 vR24_8 = vL24_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_0 : Dense.pack R 4312 30 2 4 0 = vL24_0 :=
  Dense.first (count := 8) qR24_8 pR24_0

theorem joinedA24 : Dense.widePack L 4312 30 2 4 0 = Dense.widePack R 4312 30 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL24_0.trans qR24_0.symm

private noncomputable def vL25_168 : Nat :=
  sevenBlock! L 4312 23 2 5 168 5 0

private theorem qL25_168 : Dense.pack (L.drop 168) 4312 23 2 5 0 = vL25_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL25_160 : Nat :=
  sevenBlock! L 4312 23 2 5 160 8 vL25_168

private theorem pL25_160 :
    Dense.pack ((L.drop 160).take 8) 4312 23 2 5 vL25_168 = vL25_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_160 : Dense.pack (L.drop 160) 4312 23 2 5 0 = vL25_160 :=
  Dense.suffix (start := 160) (count := 8) qL25_168 pL25_160

private noncomputable def vL25_152 : Nat :=
  sevenBlock! L 4312 23 2 5 152 8 vL25_160

private theorem pL25_152 :
    Dense.pack ((L.drop 152).take 8) 4312 23 2 5 vL25_160 = vL25_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_152 : Dense.pack (L.drop 152) 4312 23 2 5 0 = vL25_152 :=
  Dense.suffix (start := 152) (count := 8) qL25_160 pL25_152

private noncomputable def vL25_144 : Nat :=
  sevenBlock! L 4312 23 2 5 144 8 vL25_152

private theorem pL25_144 :
    Dense.pack ((L.drop 144).take 8) 4312 23 2 5 vL25_152 = vL25_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_144 : Dense.pack (L.drop 144) 4312 23 2 5 0 = vL25_144 :=
  Dense.suffix (start := 144) (count := 8) qL25_152 pL25_144

private noncomputable def vL25_136 : Nat :=
  sevenBlock! L 4312 23 2 5 136 8 vL25_144

private theorem pL25_136 :
    Dense.pack ((L.drop 136).take 8) 4312 23 2 5 vL25_144 = vL25_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_136 : Dense.pack (L.drop 136) 4312 23 2 5 0 = vL25_136 :=
  Dense.suffix (start := 136) (count := 8) qL25_144 pL25_136

private noncomputable def vL25_128 : Nat :=
  sevenBlock! L 4312 23 2 5 128 8 vL25_136

private theorem pL25_128 :
    Dense.pack ((L.drop 128).take 8) 4312 23 2 5 vL25_136 = vL25_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_128 : Dense.pack (L.drop 128) 4312 23 2 5 0 = vL25_128 :=
  Dense.suffix (start := 128) (count := 8) qL25_136 pL25_128

private noncomputable def vL25_120 : Nat :=
  sevenBlock! L 4312 23 2 5 120 8 vL25_128

private theorem pL25_120 :
    Dense.pack ((L.drop 120).take 8) 4312 23 2 5 vL25_128 = vL25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_120 : Dense.pack (L.drop 120) 4312 23 2 5 0 = vL25_120 :=
  Dense.suffix (start := 120) (count := 8) qL25_128 pL25_120

private noncomputable def vL25_112 : Nat :=
  sevenBlock! L 4312 23 2 5 112 8 vL25_120

private theorem pL25_112 :
    Dense.pack ((L.drop 112).take 8) 4312 23 2 5 vL25_120 = vL25_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_112 : Dense.pack (L.drop 112) 4312 23 2 5 0 = vL25_112 :=
  Dense.suffix (start := 112) (count := 8) qL25_120 pL25_112

private noncomputable def vL25_104 : Nat :=
  sevenBlock! L 4312 23 2 5 104 8 vL25_112

private theorem pL25_104 :
    Dense.pack ((L.drop 104).take 8) 4312 23 2 5 vL25_112 = vL25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_104 : Dense.pack (L.drop 104) 4312 23 2 5 0 = vL25_104 :=
  Dense.suffix (start := 104) (count := 8) qL25_112 pL25_104

private noncomputable def vL25_96 : Nat :=
  sevenBlock! L 4312 23 2 5 96 8 vL25_104

private theorem pL25_96 :
    Dense.pack ((L.drop 96).take 8) 4312 23 2 5 vL25_104 = vL25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_96 : Dense.pack (L.drop 96) 4312 23 2 5 0 = vL25_96 :=
  Dense.suffix (start := 96) (count := 8) qL25_104 pL25_96

private noncomputable def vL25_88 : Nat :=
  sevenBlock! L 4312 23 2 5 88 8 vL25_96

private theorem pL25_88 :
    Dense.pack ((L.drop 88).take 8) 4312 23 2 5 vL25_96 = vL25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_88 : Dense.pack (L.drop 88) 4312 23 2 5 0 = vL25_88 :=
  Dense.suffix (start := 88) (count := 8) qL25_96 pL25_88

private noncomputable def vL25_80 : Nat :=
  sevenBlock! L 4312 23 2 5 80 8 vL25_88

private theorem pL25_80 :
    Dense.pack ((L.drop 80).take 8) 4312 23 2 5 vL25_88 = vL25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_80 : Dense.pack (L.drop 80) 4312 23 2 5 0 = vL25_80 :=
  Dense.suffix (start := 80) (count := 8) qL25_88 pL25_80

private noncomputable def vL25_72 : Nat :=
  sevenBlock! L 4312 23 2 5 72 8 vL25_80

private theorem pL25_72 :
    Dense.pack ((L.drop 72).take 8) 4312 23 2 5 vL25_80 = vL25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_72 : Dense.pack (L.drop 72) 4312 23 2 5 0 = vL25_72 :=
  Dense.suffix (start := 72) (count := 8) qL25_80 pL25_72

private noncomputable def vL25_64 : Nat :=
  sevenBlock! L 4312 23 2 5 64 8 vL25_72

private theorem pL25_64 :
    Dense.pack ((L.drop 64).take 8) 4312 23 2 5 vL25_72 = vL25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_64 : Dense.pack (L.drop 64) 4312 23 2 5 0 = vL25_64 :=
  Dense.suffix (start := 64) (count := 8) qL25_72 pL25_64

private noncomputable def vL25_56 : Nat :=
  sevenBlock! L 4312 23 2 5 56 8 vL25_64

private theorem pL25_56 :
    Dense.pack ((L.drop 56).take 8) 4312 23 2 5 vL25_64 = vL25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_56 : Dense.pack (L.drop 56) 4312 23 2 5 0 = vL25_56 :=
  Dense.suffix (start := 56) (count := 8) qL25_64 pL25_56

private noncomputable def vL25_48 : Nat :=
  sevenBlock! L 4312 23 2 5 48 8 vL25_56

private theorem pL25_48 :
    Dense.pack ((L.drop 48).take 8) 4312 23 2 5 vL25_56 = vL25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_48 : Dense.pack (L.drop 48) 4312 23 2 5 0 = vL25_48 :=
  Dense.suffix (start := 48) (count := 8) qL25_56 pL25_48

private noncomputable def vL25_40 : Nat :=
  sevenBlock! L 4312 23 2 5 40 8 vL25_48

private theorem pL25_40 :
    Dense.pack ((L.drop 40).take 8) 4312 23 2 5 vL25_48 = vL25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_40 : Dense.pack (L.drop 40) 4312 23 2 5 0 = vL25_40 :=
  Dense.suffix (start := 40) (count := 8) qL25_48 pL25_40

private noncomputable def vL25_32 : Nat :=
  sevenBlock! L 4312 23 2 5 32 8 vL25_40

private theorem pL25_32 :
    Dense.pack ((L.drop 32).take 8) 4312 23 2 5 vL25_40 = vL25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_32 : Dense.pack (L.drop 32) 4312 23 2 5 0 = vL25_32 :=
  Dense.suffix (start := 32) (count := 8) qL25_40 pL25_32

private noncomputable def vL25_24 : Nat :=
  sevenBlock! L 4312 23 2 5 24 8 vL25_32

private theorem pL25_24 :
    Dense.pack ((L.drop 24).take 8) 4312 23 2 5 vL25_32 = vL25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_24 : Dense.pack (L.drop 24) 4312 23 2 5 0 = vL25_24 :=
  Dense.suffix (start := 24) (count := 8) qL25_32 pL25_24

private noncomputable def vL25_16 : Nat :=
  sevenBlock! L 4312 23 2 5 16 8 vL25_24

private theorem pL25_16 :
    Dense.pack ((L.drop 16).take 8) 4312 23 2 5 vL25_24 = vL25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_16 : Dense.pack (L.drop 16) 4312 23 2 5 0 = vL25_16 :=
  Dense.suffix (start := 16) (count := 8) qL25_24 pL25_16

private noncomputable def vL25_8 : Nat :=
  sevenBlock! L 4312 23 2 5 8 8 vL25_16

private theorem pL25_8 :
    Dense.pack ((L.drop 8).take 8) 4312 23 2 5 vL25_16 = vL25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_8 : Dense.pack (L.drop 8) 4312 23 2 5 0 = vL25_8 :=
  Dense.suffix (start := 8) (count := 8) qL25_16 pL25_8

private noncomputable def vL25_0 : Nat :=
  sevenBlock! L 4312 23 2 5 0 8 vL25_8

private theorem pL25_0 : Dense.pack (L.take 8) 4312 23 2 5 vL25_8 = vL25_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_0 : Dense.pack L 4312 23 2 5 0 = vL25_0 :=
  Dense.first (count := 8) qL25_8 pL25_0

private noncomputable def vR25_168 : Nat :=
  sevenBlock! R 4312 23 2 5 168 5 0

private theorem qR25_168 : Dense.pack (R.drop 168) 4312 23 2 5 0 = vR25_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR25_160 : Nat :=
  sevenBlock! R 4312 23 2 5 160 8 vR25_168

private theorem pR25_160 :
    Dense.pack ((R.drop 160).take 8) 4312 23 2 5 vR25_168 = vR25_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_160 : Dense.pack (R.drop 160) 4312 23 2 5 0 = vR25_160 :=
  Dense.suffix (start := 160) (count := 8) qR25_168 pR25_160

private noncomputable def vR25_152 : Nat :=
  sevenBlock! R 4312 23 2 5 152 8 vR25_160

private theorem pR25_152 :
    Dense.pack ((R.drop 152).take 8) 4312 23 2 5 vR25_160 = vR25_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_152 : Dense.pack (R.drop 152) 4312 23 2 5 0 = vR25_152 :=
  Dense.suffix (start := 152) (count := 8) qR25_160 pR25_152

private noncomputable def vR25_144 : Nat :=
  sevenBlock! R 4312 23 2 5 144 8 vR25_152

private theorem pR25_144 :
    Dense.pack ((R.drop 144).take 8) 4312 23 2 5 vR25_152 = vR25_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_144 : Dense.pack (R.drop 144) 4312 23 2 5 0 = vR25_144 :=
  Dense.suffix (start := 144) (count := 8) qR25_152 pR25_144

private noncomputable def vR25_136 : Nat :=
  sevenBlock! R 4312 23 2 5 136 8 vR25_144

private theorem pR25_136 :
    Dense.pack ((R.drop 136).take 8) 4312 23 2 5 vR25_144 = vR25_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_136 : Dense.pack (R.drop 136) 4312 23 2 5 0 = vR25_136 :=
  Dense.suffix (start := 136) (count := 8) qR25_144 pR25_136

private noncomputable def vR25_128 : Nat :=
  sevenBlock! R 4312 23 2 5 128 8 vR25_136

private theorem pR25_128 :
    Dense.pack ((R.drop 128).take 8) 4312 23 2 5 vR25_136 = vR25_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_128 : Dense.pack (R.drop 128) 4312 23 2 5 0 = vR25_128 :=
  Dense.suffix (start := 128) (count := 8) qR25_136 pR25_128

private noncomputable def vR25_120 : Nat :=
  sevenBlock! R 4312 23 2 5 120 8 vR25_128

private theorem pR25_120 :
    Dense.pack ((R.drop 120).take 8) 4312 23 2 5 vR25_128 = vR25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_120 : Dense.pack (R.drop 120) 4312 23 2 5 0 = vR25_120 :=
  Dense.suffix (start := 120) (count := 8) qR25_128 pR25_120

private noncomputable def vR25_112 : Nat :=
  sevenBlock! R 4312 23 2 5 112 8 vR25_120

private theorem pR25_112 :
    Dense.pack ((R.drop 112).take 8) 4312 23 2 5 vR25_120 = vR25_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_112 : Dense.pack (R.drop 112) 4312 23 2 5 0 = vR25_112 :=
  Dense.suffix (start := 112) (count := 8) qR25_120 pR25_112

private noncomputable def vR25_104 : Nat :=
  sevenBlock! R 4312 23 2 5 104 8 vR25_112

private theorem pR25_104 :
    Dense.pack ((R.drop 104).take 8) 4312 23 2 5 vR25_112 = vR25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_104 : Dense.pack (R.drop 104) 4312 23 2 5 0 = vR25_104 :=
  Dense.suffix (start := 104) (count := 8) qR25_112 pR25_104

private noncomputable def vR25_96 : Nat :=
  sevenBlock! R 4312 23 2 5 96 8 vR25_104

private theorem pR25_96 :
    Dense.pack ((R.drop 96).take 8) 4312 23 2 5 vR25_104 = vR25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_96 : Dense.pack (R.drop 96) 4312 23 2 5 0 = vR25_96 :=
  Dense.suffix (start := 96) (count := 8) qR25_104 pR25_96

private noncomputable def vR25_88 : Nat :=
  sevenBlock! R 4312 23 2 5 88 8 vR25_96

private theorem pR25_88 :
    Dense.pack ((R.drop 88).take 8) 4312 23 2 5 vR25_96 = vR25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_88 : Dense.pack (R.drop 88) 4312 23 2 5 0 = vR25_88 :=
  Dense.suffix (start := 88) (count := 8) qR25_96 pR25_88

private noncomputable def vR25_80 : Nat :=
  sevenBlock! R 4312 23 2 5 80 8 vR25_88

private theorem pR25_80 :
    Dense.pack ((R.drop 80).take 8) 4312 23 2 5 vR25_88 = vR25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_80 : Dense.pack (R.drop 80) 4312 23 2 5 0 = vR25_80 :=
  Dense.suffix (start := 80) (count := 8) qR25_88 pR25_80

private noncomputable def vR25_72 : Nat :=
  sevenBlock! R 4312 23 2 5 72 8 vR25_80

private theorem pR25_72 :
    Dense.pack ((R.drop 72).take 8) 4312 23 2 5 vR25_80 = vR25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_72 : Dense.pack (R.drop 72) 4312 23 2 5 0 = vR25_72 :=
  Dense.suffix (start := 72) (count := 8) qR25_80 pR25_72

private noncomputable def vR25_64 : Nat :=
  sevenBlock! R 4312 23 2 5 64 8 vR25_72

private theorem pR25_64 :
    Dense.pack ((R.drop 64).take 8) 4312 23 2 5 vR25_72 = vR25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_64 : Dense.pack (R.drop 64) 4312 23 2 5 0 = vR25_64 :=
  Dense.suffix (start := 64) (count := 8) qR25_72 pR25_64

private noncomputable def vR25_56 : Nat :=
  sevenBlock! R 4312 23 2 5 56 8 vR25_64

private theorem pR25_56 :
    Dense.pack ((R.drop 56).take 8) 4312 23 2 5 vR25_64 = vR25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_56 : Dense.pack (R.drop 56) 4312 23 2 5 0 = vR25_56 :=
  Dense.suffix (start := 56) (count := 8) qR25_64 pR25_56

private noncomputable def vR25_48 : Nat :=
  sevenBlock! R 4312 23 2 5 48 8 vR25_56

private theorem pR25_48 :
    Dense.pack ((R.drop 48).take 8) 4312 23 2 5 vR25_56 = vR25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_48 : Dense.pack (R.drop 48) 4312 23 2 5 0 = vR25_48 :=
  Dense.suffix (start := 48) (count := 8) qR25_56 pR25_48

private noncomputable def vR25_40 : Nat :=
  sevenBlock! R 4312 23 2 5 40 8 vR25_48

private theorem pR25_40 :
    Dense.pack ((R.drop 40).take 8) 4312 23 2 5 vR25_48 = vR25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_40 : Dense.pack (R.drop 40) 4312 23 2 5 0 = vR25_40 :=
  Dense.suffix (start := 40) (count := 8) qR25_48 pR25_40

private noncomputable def vR25_32 : Nat :=
  sevenBlock! R 4312 23 2 5 32 8 vR25_40

private theorem pR25_32 :
    Dense.pack ((R.drop 32).take 8) 4312 23 2 5 vR25_40 = vR25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_32 : Dense.pack (R.drop 32) 4312 23 2 5 0 = vR25_32 :=
  Dense.suffix (start := 32) (count := 8) qR25_40 pR25_32

private noncomputable def vR25_24 : Nat :=
  sevenBlock! R 4312 23 2 5 24 8 vR25_32

private theorem pR25_24 :
    Dense.pack ((R.drop 24).take 8) 4312 23 2 5 vR25_32 = vR25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_24 : Dense.pack (R.drop 24) 4312 23 2 5 0 = vR25_24 :=
  Dense.suffix (start := 24) (count := 8) qR25_32 pR25_24

private noncomputable def vR25_16 : Nat :=
  sevenBlock! R 4312 23 2 5 16 8 vR25_24

private theorem pR25_16 :
    Dense.pack ((R.drop 16).take 8) 4312 23 2 5 vR25_24 = vR25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_16 : Dense.pack (R.drop 16) 4312 23 2 5 0 = vR25_16 :=
  Dense.suffix (start := 16) (count := 8) qR25_24 pR25_16

private noncomputable def vR25_8 : Nat :=
  sevenBlock! R 4312 23 2 5 8 8 vR25_16

private theorem pR25_8 :
    Dense.pack ((R.drop 8).take 8) 4312 23 2 5 vR25_16 = vR25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_8 : Dense.pack (R.drop 8) 4312 23 2 5 0 = vR25_8 :=
  Dense.suffix (start := 8) (count := 8) qR25_16 pR25_8

private theorem pR25_0 : Dense.pack (R.take 8) 4312 23 2 5 vR25_8 = vL25_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_0 : Dense.pack R 4312 23 2 5 0 = vL25_0 :=
  Dense.first (count := 8) qR25_8 pR25_0

theorem joinedA25 : Dense.widePack L 4312 23 2 5 0 = Dense.widePack R 4312 23 2 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL25_0.trans qR25_0.symm

end Erdos699.Peaks.Eight.P3150Case172
