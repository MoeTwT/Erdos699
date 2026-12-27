module

public import Erdos699.EightPoly3150AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 5
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL50_168 : Nat :=
  sevenBlock! L 4312 7 5 0 168 5 0

private theorem qL50_168 : Dense.pack (L.drop 168) 4312 7 5 0 0 = vL50_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL50_160 : Nat :=
  sevenBlock! L 4312 7 5 0 160 8 vL50_168

private theorem pL50_160 :
    Dense.pack ((L.drop 160).take 8) 4312 7 5 0 vL50_168 = vL50_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_160 : Dense.pack (L.drop 160) 4312 7 5 0 0 = vL50_160 :=
  Dense.suffix (start := 160) (count := 8) qL50_168 pL50_160

private noncomputable def vL50_152 : Nat :=
  sevenBlock! L 4312 7 5 0 152 8 vL50_160

private theorem pL50_152 :
    Dense.pack ((L.drop 152).take 8) 4312 7 5 0 vL50_160 = vL50_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_152 : Dense.pack (L.drop 152) 4312 7 5 0 0 = vL50_152 :=
  Dense.suffix (start := 152) (count := 8) qL50_160 pL50_152

private noncomputable def vL50_144 : Nat :=
  sevenBlock! L 4312 7 5 0 144 8 vL50_152

private theorem pL50_144 :
    Dense.pack ((L.drop 144).take 8) 4312 7 5 0 vL50_152 = vL50_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_144 : Dense.pack (L.drop 144) 4312 7 5 0 0 = vL50_144 :=
  Dense.suffix (start := 144) (count := 8) qL50_152 pL50_144

private noncomputable def vL50_136 : Nat :=
  sevenBlock! L 4312 7 5 0 136 8 vL50_144

private theorem pL50_136 :
    Dense.pack ((L.drop 136).take 8) 4312 7 5 0 vL50_144 = vL50_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_136 : Dense.pack (L.drop 136) 4312 7 5 0 0 = vL50_136 :=
  Dense.suffix (start := 136) (count := 8) qL50_144 pL50_136

private noncomputable def vL50_128 : Nat :=
  sevenBlock! L 4312 7 5 0 128 8 vL50_136

private theorem pL50_128 :
    Dense.pack ((L.drop 128).take 8) 4312 7 5 0 vL50_136 = vL50_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_128 : Dense.pack (L.drop 128) 4312 7 5 0 0 = vL50_128 :=
  Dense.suffix (start := 128) (count := 8) qL50_136 pL50_128

private noncomputable def vL50_120 : Nat :=
  sevenBlock! L 4312 7 5 0 120 8 vL50_128

private theorem pL50_120 :
    Dense.pack ((L.drop 120).take 8) 4312 7 5 0 vL50_128 = vL50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_120 : Dense.pack (L.drop 120) 4312 7 5 0 0 = vL50_120 :=
  Dense.suffix (start := 120) (count := 8) qL50_128 pL50_120

private noncomputable def vL50_112 : Nat :=
  sevenBlock! L 4312 7 5 0 112 8 vL50_120

private theorem pL50_112 :
    Dense.pack ((L.drop 112).take 8) 4312 7 5 0 vL50_120 = vL50_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_112 : Dense.pack (L.drop 112) 4312 7 5 0 0 = vL50_112 :=
  Dense.suffix (start := 112) (count := 8) qL50_120 pL50_112

private noncomputable def vL50_104 : Nat :=
  sevenBlock! L 4312 7 5 0 104 8 vL50_112

private theorem pL50_104 :
    Dense.pack ((L.drop 104).take 8) 4312 7 5 0 vL50_112 = vL50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_104 : Dense.pack (L.drop 104) 4312 7 5 0 0 = vL50_104 :=
  Dense.suffix (start := 104) (count := 8) qL50_112 pL50_104

private noncomputable def vL50_96 : Nat :=
  sevenBlock! L 4312 7 5 0 96 8 vL50_104

private theorem pL50_96 :
    Dense.pack ((L.drop 96).take 8) 4312 7 5 0 vL50_104 = vL50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_96 : Dense.pack (L.drop 96) 4312 7 5 0 0 = vL50_96 :=
  Dense.suffix (start := 96) (count := 8) qL50_104 pL50_96

private noncomputable def vL50_88 : Nat :=
  sevenBlock! L 4312 7 5 0 88 8 vL50_96

private theorem pL50_88 :
    Dense.pack ((L.drop 88).take 8) 4312 7 5 0 vL50_96 = vL50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_88 : Dense.pack (L.drop 88) 4312 7 5 0 0 = vL50_88 :=
  Dense.suffix (start := 88) (count := 8) qL50_96 pL50_88

private noncomputable def vL50_80 : Nat :=
  sevenBlock! L 4312 7 5 0 80 8 vL50_88

private theorem pL50_80 :
    Dense.pack ((L.drop 80).take 8) 4312 7 5 0 vL50_88 = vL50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_80 : Dense.pack (L.drop 80) 4312 7 5 0 0 = vL50_80 :=
  Dense.suffix (start := 80) (count := 8) qL50_88 pL50_80

private noncomputable def vL50_72 : Nat :=
  sevenBlock! L 4312 7 5 0 72 8 vL50_80

private theorem pL50_72 :
    Dense.pack ((L.drop 72).take 8) 4312 7 5 0 vL50_80 = vL50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_72 : Dense.pack (L.drop 72) 4312 7 5 0 0 = vL50_72 :=
  Dense.suffix (start := 72) (count := 8) qL50_80 pL50_72

private noncomputable def vL50_64 : Nat :=
  sevenBlock! L 4312 7 5 0 64 8 vL50_72

private theorem pL50_64 :
    Dense.pack ((L.drop 64).take 8) 4312 7 5 0 vL50_72 = vL50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_64 : Dense.pack (L.drop 64) 4312 7 5 0 0 = vL50_64 :=
  Dense.suffix (start := 64) (count := 8) qL50_72 pL50_64

private noncomputable def vL50_56 : Nat :=
  sevenBlock! L 4312 7 5 0 56 8 vL50_64

private theorem pL50_56 :
    Dense.pack ((L.drop 56).take 8) 4312 7 5 0 vL50_64 = vL50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_56 : Dense.pack (L.drop 56) 4312 7 5 0 0 = vL50_56 :=
  Dense.suffix (start := 56) (count := 8) qL50_64 pL50_56

private noncomputable def vL50_48 : Nat :=
  sevenBlock! L 4312 7 5 0 48 8 vL50_56

private theorem pL50_48 :
    Dense.pack ((L.drop 48).take 8) 4312 7 5 0 vL50_56 = vL50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_48 : Dense.pack (L.drop 48) 4312 7 5 0 0 = vL50_48 :=
  Dense.suffix (start := 48) (count := 8) qL50_56 pL50_48

private noncomputable def vL50_40 : Nat :=
  sevenBlock! L 4312 7 5 0 40 8 vL50_48

private theorem pL50_40 :
    Dense.pack ((L.drop 40).take 8) 4312 7 5 0 vL50_48 = vL50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_40 : Dense.pack (L.drop 40) 4312 7 5 0 0 = vL50_40 :=
  Dense.suffix (start := 40) (count := 8) qL50_48 pL50_40

private noncomputable def vL50_32 : Nat :=
  sevenBlock! L 4312 7 5 0 32 8 vL50_40

private theorem pL50_32 :
    Dense.pack ((L.drop 32).take 8) 4312 7 5 0 vL50_40 = vL50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_32 : Dense.pack (L.drop 32) 4312 7 5 0 0 = vL50_32 :=
  Dense.suffix (start := 32) (count := 8) qL50_40 pL50_32

private noncomputable def vL50_24 : Nat :=
  sevenBlock! L 4312 7 5 0 24 8 vL50_32

private theorem pL50_24 :
    Dense.pack ((L.drop 24).take 8) 4312 7 5 0 vL50_32 = vL50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_24 : Dense.pack (L.drop 24) 4312 7 5 0 0 = vL50_24 :=
  Dense.suffix (start := 24) (count := 8) qL50_32 pL50_24

private noncomputable def vL50_16 : Nat :=
  sevenBlock! L 4312 7 5 0 16 8 vL50_24

private theorem pL50_16 :
    Dense.pack ((L.drop 16).take 8) 4312 7 5 0 vL50_24 = vL50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_16 : Dense.pack (L.drop 16) 4312 7 5 0 0 = vL50_16 :=
  Dense.suffix (start := 16) (count := 8) qL50_24 pL50_16

private noncomputable def vL50_8 : Nat :=
  sevenBlock! L 4312 7 5 0 8 8 vL50_16

private theorem pL50_8 :
    Dense.pack ((L.drop 8).take 8) 4312 7 5 0 vL50_16 = vL50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_8 : Dense.pack (L.drop 8) 4312 7 5 0 0 = vL50_8 :=
  Dense.suffix (start := 8) (count := 8) qL50_16 pL50_8

private noncomputable def vL50_0 : Nat :=
  sevenBlock! L 4312 7 5 0 0 8 vL50_8

private theorem pL50_0 : Dense.pack (L.take 8) 4312 7 5 0 vL50_8 = vL50_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_0 : Dense.pack L 4312 7 5 0 0 = vL50_0 :=
  Dense.first (count := 8) qL50_8 pL50_0

private noncomputable def vR50_168 : Nat :=
  sevenBlock! R 4312 7 5 0 168 5 0

private theorem qR50_168 : Dense.pack (R.drop 168) 4312 7 5 0 0 = vR50_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR50_160 : Nat :=
  sevenBlock! R 4312 7 5 0 160 8 vR50_168

private theorem pR50_160 :
    Dense.pack ((R.drop 160).take 8) 4312 7 5 0 vR50_168 = vR50_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_160 : Dense.pack (R.drop 160) 4312 7 5 0 0 = vR50_160 :=
  Dense.suffix (start := 160) (count := 8) qR50_168 pR50_160

private noncomputable def vR50_152 : Nat :=
  sevenBlock! R 4312 7 5 0 152 8 vR50_160

private theorem pR50_152 :
    Dense.pack ((R.drop 152).take 8) 4312 7 5 0 vR50_160 = vR50_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_152 : Dense.pack (R.drop 152) 4312 7 5 0 0 = vR50_152 :=
  Dense.suffix (start := 152) (count := 8) qR50_160 pR50_152

private noncomputable def vR50_144 : Nat :=
  sevenBlock! R 4312 7 5 0 144 8 vR50_152

private theorem pR50_144 :
    Dense.pack ((R.drop 144).take 8) 4312 7 5 0 vR50_152 = vR50_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_144 : Dense.pack (R.drop 144) 4312 7 5 0 0 = vR50_144 :=
  Dense.suffix (start := 144) (count := 8) qR50_152 pR50_144

private noncomputable def vR50_136 : Nat :=
  sevenBlock! R 4312 7 5 0 136 8 vR50_144

private theorem pR50_136 :
    Dense.pack ((R.drop 136).take 8) 4312 7 5 0 vR50_144 = vR50_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_136 : Dense.pack (R.drop 136) 4312 7 5 0 0 = vR50_136 :=
  Dense.suffix (start := 136) (count := 8) qR50_144 pR50_136

private noncomputable def vR50_128 : Nat :=
  sevenBlock! R 4312 7 5 0 128 8 vR50_136

private theorem pR50_128 :
    Dense.pack ((R.drop 128).take 8) 4312 7 5 0 vR50_136 = vR50_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_128 : Dense.pack (R.drop 128) 4312 7 5 0 0 = vR50_128 :=
  Dense.suffix (start := 128) (count := 8) qR50_136 pR50_128

private noncomputable def vR50_120 : Nat :=
  sevenBlock! R 4312 7 5 0 120 8 vR50_128

private theorem pR50_120 :
    Dense.pack ((R.drop 120).take 8) 4312 7 5 0 vR50_128 = vR50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_120 : Dense.pack (R.drop 120) 4312 7 5 0 0 = vR50_120 :=
  Dense.suffix (start := 120) (count := 8) qR50_128 pR50_120

private noncomputable def vR50_112 : Nat :=
  sevenBlock! R 4312 7 5 0 112 8 vR50_120

private theorem pR50_112 :
    Dense.pack ((R.drop 112).take 8) 4312 7 5 0 vR50_120 = vR50_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_112 : Dense.pack (R.drop 112) 4312 7 5 0 0 = vR50_112 :=
  Dense.suffix (start := 112) (count := 8) qR50_120 pR50_112

private noncomputable def vR50_104 : Nat :=
  sevenBlock! R 4312 7 5 0 104 8 vR50_112

private theorem pR50_104 :
    Dense.pack ((R.drop 104).take 8) 4312 7 5 0 vR50_112 = vR50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_104 : Dense.pack (R.drop 104) 4312 7 5 0 0 = vR50_104 :=
  Dense.suffix (start := 104) (count := 8) qR50_112 pR50_104

private noncomputable def vR50_96 : Nat :=
  sevenBlock! R 4312 7 5 0 96 8 vR50_104

private theorem pR50_96 :
    Dense.pack ((R.drop 96).take 8) 4312 7 5 0 vR50_104 = vR50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_96 : Dense.pack (R.drop 96) 4312 7 5 0 0 = vR50_96 :=
  Dense.suffix (start := 96) (count := 8) qR50_104 pR50_96

private noncomputable def vR50_88 : Nat :=
  sevenBlock! R 4312 7 5 0 88 8 vR50_96

private theorem pR50_88 :
    Dense.pack ((R.drop 88).take 8) 4312 7 5 0 vR50_96 = vR50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_88 : Dense.pack (R.drop 88) 4312 7 5 0 0 = vR50_88 :=
  Dense.suffix (start := 88) (count := 8) qR50_96 pR50_88

private noncomputable def vR50_80 : Nat :=
  sevenBlock! R 4312 7 5 0 80 8 vR50_88

private theorem pR50_80 :
    Dense.pack ((R.drop 80).take 8) 4312 7 5 0 vR50_88 = vR50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_80 : Dense.pack (R.drop 80) 4312 7 5 0 0 = vR50_80 :=
  Dense.suffix (start := 80) (count := 8) qR50_88 pR50_80

private noncomputable def vR50_72 : Nat :=
  sevenBlock! R 4312 7 5 0 72 8 vR50_80

private theorem pR50_72 :
    Dense.pack ((R.drop 72).take 8) 4312 7 5 0 vR50_80 = vR50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_72 : Dense.pack (R.drop 72) 4312 7 5 0 0 = vR50_72 :=
  Dense.suffix (start := 72) (count := 8) qR50_80 pR50_72

private noncomputable def vR50_64 : Nat :=
  sevenBlock! R 4312 7 5 0 64 8 vR50_72

private theorem pR50_64 :
    Dense.pack ((R.drop 64).take 8) 4312 7 5 0 vR50_72 = vR50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_64 : Dense.pack (R.drop 64) 4312 7 5 0 0 = vR50_64 :=
  Dense.suffix (start := 64) (count := 8) qR50_72 pR50_64

private noncomputable def vR50_56 : Nat :=
  sevenBlock! R 4312 7 5 0 56 8 vR50_64

private theorem pR50_56 :
    Dense.pack ((R.drop 56).take 8) 4312 7 5 0 vR50_64 = vR50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_56 : Dense.pack (R.drop 56) 4312 7 5 0 0 = vR50_56 :=
  Dense.suffix (start := 56) (count := 8) qR50_64 pR50_56

private noncomputable def vR50_48 : Nat :=
  sevenBlock! R 4312 7 5 0 48 8 vR50_56

private theorem pR50_48 :
    Dense.pack ((R.drop 48).take 8) 4312 7 5 0 vR50_56 = vR50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_48 : Dense.pack (R.drop 48) 4312 7 5 0 0 = vR50_48 :=
  Dense.suffix (start := 48) (count := 8) qR50_56 pR50_48

private noncomputable def vR50_40 : Nat :=
  sevenBlock! R 4312 7 5 0 40 8 vR50_48

private theorem pR50_40 :
    Dense.pack ((R.drop 40).take 8) 4312 7 5 0 vR50_48 = vR50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_40 : Dense.pack (R.drop 40) 4312 7 5 0 0 = vR50_40 :=
  Dense.suffix (start := 40) (count := 8) qR50_48 pR50_40

private noncomputable def vR50_32 : Nat :=
  sevenBlock! R 4312 7 5 0 32 8 vR50_40

private theorem pR50_32 :
    Dense.pack ((R.drop 32).take 8) 4312 7 5 0 vR50_40 = vR50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_32 : Dense.pack (R.drop 32) 4312 7 5 0 0 = vR50_32 :=
  Dense.suffix (start := 32) (count := 8) qR50_40 pR50_32

private noncomputable def vR50_24 : Nat :=
  sevenBlock! R 4312 7 5 0 24 8 vR50_32

private theorem pR50_24 :
    Dense.pack ((R.drop 24).take 8) 4312 7 5 0 vR50_32 = vR50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_24 : Dense.pack (R.drop 24) 4312 7 5 0 0 = vR50_24 :=
  Dense.suffix (start := 24) (count := 8) qR50_32 pR50_24

private noncomputable def vR50_16 : Nat :=
  sevenBlock! R 4312 7 5 0 16 8 vR50_24

private theorem pR50_16 :
    Dense.pack ((R.drop 16).take 8) 4312 7 5 0 vR50_24 = vR50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_16 : Dense.pack (R.drop 16) 4312 7 5 0 0 = vR50_16 :=
  Dense.suffix (start := 16) (count := 8) qR50_24 pR50_16

private noncomputable def vR50_8 : Nat :=
  sevenBlock! R 4312 7 5 0 8 8 vR50_16

private theorem pR50_8 :
    Dense.pack ((R.drop 8).take 8) 4312 7 5 0 vR50_16 = vR50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_8 : Dense.pack (R.drop 8) 4312 7 5 0 0 = vR50_8 :=
  Dense.suffix (start := 8) (count := 8) qR50_16 pR50_8

private theorem pR50_0 : Dense.pack (R.take 8) 4312 7 5 0 vR50_8 = vL50_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_0 : Dense.pack R 4312 7 5 0 0 = vL50_0 :=
  Dense.first (count := 8) qR50_8 pR50_0

theorem joinedA50 : Dense.widePack L 4312 7 5 0 0 = Dense.widePack R 4312 7 5 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL50_0.trans qR50_0.symm

private noncomputable def vL51_168 : Nat :=
  sevenBlock! L 4312 20 5 1 168 5 0

private theorem qL51_168 : Dense.pack (L.drop 168) 4312 20 5 1 0 = vL51_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL51_160 : Nat :=
  sevenBlock! L 4312 20 5 1 160 8 vL51_168

private theorem pL51_160 :
    Dense.pack ((L.drop 160).take 8) 4312 20 5 1 vL51_168 = vL51_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_160 : Dense.pack (L.drop 160) 4312 20 5 1 0 = vL51_160 :=
  Dense.suffix (start := 160) (count := 8) qL51_168 pL51_160

private noncomputable def vL51_152 : Nat :=
  sevenBlock! L 4312 20 5 1 152 8 vL51_160

private theorem pL51_152 :
    Dense.pack ((L.drop 152).take 8) 4312 20 5 1 vL51_160 = vL51_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_152 : Dense.pack (L.drop 152) 4312 20 5 1 0 = vL51_152 :=
  Dense.suffix (start := 152) (count := 8) qL51_160 pL51_152

private noncomputable def vL51_144 : Nat :=
  sevenBlock! L 4312 20 5 1 144 8 vL51_152

private theorem pL51_144 :
    Dense.pack ((L.drop 144).take 8) 4312 20 5 1 vL51_152 = vL51_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_144 : Dense.pack (L.drop 144) 4312 20 5 1 0 = vL51_144 :=
  Dense.suffix (start := 144) (count := 8) qL51_152 pL51_144

private noncomputable def vL51_136 : Nat :=
  sevenBlock! L 4312 20 5 1 136 8 vL51_144

private theorem pL51_136 :
    Dense.pack ((L.drop 136).take 8) 4312 20 5 1 vL51_144 = vL51_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_136 : Dense.pack (L.drop 136) 4312 20 5 1 0 = vL51_136 :=
  Dense.suffix (start := 136) (count := 8) qL51_144 pL51_136

private noncomputable def vL51_128 : Nat :=
  sevenBlock! L 4312 20 5 1 128 8 vL51_136

private theorem pL51_128 :
    Dense.pack ((L.drop 128).take 8) 4312 20 5 1 vL51_136 = vL51_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_128 : Dense.pack (L.drop 128) 4312 20 5 1 0 = vL51_128 :=
  Dense.suffix (start := 128) (count := 8) qL51_136 pL51_128

private noncomputable def vL51_120 : Nat :=
  sevenBlock! L 4312 20 5 1 120 8 vL51_128

private theorem pL51_120 :
    Dense.pack ((L.drop 120).take 8) 4312 20 5 1 vL51_128 = vL51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_120 : Dense.pack (L.drop 120) 4312 20 5 1 0 = vL51_120 :=
  Dense.suffix (start := 120) (count := 8) qL51_128 pL51_120

private noncomputable def vL51_112 : Nat :=
  sevenBlock! L 4312 20 5 1 112 8 vL51_120

private theorem pL51_112 :
    Dense.pack ((L.drop 112).take 8) 4312 20 5 1 vL51_120 = vL51_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_112 : Dense.pack (L.drop 112) 4312 20 5 1 0 = vL51_112 :=
  Dense.suffix (start := 112) (count := 8) qL51_120 pL51_112

private noncomputable def vL51_104 : Nat :=
  sevenBlock! L 4312 20 5 1 104 8 vL51_112

private theorem pL51_104 :
    Dense.pack ((L.drop 104).take 8) 4312 20 5 1 vL51_112 = vL51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_104 : Dense.pack (L.drop 104) 4312 20 5 1 0 = vL51_104 :=
  Dense.suffix (start := 104) (count := 8) qL51_112 pL51_104

private noncomputable def vL51_96 : Nat :=
  sevenBlock! L 4312 20 5 1 96 8 vL51_104

private theorem pL51_96 :
    Dense.pack ((L.drop 96).take 8) 4312 20 5 1 vL51_104 = vL51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_96 : Dense.pack (L.drop 96) 4312 20 5 1 0 = vL51_96 :=
  Dense.suffix (start := 96) (count := 8) qL51_104 pL51_96

private noncomputable def vL51_88 : Nat :=
  sevenBlock! L 4312 20 5 1 88 8 vL51_96

private theorem pL51_88 :
    Dense.pack ((L.drop 88).take 8) 4312 20 5 1 vL51_96 = vL51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_88 : Dense.pack (L.drop 88) 4312 20 5 1 0 = vL51_88 :=
  Dense.suffix (start := 88) (count := 8) qL51_96 pL51_88

private noncomputable def vL51_80 : Nat :=
  sevenBlock! L 4312 20 5 1 80 8 vL51_88

private theorem pL51_80 :
    Dense.pack ((L.drop 80).take 8) 4312 20 5 1 vL51_88 = vL51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_80 : Dense.pack (L.drop 80) 4312 20 5 1 0 = vL51_80 :=
  Dense.suffix (start := 80) (count := 8) qL51_88 pL51_80

private noncomputable def vL51_72 : Nat :=
  sevenBlock! L 4312 20 5 1 72 8 vL51_80

private theorem pL51_72 :
    Dense.pack ((L.drop 72).take 8) 4312 20 5 1 vL51_80 = vL51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_72 : Dense.pack (L.drop 72) 4312 20 5 1 0 = vL51_72 :=
  Dense.suffix (start := 72) (count := 8) qL51_80 pL51_72

private noncomputable def vL51_64 : Nat :=
  sevenBlock! L 4312 20 5 1 64 8 vL51_72

private theorem pL51_64 :
    Dense.pack ((L.drop 64).take 8) 4312 20 5 1 vL51_72 = vL51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_64 : Dense.pack (L.drop 64) 4312 20 5 1 0 = vL51_64 :=
  Dense.suffix (start := 64) (count := 8) qL51_72 pL51_64

private noncomputable def vL51_56 : Nat :=
  sevenBlock! L 4312 20 5 1 56 8 vL51_64

private theorem pL51_56 :
    Dense.pack ((L.drop 56).take 8) 4312 20 5 1 vL51_64 = vL51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_56 : Dense.pack (L.drop 56) 4312 20 5 1 0 = vL51_56 :=
  Dense.suffix (start := 56) (count := 8) qL51_64 pL51_56

private noncomputable def vL51_48 : Nat :=
  sevenBlock! L 4312 20 5 1 48 8 vL51_56

private theorem pL51_48 :
    Dense.pack ((L.drop 48).take 8) 4312 20 5 1 vL51_56 = vL51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_48 : Dense.pack (L.drop 48) 4312 20 5 1 0 = vL51_48 :=
  Dense.suffix (start := 48) (count := 8) qL51_56 pL51_48

private noncomputable def vL51_40 : Nat :=
  sevenBlock! L 4312 20 5 1 40 8 vL51_48

private theorem pL51_40 :
    Dense.pack ((L.drop 40).take 8) 4312 20 5 1 vL51_48 = vL51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_40 : Dense.pack (L.drop 40) 4312 20 5 1 0 = vL51_40 :=
  Dense.suffix (start := 40) (count := 8) qL51_48 pL51_40

private noncomputable def vL51_32 : Nat :=
  sevenBlock! L 4312 20 5 1 32 8 vL51_40

private theorem pL51_32 :
    Dense.pack ((L.drop 32).take 8) 4312 20 5 1 vL51_40 = vL51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_32 : Dense.pack (L.drop 32) 4312 20 5 1 0 = vL51_32 :=
  Dense.suffix (start := 32) (count := 8) qL51_40 pL51_32

private noncomputable def vL51_24 : Nat :=
  sevenBlock! L 4312 20 5 1 24 8 vL51_32

private theorem pL51_24 :
    Dense.pack ((L.drop 24).take 8) 4312 20 5 1 vL51_32 = vL51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_24 : Dense.pack (L.drop 24) 4312 20 5 1 0 = vL51_24 :=
  Dense.suffix (start := 24) (count := 8) qL51_32 pL51_24

private noncomputable def vL51_16 : Nat :=
  sevenBlock! L 4312 20 5 1 16 8 vL51_24

private theorem pL51_16 :
    Dense.pack ((L.drop 16).take 8) 4312 20 5 1 vL51_24 = vL51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_16 : Dense.pack (L.drop 16) 4312 20 5 1 0 = vL51_16 :=
  Dense.suffix (start := 16) (count := 8) qL51_24 pL51_16

private noncomputable def vL51_8 : Nat :=
  sevenBlock! L 4312 20 5 1 8 8 vL51_16

private theorem pL51_8 :
    Dense.pack ((L.drop 8).take 8) 4312 20 5 1 vL51_16 = vL51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_8 : Dense.pack (L.drop 8) 4312 20 5 1 0 = vL51_8 :=
  Dense.suffix (start := 8) (count := 8) qL51_16 pL51_8

private noncomputable def vL51_0 : Nat :=
  sevenBlock! L 4312 20 5 1 0 8 vL51_8

private theorem pL51_0 : Dense.pack (L.take 8) 4312 20 5 1 vL51_8 = vL51_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_0 : Dense.pack L 4312 20 5 1 0 = vL51_0 :=
  Dense.first (count := 8) qL51_8 pL51_0

private noncomputable def vR51_168 : Nat :=
  sevenBlock! R 4312 20 5 1 168 5 0

private theorem qR51_168 : Dense.pack (R.drop 168) 4312 20 5 1 0 = vR51_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR51_160 : Nat :=
  sevenBlock! R 4312 20 5 1 160 8 vR51_168

private theorem pR51_160 :
    Dense.pack ((R.drop 160).take 8) 4312 20 5 1 vR51_168 = vR51_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_160 : Dense.pack (R.drop 160) 4312 20 5 1 0 = vR51_160 :=
  Dense.suffix (start := 160) (count := 8) qR51_168 pR51_160

private noncomputable def vR51_152 : Nat :=
  sevenBlock! R 4312 20 5 1 152 8 vR51_160

private theorem pR51_152 :
    Dense.pack ((R.drop 152).take 8) 4312 20 5 1 vR51_160 = vR51_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_152 : Dense.pack (R.drop 152) 4312 20 5 1 0 = vR51_152 :=
  Dense.suffix (start := 152) (count := 8) qR51_160 pR51_152

private noncomputable def vR51_144 : Nat :=
  sevenBlock! R 4312 20 5 1 144 8 vR51_152

private theorem pR51_144 :
    Dense.pack ((R.drop 144).take 8) 4312 20 5 1 vR51_152 = vR51_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_144 : Dense.pack (R.drop 144) 4312 20 5 1 0 = vR51_144 :=
  Dense.suffix (start := 144) (count := 8) qR51_152 pR51_144

private noncomputable def vR51_136 : Nat :=
  sevenBlock! R 4312 20 5 1 136 8 vR51_144

private theorem pR51_136 :
    Dense.pack ((R.drop 136).take 8) 4312 20 5 1 vR51_144 = vR51_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_136 : Dense.pack (R.drop 136) 4312 20 5 1 0 = vR51_136 :=
  Dense.suffix (start := 136) (count := 8) qR51_144 pR51_136

private noncomputable def vR51_128 : Nat :=
  sevenBlock! R 4312 20 5 1 128 8 vR51_136

private theorem pR51_128 :
    Dense.pack ((R.drop 128).take 8) 4312 20 5 1 vR51_136 = vR51_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_128 : Dense.pack (R.drop 128) 4312 20 5 1 0 = vR51_128 :=
  Dense.suffix (start := 128) (count := 8) qR51_136 pR51_128

private noncomputable def vR51_120 : Nat :=
  sevenBlock! R 4312 20 5 1 120 8 vR51_128

private theorem pR51_120 :
    Dense.pack ((R.drop 120).take 8) 4312 20 5 1 vR51_128 = vR51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_120 : Dense.pack (R.drop 120) 4312 20 5 1 0 = vR51_120 :=
  Dense.suffix (start := 120) (count := 8) qR51_128 pR51_120

private noncomputable def vR51_112 : Nat :=
  sevenBlock! R 4312 20 5 1 112 8 vR51_120

private theorem pR51_112 :
    Dense.pack ((R.drop 112).take 8) 4312 20 5 1 vR51_120 = vR51_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_112 : Dense.pack (R.drop 112) 4312 20 5 1 0 = vR51_112 :=
  Dense.suffix (start := 112) (count := 8) qR51_120 pR51_112

private noncomputable def vR51_104 : Nat :=
  sevenBlock! R 4312 20 5 1 104 8 vR51_112

private theorem pR51_104 :
    Dense.pack ((R.drop 104).take 8) 4312 20 5 1 vR51_112 = vR51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_104 : Dense.pack (R.drop 104) 4312 20 5 1 0 = vR51_104 :=
  Dense.suffix (start := 104) (count := 8) qR51_112 pR51_104

private noncomputable def vR51_96 : Nat :=
  sevenBlock! R 4312 20 5 1 96 8 vR51_104

private theorem pR51_96 :
    Dense.pack ((R.drop 96).take 8) 4312 20 5 1 vR51_104 = vR51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_96 : Dense.pack (R.drop 96) 4312 20 5 1 0 = vR51_96 :=
  Dense.suffix (start := 96) (count := 8) qR51_104 pR51_96

private noncomputable def vR51_88 : Nat :=
  sevenBlock! R 4312 20 5 1 88 8 vR51_96

private theorem pR51_88 :
    Dense.pack ((R.drop 88).take 8) 4312 20 5 1 vR51_96 = vR51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_88 : Dense.pack (R.drop 88) 4312 20 5 1 0 = vR51_88 :=
  Dense.suffix (start := 88) (count := 8) qR51_96 pR51_88

private noncomputable def vR51_80 : Nat :=
  sevenBlock! R 4312 20 5 1 80 8 vR51_88

private theorem pR51_80 :
    Dense.pack ((R.drop 80).take 8) 4312 20 5 1 vR51_88 = vR51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_80 : Dense.pack (R.drop 80) 4312 20 5 1 0 = vR51_80 :=
  Dense.suffix (start := 80) (count := 8) qR51_88 pR51_80

private noncomputable def vR51_72 : Nat :=
  sevenBlock! R 4312 20 5 1 72 8 vR51_80

private theorem pR51_72 :
    Dense.pack ((R.drop 72).take 8) 4312 20 5 1 vR51_80 = vR51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_72 : Dense.pack (R.drop 72) 4312 20 5 1 0 = vR51_72 :=
  Dense.suffix (start := 72) (count := 8) qR51_80 pR51_72

private noncomputable def vR51_64 : Nat :=
  sevenBlock! R 4312 20 5 1 64 8 vR51_72

private theorem pR51_64 :
    Dense.pack ((R.drop 64).take 8) 4312 20 5 1 vR51_72 = vR51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_64 : Dense.pack (R.drop 64) 4312 20 5 1 0 = vR51_64 :=
  Dense.suffix (start := 64) (count := 8) qR51_72 pR51_64

private noncomputable def vR51_56 : Nat :=
  sevenBlock! R 4312 20 5 1 56 8 vR51_64

private theorem pR51_56 :
    Dense.pack ((R.drop 56).take 8) 4312 20 5 1 vR51_64 = vR51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_56 : Dense.pack (R.drop 56) 4312 20 5 1 0 = vR51_56 :=
  Dense.suffix (start := 56) (count := 8) qR51_64 pR51_56

private noncomputable def vR51_48 : Nat :=
  sevenBlock! R 4312 20 5 1 48 8 vR51_56

private theorem pR51_48 :
    Dense.pack ((R.drop 48).take 8) 4312 20 5 1 vR51_56 = vR51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_48 : Dense.pack (R.drop 48) 4312 20 5 1 0 = vR51_48 :=
  Dense.suffix (start := 48) (count := 8) qR51_56 pR51_48

private noncomputable def vR51_40 : Nat :=
  sevenBlock! R 4312 20 5 1 40 8 vR51_48

private theorem pR51_40 :
    Dense.pack ((R.drop 40).take 8) 4312 20 5 1 vR51_48 = vR51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_40 : Dense.pack (R.drop 40) 4312 20 5 1 0 = vR51_40 :=
  Dense.suffix (start := 40) (count := 8) qR51_48 pR51_40

private noncomputable def vR51_32 : Nat :=
  sevenBlock! R 4312 20 5 1 32 8 vR51_40

private theorem pR51_32 :
    Dense.pack ((R.drop 32).take 8) 4312 20 5 1 vR51_40 = vR51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_32 : Dense.pack (R.drop 32) 4312 20 5 1 0 = vR51_32 :=
  Dense.suffix (start := 32) (count := 8) qR51_40 pR51_32

private noncomputable def vR51_24 : Nat :=
  sevenBlock! R 4312 20 5 1 24 8 vR51_32

private theorem pR51_24 :
    Dense.pack ((R.drop 24).take 8) 4312 20 5 1 vR51_32 = vR51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_24 : Dense.pack (R.drop 24) 4312 20 5 1 0 = vR51_24 :=
  Dense.suffix (start := 24) (count := 8) qR51_32 pR51_24

private noncomputable def vR51_16 : Nat :=
  sevenBlock! R 4312 20 5 1 16 8 vR51_24

private theorem pR51_16 :
    Dense.pack ((R.drop 16).take 8) 4312 20 5 1 vR51_24 = vR51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_16 : Dense.pack (R.drop 16) 4312 20 5 1 0 = vR51_16 :=
  Dense.suffix (start := 16) (count := 8) qR51_24 pR51_16

private noncomputable def vR51_8 : Nat :=
  sevenBlock! R 4312 20 5 1 8 8 vR51_16

private theorem pR51_8 :
    Dense.pack ((R.drop 8).take 8) 4312 20 5 1 vR51_16 = vR51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_8 : Dense.pack (R.drop 8) 4312 20 5 1 0 = vR51_8 :=
  Dense.suffix (start := 8) (count := 8) qR51_16 pR51_8

private theorem pR51_0 : Dense.pack (R.take 8) 4312 20 5 1 vR51_8 = vL51_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_0 : Dense.pack R 4312 20 5 1 0 = vL51_0 :=
  Dense.first (count := 8) qR51_8 pR51_0

theorem joinedA51 : Dense.widePack L 4312 20 5 1 0 = Dense.widePack R 4312 20 5 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL51_0.trans qR51_0.symm

private noncomputable def vL52_168 : Nat :=
  sevenBlock! L 4312 23 5 2 168 5 0

private theorem qL52_168 : Dense.pack (L.drop 168) 4312 23 5 2 0 = vL52_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL52_160 : Nat :=
  sevenBlock! L 4312 23 5 2 160 8 vL52_168

private theorem pL52_160 :
    Dense.pack ((L.drop 160).take 8) 4312 23 5 2 vL52_168 = vL52_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_160 : Dense.pack (L.drop 160) 4312 23 5 2 0 = vL52_160 :=
  Dense.suffix (start := 160) (count := 8) qL52_168 pL52_160

private noncomputable def vL52_152 : Nat :=
  sevenBlock! L 4312 23 5 2 152 8 vL52_160

private theorem pL52_152 :
    Dense.pack ((L.drop 152).take 8) 4312 23 5 2 vL52_160 = vL52_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_152 : Dense.pack (L.drop 152) 4312 23 5 2 0 = vL52_152 :=
  Dense.suffix (start := 152) (count := 8) qL52_160 pL52_152

private noncomputable def vL52_144 : Nat :=
  sevenBlock! L 4312 23 5 2 144 8 vL52_152

private theorem pL52_144 :
    Dense.pack ((L.drop 144).take 8) 4312 23 5 2 vL52_152 = vL52_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_144 : Dense.pack (L.drop 144) 4312 23 5 2 0 = vL52_144 :=
  Dense.suffix (start := 144) (count := 8) qL52_152 pL52_144

private noncomputable def vL52_136 : Nat :=
  sevenBlock! L 4312 23 5 2 136 8 vL52_144

private theorem pL52_136 :
    Dense.pack ((L.drop 136).take 8) 4312 23 5 2 vL52_144 = vL52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_136 : Dense.pack (L.drop 136) 4312 23 5 2 0 = vL52_136 :=
  Dense.suffix (start := 136) (count := 8) qL52_144 pL52_136

private noncomputable def vL52_128 : Nat :=
  sevenBlock! L 4312 23 5 2 128 8 vL52_136

private theorem pL52_128 :
    Dense.pack ((L.drop 128).take 8) 4312 23 5 2 vL52_136 = vL52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_128 : Dense.pack (L.drop 128) 4312 23 5 2 0 = vL52_128 :=
  Dense.suffix (start := 128) (count := 8) qL52_136 pL52_128

private noncomputable def vL52_120 : Nat :=
  sevenBlock! L 4312 23 5 2 120 8 vL52_128

private theorem pL52_120 :
    Dense.pack ((L.drop 120).take 8) 4312 23 5 2 vL52_128 = vL52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_120 : Dense.pack (L.drop 120) 4312 23 5 2 0 = vL52_120 :=
  Dense.suffix (start := 120) (count := 8) qL52_128 pL52_120

private noncomputable def vL52_112 : Nat :=
  sevenBlock! L 4312 23 5 2 112 8 vL52_120

private theorem pL52_112 :
    Dense.pack ((L.drop 112).take 8) 4312 23 5 2 vL52_120 = vL52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_112 : Dense.pack (L.drop 112) 4312 23 5 2 0 = vL52_112 :=
  Dense.suffix (start := 112) (count := 8) qL52_120 pL52_112

private noncomputable def vL52_104 : Nat :=
  sevenBlock! L 4312 23 5 2 104 8 vL52_112

private theorem pL52_104 :
    Dense.pack ((L.drop 104).take 8) 4312 23 5 2 vL52_112 = vL52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_104 : Dense.pack (L.drop 104) 4312 23 5 2 0 = vL52_104 :=
  Dense.suffix (start := 104) (count := 8) qL52_112 pL52_104

private noncomputable def vL52_96 : Nat :=
  sevenBlock! L 4312 23 5 2 96 8 vL52_104

private theorem pL52_96 :
    Dense.pack ((L.drop 96).take 8) 4312 23 5 2 vL52_104 = vL52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_96 : Dense.pack (L.drop 96) 4312 23 5 2 0 = vL52_96 :=
  Dense.suffix (start := 96) (count := 8) qL52_104 pL52_96

private noncomputable def vL52_88 : Nat :=
  sevenBlock! L 4312 23 5 2 88 8 vL52_96

private theorem pL52_88 :
    Dense.pack ((L.drop 88).take 8) 4312 23 5 2 vL52_96 = vL52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_88 : Dense.pack (L.drop 88) 4312 23 5 2 0 = vL52_88 :=
  Dense.suffix (start := 88) (count := 8) qL52_96 pL52_88

private noncomputable def vL52_80 : Nat :=
  sevenBlock! L 4312 23 5 2 80 8 vL52_88

private theorem pL52_80 :
    Dense.pack ((L.drop 80).take 8) 4312 23 5 2 vL52_88 = vL52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_80 : Dense.pack (L.drop 80) 4312 23 5 2 0 = vL52_80 :=
  Dense.suffix (start := 80) (count := 8) qL52_88 pL52_80

private noncomputable def vL52_72 : Nat :=
  sevenBlock! L 4312 23 5 2 72 8 vL52_80

private theorem pL52_72 :
    Dense.pack ((L.drop 72).take 8) 4312 23 5 2 vL52_80 = vL52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_72 : Dense.pack (L.drop 72) 4312 23 5 2 0 = vL52_72 :=
  Dense.suffix (start := 72) (count := 8) qL52_80 pL52_72

private noncomputable def vL52_64 : Nat :=
  sevenBlock! L 4312 23 5 2 64 8 vL52_72

private theorem pL52_64 :
    Dense.pack ((L.drop 64).take 8) 4312 23 5 2 vL52_72 = vL52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_64 : Dense.pack (L.drop 64) 4312 23 5 2 0 = vL52_64 :=
  Dense.suffix (start := 64) (count := 8) qL52_72 pL52_64

private noncomputable def vL52_56 : Nat :=
  sevenBlock! L 4312 23 5 2 56 8 vL52_64

private theorem pL52_56 :
    Dense.pack ((L.drop 56).take 8) 4312 23 5 2 vL52_64 = vL52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_56 : Dense.pack (L.drop 56) 4312 23 5 2 0 = vL52_56 :=
  Dense.suffix (start := 56) (count := 8) qL52_64 pL52_56

private noncomputable def vL52_48 : Nat :=
  sevenBlock! L 4312 23 5 2 48 8 vL52_56

private theorem pL52_48 :
    Dense.pack ((L.drop 48).take 8) 4312 23 5 2 vL52_56 = vL52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_48 : Dense.pack (L.drop 48) 4312 23 5 2 0 = vL52_48 :=
  Dense.suffix (start := 48) (count := 8) qL52_56 pL52_48

private noncomputable def vL52_40 : Nat :=
  sevenBlock! L 4312 23 5 2 40 8 vL52_48

private theorem pL52_40 :
    Dense.pack ((L.drop 40).take 8) 4312 23 5 2 vL52_48 = vL52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_40 : Dense.pack (L.drop 40) 4312 23 5 2 0 = vL52_40 :=
  Dense.suffix (start := 40) (count := 8) qL52_48 pL52_40

private noncomputable def vL52_32 : Nat :=
  sevenBlock! L 4312 23 5 2 32 8 vL52_40

private theorem pL52_32 :
    Dense.pack ((L.drop 32).take 8) 4312 23 5 2 vL52_40 = vL52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_32 : Dense.pack (L.drop 32) 4312 23 5 2 0 = vL52_32 :=
  Dense.suffix (start := 32) (count := 8) qL52_40 pL52_32

private noncomputable def vL52_24 : Nat :=
  sevenBlock! L 4312 23 5 2 24 8 vL52_32

private theorem pL52_24 :
    Dense.pack ((L.drop 24).take 8) 4312 23 5 2 vL52_32 = vL52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_24 : Dense.pack (L.drop 24) 4312 23 5 2 0 = vL52_24 :=
  Dense.suffix (start := 24) (count := 8) qL52_32 pL52_24

private noncomputable def vL52_16 : Nat :=
  sevenBlock! L 4312 23 5 2 16 8 vL52_24

private theorem pL52_16 :
    Dense.pack ((L.drop 16).take 8) 4312 23 5 2 vL52_24 = vL52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_16 : Dense.pack (L.drop 16) 4312 23 5 2 0 = vL52_16 :=
  Dense.suffix (start := 16) (count := 8) qL52_24 pL52_16

private noncomputable def vL52_8 : Nat :=
  sevenBlock! L 4312 23 5 2 8 8 vL52_16

private theorem pL52_8 :
    Dense.pack ((L.drop 8).take 8) 4312 23 5 2 vL52_16 = vL52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_8 : Dense.pack (L.drop 8) 4312 23 5 2 0 = vL52_8 :=
  Dense.suffix (start := 8) (count := 8) qL52_16 pL52_8

private noncomputable def vL52_0 : Nat :=
  sevenBlock! L 4312 23 5 2 0 8 vL52_8

private theorem pL52_0 : Dense.pack (L.take 8) 4312 23 5 2 vL52_8 = vL52_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_0 : Dense.pack L 4312 23 5 2 0 = vL52_0 :=
  Dense.first (count := 8) qL52_8 pL52_0

private noncomputable def vR52_168 : Nat :=
  sevenBlock! R 4312 23 5 2 168 5 0

private theorem qR52_168 : Dense.pack (R.drop 168) 4312 23 5 2 0 = vR52_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR52_160 : Nat :=
  sevenBlock! R 4312 23 5 2 160 8 vR52_168

private theorem pR52_160 :
    Dense.pack ((R.drop 160).take 8) 4312 23 5 2 vR52_168 = vR52_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_160 : Dense.pack (R.drop 160) 4312 23 5 2 0 = vR52_160 :=
  Dense.suffix (start := 160) (count := 8) qR52_168 pR52_160

private noncomputable def vR52_152 : Nat :=
  sevenBlock! R 4312 23 5 2 152 8 vR52_160

private theorem pR52_152 :
    Dense.pack ((R.drop 152).take 8) 4312 23 5 2 vR52_160 = vR52_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_152 : Dense.pack (R.drop 152) 4312 23 5 2 0 = vR52_152 :=
  Dense.suffix (start := 152) (count := 8) qR52_160 pR52_152

private noncomputable def vR52_144 : Nat :=
  sevenBlock! R 4312 23 5 2 144 8 vR52_152

private theorem pR52_144 :
    Dense.pack ((R.drop 144).take 8) 4312 23 5 2 vR52_152 = vR52_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_144 : Dense.pack (R.drop 144) 4312 23 5 2 0 = vR52_144 :=
  Dense.suffix (start := 144) (count := 8) qR52_152 pR52_144

private noncomputable def vR52_136 : Nat :=
  sevenBlock! R 4312 23 5 2 136 8 vR52_144

private theorem pR52_136 :
    Dense.pack ((R.drop 136).take 8) 4312 23 5 2 vR52_144 = vR52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_136 : Dense.pack (R.drop 136) 4312 23 5 2 0 = vR52_136 :=
  Dense.suffix (start := 136) (count := 8) qR52_144 pR52_136

private noncomputable def vR52_128 : Nat :=
  sevenBlock! R 4312 23 5 2 128 8 vR52_136

private theorem pR52_128 :
    Dense.pack ((R.drop 128).take 8) 4312 23 5 2 vR52_136 = vR52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_128 : Dense.pack (R.drop 128) 4312 23 5 2 0 = vR52_128 :=
  Dense.suffix (start := 128) (count := 8) qR52_136 pR52_128

private noncomputable def vR52_120 : Nat :=
  sevenBlock! R 4312 23 5 2 120 8 vR52_128

private theorem pR52_120 :
    Dense.pack ((R.drop 120).take 8) 4312 23 5 2 vR52_128 = vR52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_120 : Dense.pack (R.drop 120) 4312 23 5 2 0 = vR52_120 :=
  Dense.suffix (start := 120) (count := 8) qR52_128 pR52_120

private noncomputable def vR52_112 : Nat :=
  sevenBlock! R 4312 23 5 2 112 8 vR52_120

private theorem pR52_112 :
    Dense.pack ((R.drop 112).take 8) 4312 23 5 2 vR52_120 = vR52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_112 : Dense.pack (R.drop 112) 4312 23 5 2 0 = vR52_112 :=
  Dense.suffix (start := 112) (count := 8) qR52_120 pR52_112

private noncomputable def vR52_104 : Nat :=
  sevenBlock! R 4312 23 5 2 104 8 vR52_112

private theorem pR52_104 :
    Dense.pack ((R.drop 104).take 8) 4312 23 5 2 vR52_112 = vR52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_104 : Dense.pack (R.drop 104) 4312 23 5 2 0 = vR52_104 :=
  Dense.suffix (start := 104) (count := 8) qR52_112 pR52_104

private noncomputable def vR52_96 : Nat :=
  sevenBlock! R 4312 23 5 2 96 8 vR52_104

private theorem pR52_96 :
    Dense.pack ((R.drop 96).take 8) 4312 23 5 2 vR52_104 = vR52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_96 : Dense.pack (R.drop 96) 4312 23 5 2 0 = vR52_96 :=
  Dense.suffix (start := 96) (count := 8) qR52_104 pR52_96

private noncomputable def vR52_88 : Nat :=
  sevenBlock! R 4312 23 5 2 88 8 vR52_96

private theorem pR52_88 :
    Dense.pack ((R.drop 88).take 8) 4312 23 5 2 vR52_96 = vR52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_88 : Dense.pack (R.drop 88) 4312 23 5 2 0 = vR52_88 :=
  Dense.suffix (start := 88) (count := 8) qR52_96 pR52_88

private noncomputable def vR52_80 : Nat :=
  sevenBlock! R 4312 23 5 2 80 8 vR52_88

private theorem pR52_80 :
    Dense.pack ((R.drop 80).take 8) 4312 23 5 2 vR52_88 = vR52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_80 : Dense.pack (R.drop 80) 4312 23 5 2 0 = vR52_80 :=
  Dense.suffix (start := 80) (count := 8) qR52_88 pR52_80

private noncomputable def vR52_72 : Nat :=
  sevenBlock! R 4312 23 5 2 72 8 vR52_80

private theorem pR52_72 :
    Dense.pack ((R.drop 72).take 8) 4312 23 5 2 vR52_80 = vR52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_72 : Dense.pack (R.drop 72) 4312 23 5 2 0 = vR52_72 :=
  Dense.suffix (start := 72) (count := 8) qR52_80 pR52_72

private noncomputable def vR52_64 : Nat :=
  sevenBlock! R 4312 23 5 2 64 8 vR52_72

private theorem pR52_64 :
    Dense.pack ((R.drop 64).take 8) 4312 23 5 2 vR52_72 = vR52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_64 : Dense.pack (R.drop 64) 4312 23 5 2 0 = vR52_64 :=
  Dense.suffix (start := 64) (count := 8) qR52_72 pR52_64

private noncomputable def vR52_56 : Nat :=
  sevenBlock! R 4312 23 5 2 56 8 vR52_64

private theorem pR52_56 :
    Dense.pack ((R.drop 56).take 8) 4312 23 5 2 vR52_64 = vR52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_56 : Dense.pack (R.drop 56) 4312 23 5 2 0 = vR52_56 :=
  Dense.suffix (start := 56) (count := 8) qR52_64 pR52_56

private noncomputable def vR52_48 : Nat :=
  sevenBlock! R 4312 23 5 2 48 8 vR52_56

private theorem pR52_48 :
    Dense.pack ((R.drop 48).take 8) 4312 23 5 2 vR52_56 = vR52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_48 : Dense.pack (R.drop 48) 4312 23 5 2 0 = vR52_48 :=
  Dense.suffix (start := 48) (count := 8) qR52_56 pR52_48

private noncomputable def vR52_40 : Nat :=
  sevenBlock! R 4312 23 5 2 40 8 vR52_48

private theorem pR52_40 :
    Dense.pack ((R.drop 40).take 8) 4312 23 5 2 vR52_48 = vR52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_40 : Dense.pack (R.drop 40) 4312 23 5 2 0 = vR52_40 :=
  Dense.suffix (start := 40) (count := 8) qR52_48 pR52_40

private noncomputable def vR52_32 : Nat :=
  sevenBlock! R 4312 23 5 2 32 8 vR52_40

private theorem pR52_32 :
    Dense.pack ((R.drop 32).take 8) 4312 23 5 2 vR52_40 = vR52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_32 : Dense.pack (R.drop 32) 4312 23 5 2 0 = vR52_32 :=
  Dense.suffix (start := 32) (count := 8) qR52_40 pR52_32

private noncomputable def vR52_24 : Nat :=
  sevenBlock! R 4312 23 5 2 24 8 vR52_32

private theorem pR52_24 :
    Dense.pack ((R.drop 24).take 8) 4312 23 5 2 vR52_32 = vR52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_24 : Dense.pack (R.drop 24) 4312 23 5 2 0 = vR52_24 :=
  Dense.suffix (start := 24) (count := 8) qR52_32 pR52_24

private noncomputable def vR52_16 : Nat :=
  sevenBlock! R 4312 23 5 2 16 8 vR52_24

private theorem pR52_16 :
    Dense.pack ((R.drop 16).take 8) 4312 23 5 2 vR52_24 = vR52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_16 : Dense.pack (R.drop 16) 4312 23 5 2 0 = vR52_16 :=
  Dense.suffix (start := 16) (count := 8) qR52_24 pR52_16

private noncomputable def vR52_8 : Nat :=
  sevenBlock! R 4312 23 5 2 8 8 vR52_16

private theorem pR52_8 :
    Dense.pack ((R.drop 8).take 8) 4312 23 5 2 vR52_16 = vR52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_8 : Dense.pack (R.drop 8) 4312 23 5 2 0 = vR52_8 :=
  Dense.suffix (start := 8) (count := 8) qR52_16 pR52_8

private theorem pR52_0 : Dense.pack (R.take 8) 4312 23 5 2 vR52_8 = vL52_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_0 : Dense.pack R 4312 23 5 2 0 = vL52_0 :=
  Dense.first (count := 8) qR52_8 pR52_0

theorem joinedA52 : Dense.widePack L 4312 23 5 2 0 = Dense.widePack R 4312 23 5 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL52_0.trans qR52_0.symm

end Erdos699.Peaks.Eight.P3150Case172
