module

public import Erdos699.EightPoly3150AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL70_168 : Nat :=
  sevenBlock! L 4312 5 7 0 168 5 0

private theorem qL70_168 : Dense.pack (L.drop 168) 4312 5 7 0 0 = vL70_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL70_160 : Nat :=
  sevenBlock! L 4312 5 7 0 160 8 vL70_168

private theorem pL70_160 :
    Dense.pack ((L.drop 160).take 8) 4312 5 7 0 vL70_168 = vL70_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_160 : Dense.pack (L.drop 160) 4312 5 7 0 0 = vL70_160 :=
  Dense.suffix (start := 160) (count := 8) qL70_168 pL70_160

private noncomputable def vL70_152 : Nat :=
  sevenBlock! L 4312 5 7 0 152 8 vL70_160

private theorem pL70_152 :
    Dense.pack ((L.drop 152).take 8) 4312 5 7 0 vL70_160 = vL70_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_152 : Dense.pack (L.drop 152) 4312 5 7 0 0 = vL70_152 :=
  Dense.suffix (start := 152) (count := 8) qL70_160 pL70_152

private noncomputable def vL70_144 : Nat :=
  sevenBlock! L 4312 5 7 0 144 8 vL70_152

private theorem pL70_144 :
    Dense.pack ((L.drop 144).take 8) 4312 5 7 0 vL70_152 = vL70_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_144 : Dense.pack (L.drop 144) 4312 5 7 0 0 = vL70_144 :=
  Dense.suffix (start := 144) (count := 8) qL70_152 pL70_144

private noncomputable def vL70_136 : Nat :=
  sevenBlock! L 4312 5 7 0 136 8 vL70_144

private theorem pL70_136 :
    Dense.pack ((L.drop 136).take 8) 4312 5 7 0 vL70_144 = vL70_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_136 : Dense.pack (L.drop 136) 4312 5 7 0 0 = vL70_136 :=
  Dense.suffix (start := 136) (count := 8) qL70_144 pL70_136

private noncomputable def vL70_128 : Nat :=
  sevenBlock! L 4312 5 7 0 128 8 vL70_136

private theorem pL70_128 :
    Dense.pack ((L.drop 128).take 8) 4312 5 7 0 vL70_136 = vL70_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_128 : Dense.pack (L.drop 128) 4312 5 7 0 0 = vL70_128 :=
  Dense.suffix (start := 128) (count := 8) qL70_136 pL70_128

private noncomputable def vL70_120 : Nat :=
  sevenBlock! L 4312 5 7 0 120 8 vL70_128

private theorem pL70_120 :
    Dense.pack ((L.drop 120).take 8) 4312 5 7 0 vL70_128 = vL70_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_120 : Dense.pack (L.drop 120) 4312 5 7 0 0 = vL70_120 :=
  Dense.suffix (start := 120) (count := 8) qL70_128 pL70_120

private noncomputable def vL70_112 : Nat :=
  sevenBlock! L 4312 5 7 0 112 8 vL70_120

private theorem pL70_112 :
    Dense.pack ((L.drop 112).take 8) 4312 5 7 0 vL70_120 = vL70_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_112 : Dense.pack (L.drop 112) 4312 5 7 0 0 = vL70_112 :=
  Dense.suffix (start := 112) (count := 8) qL70_120 pL70_112

private noncomputable def vL70_104 : Nat :=
  sevenBlock! L 4312 5 7 0 104 8 vL70_112

private theorem pL70_104 :
    Dense.pack ((L.drop 104).take 8) 4312 5 7 0 vL70_112 = vL70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_104 : Dense.pack (L.drop 104) 4312 5 7 0 0 = vL70_104 :=
  Dense.suffix (start := 104) (count := 8) qL70_112 pL70_104

private noncomputable def vL70_96 : Nat :=
  sevenBlock! L 4312 5 7 0 96 8 vL70_104

private theorem pL70_96 :
    Dense.pack ((L.drop 96).take 8) 4312 5 7 0 vL70_104 = vL70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_96 : Dense.pack (L.drop 96) 4312 5 7 0 0 = vL70_96 :=
  Dense.suffix (start := 96) (count := 8) qL70_104 pL70_96

private noncomputable def vL70_88 : Nat :=
  sevenBlock! L 4312 5 7 0 88 8 vL70_96

private theorem pL70_88 :
    Dense.pack ((L.drop 88).take 8) 4312 5 7 0 vL70_96 = vL70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_88 : Dense.pack (L.drop 88) 4312 5 7 0 0 = vL70_88 :=
  Dense.suffix (start := 88) (count := 8) qL70_96 pL70_88

private noncomputable def vL70_80 : Nat :=
  sevenBlock! L 4312 5 7 0 80 8 vL70_88

private theorem pL70_80 :
    Dense.pack ((L.drop 80).take 8) 4312 5 7 0 vL70_88 = vL70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_80 : Dense.pack (L.drop 80) 4312 5 7 0 0 = vL70_80 :=
  Dense.suffix (start := 80) (count := 8) qL70_88 pL70_80

private noncomputable def vL70_72 : Nat :=
  sevenBlock! L 4312 5 7 0 72 8 vL70_80

private theorem pL70_72 :
    Dense.pack ((L.drop 72).take 8) 4312 5 7 0 vL70_80 = vL70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_72 : Dense.pack (L.drop 72) 4312 5 7 0 0 = vL70_72 :=
  Dense.suffix (start := 72) (count := 8) qL70_80 pL70_72

private noncomputable def vL70_64 : Nat :=
  sevenBlock! L 4312 5 7 0 64 8 vL70_72

private theorem pL70_64 :
    Dense.pack ((L.drop 64).take 8) 4312 5 7 0 vL70_72 = vL70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_64 : Dense.pack (L.drop 64) 4312 5 7 0 0 = vL70_64 :=
  Dense.suffix (start := 64) (count := 8) qL70_72 pL70_64

private noncomputable def vL70_56 : Nat :=
  sevenBlock! L 4312 5 7 0 56 8 vL70_64

private theorem pL70_56 :
    Dense.pack ((L.drop 56).take 8) 4312 5 7 0 vL70_64 = vL70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_56 : Dense.pack (L.drop 56) 4312 5 7 0 0 = vL70_56 :=
  Dense.suffix (start := 56) (count := 8) qL70_64 pL70_56

private noncomputable def vL70_48 : Nat :=
  sevenBlock! L 4312 5 7 0 48 8 vL70_56

private theorem pL70_48 :
    Dense.pack ((L.drop 48).take 8) 4312 5 7 0 vL70_56 = vL70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_48 : Dense.pack (L.drop 48) 4312 5 7 0 0 = vL70_48 :=
  Dense.suffix (start := 48) (count := 8) qL70_56 pL70_48

private noncomputable def vL70_40 : Nat :=
  sevenBlock! L 4312 5 7 0 40 8 vL70_48

private theorem pL70_40 :
    Dense.pack ((L.drop 40).take 8) 4312 5 7 0 vL70_48 = vL70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_40 : Dense.pack (L.drop 40) 4312 5 7 0 0 = vL70_40 :=
  Dense.suffix (start := 40) (count := 8) qL70_48 pL70_40

private noncomputable def vL70_32 : Nat :=
  sevenBlock! L 4312 5 7 0 32 8 vL70_40

private theorem pL70_32 :
    Dense.pack ((L.drop 32).take 8) 4312 5 7 0 vL70_40 = vL70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_32 : Dense.pack (L.drop 32) 4312 5 7 0 0 = vL70_32 :=
  Dense.suffix (start := 32) (count := 8) qL70_40 pL70_32

private noncomputable def vL70_24 : Nat :=
  sevenBlock! L 4312 5 7 0 24 8 vL70_32

private theorem pL70_24 :
    Dense.pack ((L.drop 24).take 8) 4312 5 7 0 vL70_32 = vL70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_24 : Dense.pack (L.drop 24) 4312 5 7 0 0 = vL70_24 :=
  Dense.suffix (start := 24) (count := 8) qL70_32 pL70_24

private noncomputable def vL70_16 : Nat :=
  sevenBlock! L 4312 5 7 0 16 8 vL70_24

private theorem pL70_16 :
    Dense.pack ((L.drop 16).take 8) 4312 5 7 0 vL70_24 = vL70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_16 : Dense.pack (L.drop 16) 4312 5 7 0 0 = vL70_16 :=
  Dense.suffix (start := 16) (count := 8) qL70_24 pL70_16

private noncomputable def vL70_8 : Nat :=
  sevenBlock! L 4312 5 7 0 8 8 vL70_16

private theorem pL70_8 :
    Dense.pack ((L.drop 8).take 8) 4312 5 7 0 vL70_16 = vL70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_8 : Dense.pack (L.drop 8) 4312 5 7 0 0 = vL70_8 :=
  Dense.suffix (start := 8) (count := 8) qL70_16 pL70_8

private noncomputable def vL70_0 : Nat :=
  sevenBlock! L 4312 5 7 0 0 8 vL70_8

private theorem pL70_0 : Dense.pack (L.take 8) 4312 5 7 0 vL70_8 = vL70_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_0 : Dense.pack L 4312 5 7 0 0 = vL70_0 :=
  Dense.first (count := 8) qL70_8 pL70_0

private noncomputable def vR70_168 : Nat :=
  sevenBlock! R 4312 5 7 0 168 5 0

private theorem qR70_168 : Dense.pack (R.drop 168) 4312 5 7 0 0 = vR70_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR70_160 : Nat :=
  sevenBlock! R 4312 5 7 0 160 8 vR70_168

private theorem pR70_160 :
    Dense.pack ((R.drop 160).take 8) 4312 5 7 0 vR70_168 = vR70_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_160 : Dense.pack (R.drop 160) 4312 5 7 0 0 = vR70_160 :=
  Dense.suffix (start := 160) (count := 8) qR70_168 pR70_160

private noncomputable def vR70_152 : Nat :=
  sevenBlock! R 4312 5 7 0 152 8 vR70_160

private theorem pR70_152 :
    Dense.pack ((R.drop 152).take 8) 4312 5 7 0 vR70_160 = vR70_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_152 : Dense.pack (R.drop 152) 4312 5 7 0 0 = vR70_152 :=
  Dense.suffix (start := 152) (count := 8) qR70_160 pR70_152

private noncomputable def vR70_144 : Nat :=
  sevenBlock! R 4312 5 7 0 144 8 vR70_152

private theorem pR70_144 :
    Dense.pack ((R.drop 144).take 8) 4312 5 7 0 vR70_152 = vR70_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_144 : Dense.pack (R.drop 144) 4312 5 7 0 0 = vR70_144 :=
  Dense.suffix (start := 144) (count := 8) qR70_152 pR70_144

private noncomputable def vR70_136 : Nat :=
  sevenBlock! R 4312 5 7 0 136 8 vR70_144

private theorem pR70_136 :
    Dense.pack ((R.drop 136).take 8) 4312 5 7 0 vR70_144 = vR70_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_136 : Dense.pack (R.drop 136) 4312 5 7 0 0 = vR70_136 :=
  Dense.suffix (start := 136) (count := 8) qR70_144 pR70_136

private noncomputable def vR70_128 : Nat :=
  sevenBlock! R 4312 5 7 0 128 8 vR70_136

private theorem pR70_128 :
    Dense.pack ((R.drop 128).take 8) 4312 5 7 0 vR70_136 = vR70_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_128 : Dense.pack (R.drop 128) 4312 5 7 0 0 = vR70_128 :=
  Dense.suffix (start := 128) (count := 8) qR70_136 pR70_128

private noncomputable def vR70_120 : Nat :=
  sevenBlock! R 4312 5 7 0 120 8 vR70_128

private theorem pR70_120 :
    Dense.pack ((R.drop 120).take 8) 4312 5 7 0 vR70_128 = vR70_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_120 : Dense.pack (R.drop 120) 4312 5 7 0 0 = vR70_120 :=
  Dense.suffix (start := 120) (count := 8) qR70_128 pR70_120

private noncomputable def vR70_112 : Nat :=
  sevenBlock! R 4312 5 7 0 112 8 vR70_120

private theorem pR70_112 :
    Dense.pack ((R.drop 112).take 8) 4312 5 7 0 vR70_120 = vR70_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_112 : Dense.pack (R.drop 112) 4312 5 7 0 0 = vR70_112 :=
  Dense.suffix (start := 112) (count := 8) qR70_120 pR70_112

private noncomputable def vR70_104 : Nat :=
  sevenBlock! R 4312 5 7 0 104 8 vR70_112

private theorem pR70_104 :
    Dense.pack ((R.drop 104).take 8) 4312 5 7 0 vR70_112 = vR70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_104 : Dense.pack (R.drop 104) 4312 5 7 0 0 = vR70_104 :=
  Dense.suffix (start := 104) (count := 8) qR70_112 pR70_104

private noncomputable def vR70_96 : Nat :=
  sevenBlock! R 4312 5 7 0 96 8 vR70_104

private theorem pR70_96 :
    Dense.pack ((R.drop 96).take 8) 4312 5 7 0 vR70_104 = vR70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_96 : Dense.pack (R.drop 96) 4312 5 7 0 0 = vR70_96 :=
  Dense.suffix (start := 96) (count := 8) qR70_104 pR70_96

private noncomputable def vR70_88 : Nat :=
  sevenBlock! R 4312 5 7 0 88 8 vR70_96

private theorem pR70_88 :
    Dense.pack ((R.drop 88).take 8) 4312 5 7 0 vR70_96 = vR70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_88 : Dense.pack (R.drop 88) 4312 5 7 0 0 = vR70_88 :=
  Dense.suffix (start := 88) (count := 8) qR70_96 pR70_88

private noncomputable def vR70_80 : Nat :=
  sevenBlock! R 4312 5 7 0 80 8 vR70_88

private theorem pR70_80 :
    Dense.pack ((R.drop 80).take 8) 4312 5 7 0 vR70_88 = vR70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_80 : Dense.pack (R.drop 80) 4312 5 7 0 0 = vR70_80 :=
  Dense.suffix (start := 80) (count := 8) qR70_88 pR70_80

private noncomputable def vR70_72 : Nat :=
  sevenBlock! R 4312 5 7 0 72 8 vR70_80

private theorem pR70_72 :
    Dense.pack ((R.drop 72).take 8) 4312 5 7 0 vR70_80 = vR70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_72 : Dense.pack (R.drop 72) 4312 5 7 0 0 = vR70_72 :=
  Dense.suffix (start := 72) (count := 8) qR70_80 pR70_72

private noncomputable def vR70_64 : Nat :=
  sevenBlock! R 4312 5 7 0 64 8 vR70_72

private theorem pR70_64 :
    Dense.pack ((R.drop 64).take 8) 4312 5 7 0 vR70_72 = vR70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_64 : Dense.pack (R.drop 64) 4312 5 7 0 0 = vR70_64 :=
  Dense.suffix (start := 64) (count := 8) qR70_72 pR70_64

private noncomputable def vR70_56 : Nat :=
  sevenBlock! R 4312 5 7 0 56 8 vR70_64

private theorem pR70_56 :
    Dense.pack ((R.drop 56).take 8) 4312 5 7 0 vR70_64 = vR70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_56 : Dense.pack (R.drop 56) 4312 5 7 0 0 = vR70_56 :=
  Dense.suffix (start := 56) (count := 8) qR70_64 pR70_56

private noncomputable def vR70_48 : Nat :=
  sevenBlock! R 4312 5 7 0 48 8 vR70_56

private theorem pR70_48 :
    Dense.pack ((R.drop 48).take 8) 4312 5 7 0 vR70_56 = vR70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_48 : Dense.pack (R.drop 48) 4312 5 7 0 0 = vR70_48 :=
  Dense.suffix (start := 48) (count := 8) qR70_56 pR70_48

private noncomputable def vR70_40 : Nat :=
  sevenBlock! R 4312 5 7 0 40 8 vR70_48

private theorem pR70_40 :
    Dense.pack ((R.drop 40).take 8) 4312 5 7 0 vR70_48 = vR70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_40 : Dense.pack (R.drop 40) 4312 5 7 0 0 = vR70_40 :=
  Dense.suffix (start := 40) (count := 8) qR70_48 pR70_40

private noncomputable def vR70_32 : Nat :=
  sevenBlock! R 4312 5 7 0 32 8 vR70_40

private theorem pR70_32 :
    Dense.pack ((R.drop 32).take 8) 4312 5 7 0 vR70_40 = vR70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_32 : Dense.pack (R.drop 32) 4312 5 7 0 0 = vR70_32 :=
  Dense.suffix (start := 32) (count := 8) qR70_40 pR70_32

private noncomputable def vR70_24 : Nat :=
  sevenBlock! R 4312 5 7 0 24 8 vR70_32

private theorem pR70_24 :
    Dense.pack ((R.drop 24).take 8) 4312 5 7 0 vR70_32 = vR70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_24 : Dense.pack (R.drop 24) 4312 5 7 0 0 = vR70_24 :=
  Dense.suffix (start := 24) (count := 8) qR70_32 pR70_24

private noncomputable def vR70_16 : Nat :=
  sevenBlock! R 4312 5 7 0 16 8 vR70_24

private theorem pR70_16 :
    Dense.pack ((R.drop 16).take 8) 4312 5 7 0 vR70_24 = vR70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_16 : Dense.pack (R.drop 16) 4312 5 7 0 0 = vR70_16 :=
  Dense.suffix (start := 16) (count := 8) qR70_24 pR70_16

private noncomputable def vR70_8 : Nat :=
  sevenBlock! R 4312 5 7 0 8 8 vR70_16

private theorem pR70_8 :
    Dense.pack ((R.drop 8).take 8) 4312 5 7 0 vR70_16 = vR70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_8 : Dense.pack (R.drop 8) 4312 5 7 0 0 = vR70_8 :=
  Dense.suffix (start := 8) (count := 8) qR70_16 pR70_8

private theorem pR70_0 : Dense.pack (R.take 8) 4312 5 7 0 vR70_8 = vL70_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_0 : Dense.pack R 4312 5 7 0 0 = vL70_0 :=
  Dense.first (count := 8) qR70_8 pR70_0

theorem joinedA70 : Dense.widePack L 4312 5 7 0 0 = Dense.widePack R 4312 5 7 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL70_0.trans qR70_0.symm

end Erdos699.Peaks.Eight.P3150Case172
