module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 3 for the smaller multiplicities of form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL30_192 : Nat :=
  sevenBlock! L 10765 23 3 0 192 3 0

private theorem qL30_192 : Dense.pack (L.drop 192) 10765 23 3 0 0 = vL30_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL30_184 : Nat :=
  sevenBlock! L 10765 23 3 0 184 8 vL30_192

private theorem pL30_184 :
    Dense.pack ((L.drop 184).take 8) 10765 23 3 0 vL30_192 = vL30_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_184 : Dense.pack (L.drop 184) 10765 23 3 0 0 = vL30_184 :=
  Dense.suffix (start := 184) (count := 8) qL30_192 pL30_184

private noncomputable def vL30_176 : Nat :=
  sevenBlock! L 10765 23 3 0 176 8 vL30_184

private theorem pL30_176 :
    Dense.pack ((L.drop 176).take 8) 10765 23 3 0 vL30_184 = vL30_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_176 : Dense.pack (L.drop 176) 10765 23 3 0 0 = vL30_176 :=
  Dense.suffix (start := 176) (count := 8) qL30_184 pL30_176

private noncomputable def vL30_168 : Nat :=
  sevenBlock! L 10765 23 3 0 168 8 vL30_176

private theorem pL30_168 :
    Dense.pack ((L.drop 168).take 8) 10765 23 3 0 vL30_176 = vL30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_168 : Dense.pack (L.drop 168) 10765 23 3 0 0 = vL30_168 :=
  Dense.suffix (start := 168) (count := 8) qL30_176 pL30_168

private noncomputable def vL30_160 : Nat :=
  sevenBlock! L 10765 23 3 0 160 8 vL30_168

private theorem pL30_160 :
    Dense.pack ((L.drop 160).take 8) 10765 23 3 0 vL30_168 = vL30_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_160 : Dense.pack (L.drop 160) 10765 23 3 0 0 = vL30_160 :=
  Dense.suffix (start := 160) (count := 8) qL30_168 pL30_160

private noncomputable def vL30_152 : Nat :=
  sevenBlock! L 10765 23 3 0 152 8 vL30_160

private theorem pL30_152 :
    Dense.pack ((L.drop 152).take 8) 10765 23 3 0 vL30_160 = vL30_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_152 : Dense.pack (L.drop 152) 10765 23 3 0 0 = vL30_152 :=
  Dense.suffix (start := 152) (count := 8) qL30_160 pL30_152

private noncomputable def vL30_144 : Nat :=
  sevenBlock! L 10765 23 3 0 144 8 vL30_152

private theorem pL30_144 :
    Dense.pack ((L.drop 144).take 8) 10765 23 3 0 vL30_152 = vL30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_144 : Dense.pack (L.drop 144) 10765 23 3 0 0 = vL30_144 :=
  Dense.suffix (start := 144) (count := 8) qL30_152 pL30_144

private noncomputable def vL30_136 : Nat :=
  sevenBlock! L 10765 23 3 0 136 8 vL30_144

private theorem pL30_136 :
    Dense.pack ((L.drop 136).take 8) 10765 23 3 0 vL30_144 = vL30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_136 : Dense.pack (L.drop 136) 10765 23 3 0 0 = vL30_136 :=
  Dense.suffix (start := 136) (count := 8) qL30_144 pL30_136

private noncomputable def vL30_128 : Nat :=
  sevenBlock! L 10765 23 3 0 128 8 vL30_136

private theorem pL30_128 :
    Dense.pack ((L.drop 128).take 8) 10765 23 3 0 vL30_136 = vL30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_128 : Dense.pack (L.drop 128) 10765 23 3 0 0 = vL30_128 :=
  Dense.suffix (start := 128) (count := 8) qL30_136 pL30_128

private noncomputable def vL30_120 : Nat :=
  sevenBlock! L 10765 23 3 0 120 8 vL30_128

private theorem pL30_120 :
    Dense.pack ((L.drop 120).take 8) 10765 23 3 0 vL30_128 = vL30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_120 : Dense.pack (L.drop 120) 10765 23 3 0 0 = vL30_120 :=
  Dense.suffix (start := 120) (count := 8) qL30_128 pL30_120

private noncomputable def vL30_112 : Nat :=
  sevenBlock! L 10765 23 3 0 112 8 vL30_120

private theorem pL30_112 :
    Dense.pack ((L.drop 112).take 8) 10765 23 3 0 vL30_120 = vL30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_112 : Dense.pack (L.drop 112) 10765 23 3 0 0 = vL30_112 :=
  Dense.suffix (start := 112) (count := 8) qL30_120 pL30_112

private noncomputable def vL30_104 : Nat :=
  sevenBlock! L 10765 23 3 0 104 8 vL30_112

private theorem pL30_104 :
    Dense.pack ((L.drop 104).take 8) 10765 23 3 0 vL30_112 = vL30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_104 : Dense.pack (L.drop 104) 10765 23 3 0 0 = vL30_104 :=
  Dense.suffix (start := 104) (count := 8) qL30_112 pL30_104

private noncomputable def vL30_96 : Nat :=
  sevenBlock! L 10765 23 3 0 96 8 vL30_104

private theorem pL30_96 :
    Dense.pack ((L.drop 96).take 8) 10765 23 3 0 vL30_104 = vL30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_96 : Dense.pack (L.drop 96) 10765 23 3 0 0 = vL30_96 :=
  Dense.suffix (start := 96) (count := 8) qL30_104 pL30_96

private noncomputable def vL30_88 : Nat :=
  sevenBlock! L 10765 23 3 0 88 8 vL30_96

private theorem pL30_88 :
    Dense.pack ((L.drop 88).take 8) 10765 23 3 0 vL30_96 = vL30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_88 : Dense.pack (L.drop 88) 10765 23 3 0 0 = vL30_88 :=
  Dense.suffix (start := 88) (count := 8) qL30_96 pL30_88

private noncomputable def vL30_80 : Nat :=
  sevenBlock! L 10765 23 3 0 80 8 vL30_88

private theorem pL30_80 :
    Dense.pack ((L.drop 80).take 8) 10765 23 3 0 vL30_88 = vL30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_80 : Dense.pack (L.drop 80) 10765 23 3 0 0 = vL30_80 :=
  Dense.suffix (start := 80) (count := 8) qL30_88 pL30_80

private noncomputable def vL30_72 : Nat :=
  sevenBlock! L 10765 23 3 0 72 8 vL30_80

private theorem pL30_72 :
    Dense.pack ((L.drop 72).take 8) 10765 23 3 0 vL30_80 = vL30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_72 : Dense.pack (L.drop 72) 10765 23 3 0 0 = vL30_72 :=
  Dense.suffix (start := 72) (count := 8) qL30_80 pL30_72

private noncomputable def vL30_64 : Nat :=
  sevenBlock! L 10765 23 3 0 64 8 vL30_72

private theorem pL30_64 :
    Dense.pack ((L.drop 64).take 8) 10765 23 3 0 vL30_72 = vL30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_64 : Dense.pack (L.drop 64) 10765 23 3 0 0 = vL30_64 :=
  Dense.suffix (start := 64) (count := 8) qL30_72 pL30_64

private noncomputable def vL30_56 : Nat :=
  sevenBlock! L 10765 23 3 0 56 8 vL30_64

private theorem pL30_56 :
    Dense.pack ((L.drop 56).take 8) 10765 23 3 0 vL30_64 = vL30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_56 : Dense.pack (L.drop 56) 10765 23 3 0 0 = vL30_56 :=
  Dense.suffix (start := 56) (count := 8) qL30_64 pL30_56

private noncomputable def vL30_48 : Nat :=
  sevenBlock! L 10765 23 3 0 48 8 vL30_56

private theorem pL30_48 :
    Dense.pack ((L.drop 48).take 8) 10765 23 3 0 vL30_56 = vL30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_48 : Dense.pack (L.drop 48) 10765 23 3 0 0 = vL30_48 :=
  Dense.suffix (start := 48) (count := 8) qL30_56 pL30_48

private noncomputable def vL30_40 : Nat :=
  sevenBlock! L 10765 23 3 0 40 8 vL30_48

private theorem pL30_40 :
    Dense.pack ((L.drop 40).take 8) 10765 23 3 0 vL30_48 = vL30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_40 : Dense.pack (L.drop 40) 10765 23 3 0 0 = vL30_40 :=
  Dense.suffix (start := 40) (count := 8) qL30_48 pL30_40

private noncomputable def vL30_32 : Nat :=
  sevenBlock! L 10765 23 3 0 32 8 vL30_40

private theorem pL30_32 :
    Dense.pack ((L.drop 32).take 8) 10765 23 3 0 vL30_40 = vL30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_32 : Dense.pack (L.drop 32) 10765 23 3 0 0 = vL30_32 :=
  Dense.suffix (start := 32) (count := 8) qL30_40 pL30_32

private noncomputable def vL30_24 : Nat :=
  sevenBlock! L 10765 23 3 0 24 8 vL30_32

private theorem pL30_24 :
    Dense.pack ((L.drop 24).take 8) 10765 23 3 0 vL30_32 = vL30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_24 : Dense.pack (L.drop 24) 10765 23 3 0 0 = vL30_24 :=
  Dense.suffix (start := 24) (count := 8) qL30_32 pL30_24

private noncomputable def vL30_16 : Nat :=
  sevenBlock! L 10765 23 3 0 16 8 vL30_24

private theorem pL30_16 :
    Dense.pack ((L.drop 16).take 8) 10765 23 3 0 vL30_24 = vL30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_16 : Dense.pack (L.drop 16) 10765 23 3 0 0 = vL30_16 :=
  Dense.suffix (start := 16) (count := 8) qL30_24 pL30_16

private noncomputable def vL30_8 : Nat :=
  sevenBlock! L 10765 23 3 0 8 8 vL30_16

private theorem pL30_8 :
    Dense.pack ((L.drop 8).take 8) 10765 23 3 0 vL30_16 = vL30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_8 : Dense.pack (L.drop 8) 10765 23 3 0 0 = vL30_8 :=
  Dense.suffix (start := 8) (count := 8) qL30_16 pL30_8

private noncomputable def result30 : Nat :=
  sevenBlock! L 10765 23 3 0 0 8 vL30_8

private theorem pL30_0 :
    Dense.pack (L.take 8) 10765 23 3 0 vL30_8 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_0 : Dense.pack L 10765 23 3 0 0 = result30 :=
  Dense.first (count := 8) qL30_8 pL30_0

private noncomputable def vR30_192 : Nat :=
  sevenBlock! R 10765 23 3 0 192 3 0

private theorem qR30_192 : Dense.pack (R.drop 192) 10765 23 3 0 0 = vR30_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR30_184 : Nat :=
  sevenBlock! R 10765 23 3 0 184 8 vR30_192

private theorem pR30_184 :
    Dense.pack ((R.drop 184).take 8) 10765 23 3 0 vR30_192 = vR30_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_184 : Dense.pack (R.drop 184) 10765 23 3 0 0 = vR30_184 :=
  Dense.suffix (start := 184) (count := 8) qR30_192 pR30_184

private noncomputable def vR30_176 : Nat :=
  sevenBlock! R 10765 23 3 0 176 8 vR30_184

private theorem pR30_176 :
    Dense.pack ((R.drop 176).take 8) 10765 23 3 0 vR30_184 = vR30_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_176 : Dense.pack (R.drop 176) 10765 23 3 0 0 = vR30_176 :=
  Dense.suffix (start := 176) (count := 8) qR30_184 pR30_176

private noncomputable def vR30_168 : Nat :=
  sevenBlock! R 10765 23 3 0 168 8 vR30_176

private theorem pR30_168 :
    Dense.pack ((R.drop 168).take 8) 10765 23 3 0 vR30_176 = vR30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_168 : Dense.pack (R.drop 168) 10765 23 3 0 0 = vR30_168 :=
  Dense.suffix (start := 168) (count := 8) qR30_176 pR30_168

private noncomputable def vR30_160 : Nat :=
  sevenBlock! R 10765 23 3 0 160 8 vR30_168

private theorem pR30_160 :
    Dense.pack ((R.drop 160).take 8) 10765 23 3 0 vR30_168 = vR30_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_160 : Dense.pack (R.drop 160) 10765 23 3 0 0 = vR30_160 :=
  Dense.suffix (start := 160) (count := 8) qR30_168 pR30_160

private noncomputable def vR30_152 : Nat :=
  sevenBlock! R 10765 23 3 0 152 8 vR30_160

private theorem pR30_152 :
    Dense.pack ((R.drop 152).take 8) 10765 23 3 0 vR30_160 = vR30_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_152 : Dense.pack (R.drop 152) 10765 23 3 0 0 = vR30_152 :=
  Dense.suffix (start := 152) (count := 8) qR30_160 pR30_152

private noncomputable def vR30_144 : Nat :=
  sevenBlock! R 10765 23 3 0 144 8 vR30_152

private theorem pR30_144 :
    Dense.pack ((R.drop 144).take 8) 10765 23 3 0 vR30_152 = vR30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_144 : Dense.pack (R.drop 144) 10765 23 3 0 0 = vR30_144 :=
  Dense.suffix (start := 144) (count := 8) qR30_152 pR30_144

private noncomputable def vR30_136 : Nat :=
  sevenBlock! R 10765 23 3 0 136 8 vR30_144

private theorem pR30_136 :
    Dense.pack ((R.drop 136).take 8) 10765 23 3 0 vR30_144 = vR30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_136 : Dense.pack (R.drop 136) 10765 23 3 0 0 = vR30_136 :=
  Dense.suffix (start := 136) (count := 8) qR30_144 pR30_136

private noncomputable def vR30_128 : Nat :=
  sevenBlock! R 10765 23 3 0 128 8 vR30_136

private theorem pR30_128 :
    Dense.pack ((R.drop 128).take 8) 10765 23 3 0 vR30_136 = vR30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_128 : Dense.pack (R.drop 128) 10765 23 3 0 0 = vR30_128 :=
  Dense.suffix (start := 128) (count := 8) qR30_136 pR30_128

private noncomputable def vR30_120 : Nat :=
  sevenBlock! R 10765 23 3 0 120 8 vR30_128

private theorem pR30_120 :
    Dense.pack ((R.drop 120).take 8) 10765 23 3 0 vR30_128 = vR30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_120 : Dense.pack (R.drop 120) 10765 23 3 0 0 = vR30_120 :=
  Dense.suffix (start := 120) (count := 8) qR30_128 pR30_120

private noncomputable def vR30_112 : Nat :=
  sevenBlock! R 10765 23 3 0 112 8 vR30_120

private theorem pR30_112 :
    Dense.pack ((R.drop 112).take 8) 10765 23 3 0 vR30_120 = vR30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_112 : Dense.pack (R.drop 112) 10765 23 3 0 0 = vR30_112 :=
  Dense.suffix (start := 112) (count := 8) qR30_120 pR30_112

private noncomputable def vR30_104 : Nat :=
  sevenBlock! R 10765 23 3 0 104 8 vR30_112

private theorem pR30_104 :
    Dense.pack ((R.drop 104).take 8) 10765 23 3 0 vR30_112 = vR30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_104 : Dense.pack (R.drop 104) 10765 23 3 0 0 = vR30_104 :=
  Dense.suffix (start := 104) (count := 8) qR30_112 pR30_104

private noncomputable def vR30_96 : Nat :=
  sevenBlock! R 10765 23 3 0 96 8 vR30_104

private theorem pR30_96 :
    Dense.pack ((R.drop 96).take 8) 10765 23 3 0 vR30_104 = vR30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_96 : Dense.pack (R.drop 96) 10765 23 3 0 0 = vR30_96 :=
  Dense.suffix (start := 96) (count := 8) qR30_104 pR30_96

private noncomputable def vR30_88 : Nat :=
  sevenBlock! R 10765 23 3 0 88 8 vR30_96

private theorem pR30_88 :
    Dense.pack ((R.drop 88).take 8) 10765 23 3 0 vR30_96 = vR30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_88 : Dense.pack (R.drop 88) 10765 23 3 0 0 = vR30_88 :=
  Dense.suffix (start := 88) (count := 8) qR30_96 pR30_88

private noncomputable def vR30_80 : Nat :=
  sevenBlock! R 10765 23 3 0 80 8 vR30_88

private theorem pR30_80 :
    Dense.pack ((R.drop 80).take 8) 10765 23 3 0 vR30_88 = vR30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_80 : Dense.pack (R.drop 80) 10765 23 3 0 0 = vR30_80 :=
  Dense.suffix (start := 80) (count := 8) qR30_88 pR30_80

private noncomputable def vR30_72 : Nat :=
  sevenBlock! R 10765 23 3 0 72 8 vR30_80

private theorem pR30_72 :
    Dense.pack ((R.drop 72).take 8) 10765 23 3 0 vR30_80 = vR30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_72 : Dense.pack (R.drop 72) 10765 23 3 0 0 = vR30_72 :=
  Dense.suffix (start := 72) (count := 8) qR30_80 pR30_72

private noncomputable def vR30_64 : Nat :=
  sevenBlock! R 10765 23 3 0 64 8 vR30_72

private theorem pR30_64 :
    Dense.pack ((R.drop 64).take 8) 10765 23 3 0 vR30_72 = vR30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_64 : Dense.pack (R.drop 64) 10765 23 3 0 0 = vR30_64 :=
  Dense.suffix (start := 64) (count := 8) qR30_72 pR30_64

private noncomputable def vR30_56 : Nat :=
  sevenBlock! R 10765 23 3 0 56 8 vR30_64

private theorem pR30_56 :
    Dense.pack ((R.drop 56).take 8) 10765 23 3 0 vR30_64 = vR30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_56 : Dense.pack (R.drop 56) 10765 23 3 0 0 = vR30_56 :=
  Dense.suffix (start := 56) (count := 8) qR30_64 pR30_56

private noncomputable def vR30_48 : Nat :=
  sevenBlock! R 10765 23 3 0 48 8 vR30_56

private theorem pR30_48 :
    Dense.pack ((R.drop 48).take 8) 10765 23 3 0 vR30_56 = vR30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_48 : Dense.pack (R.drop 48) 10765 23 3 0 0 = vR30_48 :=
  Dense.suffix (start := 48) (count := 8) qR30_56 pR30_48

private noncomputable def vR30_40 : Nat :=
  sevenBlock! R 10765 23 3 0 40 8 vR30_48

private theorem pR30_40 :
    Dense.pack ((R.drop 40).take 8) 10765 23 3 0 vR30_48 = vR30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_40 : Dense.pack (R.drop 40) 10765 23 3 0 0 = vR30_40 :=
  Dense.suffix (start := 40) (count := 8) qR30_48 pR30_40

private noncomputable def vR30_32 : Nat :=
  sevenBlock! R 10765 23 3 0 32 8 vR30_40

private theorem pR30_32 :
    Dense.pack ((R.drop 32).take 8) 10765 23 3 0 vR30_40 = vR30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_32 : Dense.pack (R.drop 32) 10765 23 3 0 0 = vR30_32 :=
  Dense.suffix (start := 32) (count := 8) qR30_40 pR30_32

private noncomputable def vR30_24 : Nat :=
  sevenBlock! R 10765 23 3 0 24 8 vR30_32

private theorem pR30_24 :
    Dense.pack ((R.drop 24).take 8) 10765 23 3 0 vR30_32 = vR30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_24 : Dense.pack (R.drop 24) 10765 23 3 0 0 = vR30_24 :=
  Dense.suffix (start := 24) (count := 8) qR30_32 pR30_24

private noncomputable def vR30_16 : Nat :=
  sevenBlock! R 10765 23 3 0 16 8 vR30_24

private theorem pR30_16 :
    Dense.pack ((R.drop 16).take 8) 10765 23 3 0 vR30_24 = vR30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_16 : Dense.pack (R.drop 16) 10765 23 3 0 0 = vR30_16 :=
  Dense.suffix (start := 16) (count := 8) qR30_24 pR30_16

private noncomputable def vR30_8 : Nat :=
  sevenBlock! R 10765 23 3 0 8 8 vR30_16

private theorem pR30_8 :
    Dense.pack ((R.drop 8).take 8) 10765 23 3 0 vR30_16 = vR30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_8 : Dense.pack (R.drop 8) 10765 23 3 0 0 = vR30_8 :=
  Dense.suffix (start := 8) (count := 8) qR30_16 pR30_8

private theorem pR30_0 :
    Dense.pack (R.take 8) 10765 23 3 0 vR30_8 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_0 : Dense.pack R 10765 23 3 0 0 = result30 :=
  Dense.first (count := 8) qR30_8 pR30_0

theorem lightA30 : Dense.widePack L 10765 23 3 0 0 = Dense.widePack R 10765 23 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL30_0,qR30_0]

private noncomputable def vL31_192 : Nat :=
  sevenBlock! L 10765 19 3 1 192 3 0

private theorem qL31_192 : Dense.pack (L.drop 192) 10765 19 3 1 0 = vL31_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL31_180 : Nat :=
  sevenBlock! L 10765 19 3 1 180 12 vL31_192

private theorem pL31_180 :
    Dense.pack ((L.drop 180).take 12) 10765 19 3 1 vL31_192 = vL31_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_180 : Dense.pack (L.drop 180) 10765 19 3 1 0 = vL31_180 :=
  Dense.suffix (start := 180) (count := 12) qL31_192 pL31_180

private noncomputable def vL31_168 : Nat :=
  sevenBlock! L 10765 19 3 1 168 12 vL31_180

private theorem pL31_168 :
    Dense.pack ((L.drop 168).take 12) 10765 19 3 1 vL31_180 = vL31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_168 : Dense.pack (L.drop 168) 10765 19 3 1 0 = vL31_168 :=
  Dense.suffix (start := 168) (count := 12) qL31_180 pL31_168

private noncomputable def vL31_156 : Nat :=
  sevenBlock! L 10765 19 3 1 156 12 vL31_168

private theorem pL31_156 :
    Dense.pack ((L.drop 156).take 12) 10765 19 3 1 vL31_168 = vL31_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_156 : Dense.pack (L.drop 156) 10765 19 3 1 0 = vL31_156 :=
  Dense.suffix (start := 156) (count := 12) qL31_168 pL31_156

private noncomputable def vL31_144 : Nat :=
  sevenBlock! L 10765 19 3 1 144 12 vL31_156

private theorem pL31_144 :
    Dense.pack ((L.drop 144).take 12) 10765 19 3 1 vL31_156 = vL31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_144 : Dense.pack (L.drop 144) 10765 19 3 1 0 = vL31_144 :=
  Dense.suffix (start := 144) (count := 12) qL31_156 pL31_144

private noncomputable def vL31_132 : Nat :=
  sevenBlock! L 10765 19 3 1 132 12 vL31_144

private theorem pL31_132 :
    Dense.pack ((L.drop 132).take 12) 10765 19 3 1 vL31_144 = vL31_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_132 : Dense.pack (L.drop 132) 10765 19 3 1 0 = vL31_132 :=
  Dense.suffix (start := 132) (count := 12) qL31_144 pL31_132

private noncomputable def vL31_120 : Nat :=
  sevenBlock! L 10765 19 3 1 120 12 vL31_132

private theorem pL31_120 :
    Dense.pack ((L.drop 120).take 12) 10765 19 3 1 vL31_132 = vL31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_120 : Dense.pack (L.drop 120) 10765 19 3 1 0 = vL31_120 :=
  Dense.suffix (start := 120) (count := 12) qL31_132 pL31_120

private noncomputable def vL31_108 : Nat :=
  sevenBlock! L 10765 19 3 1 108 12 vL31_120

private theorem pL31_108 :
    Dense.pack ((L.drop 108).take 12) 10765 19 3 1 vL31_120 = vL31_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_108 : Dense.pack (L.drop 108) 10765 19 3 1 0 = vL31_108 :=
  Dense.suffix (start := 108) (count := 12) qL31_120 pL31_108

private noncomputable def vL31_96 : Nat :=
  sevenBlock! L 10765 19 3 1 96 12 vL31_108

private theorem pL31_96 :
    Dense.pack ((L.drop 96).take 12) 10765 19 3 1 vL31_108 = vL31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_96 : Dense.pack (L.drop 96) 10765 19 3 1 0 = vL31_96 :=
  Dense.suffix (start := 96) (count := 12) qL31_108 pL31_96

private noncomputable def vL31_84 : Nat :=
  sevenBlock! L 10765 19 3 1 84 12 vL31_96

private theorem pL31_84 :
    Dense.pack ((L.drop 84).take 12) 10765 19 3 1 vL31_96 = vL31_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_84 : Dense.pack (L.drop 84) 10765 19 3 1 0 = vL31_84 :=
  Dense.suffix (start := 84) (count := 12) qL31_96 pL31_84

private noncomputable def vL31_72 : Nat :=
  sevenBlock! L 10765 19 3 1 72 12 vL31_84

private theorem pL31_72 :
    Dense.pack ((L.drop 72).take 12) 10765 19 3 1 vL31_84 = vL31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_72 : Dense.pack (L.drop 72) 10765 19 3 1 0 = vL31_72 :=
  Dense.suffix (start := 72) (count := 12) qL31_84 pL31_72

private noncomputable def vL31_60 : Nat :=
  sevenBlock! L 10765 19 3 1 60 12 vL31_72

private theorem pL31_60 :
    Dense.pack ((L.drop 60).take 12) 10765 19 3 1 vL31_72 = vL31_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_60 : Dense.pack (L.drop 60) 10765 19 3 1 0 = vL31_60 :=
  Dense.suffix (start := 60) (count := 12) qL31_72 pL31_60

private noncomputable def vL31_48 : Nat :=
  sevenBlock! L 10765 19 3 1 48 12 vL31_60

private theorem pL31_48 :
    Dense.pack ((L.drop 48).take 12) 10765 19 3 1 vL31_60 = vL31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_48 : Dense.pack (L.drop 48) 10765 19 3 1 0 = vL31_48 :=
  Dense.suffix (start := 48) (count := 12) qL31_60 pL31_48

private noncomputable def vL31_36 : Nat :=
  sevenBlock! L 10765 19 3 1 36 12 vL31_48

private theorem pL31_36 :
    Dense.pack ((L.drop 36).take 12) 10765 19 3 1 vL31_48 = vL31_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_36 : Dense.pack (L.drop 36) 10765 19 3 1 0 = vL31_36 :=
  Dense.suffix (start := 36) (count := 12) qL31_48 pL31_36

private noncomputable def vL31_24 : Nat :=
  sevenBlock! L 10765 19 3 1 24 12 vL31_36

private theorem pL31_24 :
    Dense.pack ((L.drop 24).take 12) 10765 19 3 1 vL31_36 = vL31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_24 : Dense.pack (L.drop 24) 10765 19 3 1 0 = vL31_24 :=
  Dense.suffix (start := 24) (count := 12) qL31_36 pL31_24

private noncomputable def vL31_12 : Nat :=
  sevenBlock! L 10765 19 3 1 12 12 vL31_24

private theorem pL31_12 :
    Dense.pack ((L.drop 12).take 12) 10765 19 3 1 vL31_24 = vL31_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_12 : Dense.pack (L.drop 12) 10765 19 3 1 0 = vL31_12 :=
  Dense.suffix (start := 12) (count := 12) qL31_24 pL31_12

private noncomputable def result31 : Nat :=
  sevenBlock! L 10765 19 3 1 0 12 vL31_12

private theorem pL31_0 :
    Dense.pack (L.take 12) 10765 19 3 1 vL31_12 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_0 : Dense.pack L 10765 19 3 1 0 = result31 :=
  Dense.first (count := 12) qL31_12 pL31_0

private noncomputable def vR31_192 : Nat :=
  sevenBlock! R 10765 19 3 1 192 3 0

private theorem qR31_192 : Dense.pack (R.drop 192) 10765 19 3 1 0 = vR31_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR31_180 : Nat :=
  sevenBlock! R 10765 19 3 1 180 12 vR31_192

private theorem pR31_180 :
    Dense.pack ((R.drop 180).take 12) 10765 19 3 1 vR31_192 = vR31_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_180 : Dense.pack (R.drop 180) 10765 19 3 1 0 = vR31_180 :=
  Dense.suffix (start := 180) (count := 12) qR31_192 pR31_180

private noncomputable def vR31_168 : Nat :=
  sevenBlock! R 10765 19 3 1 168 12 vR31_180

private theorem pR31_168 :
    Dense.pack ((R.drop 168).take 12) 10765 19 3 1 vR31_180 = vR31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_168 : Dense.pack (R.drop 168) 10765 19 3 1 0 = vR31_168 :=
  Dense.suffix (start := 168) (count := 12) qR31_180 pR31_168

private noncomputable def vR31_156 : Nat :=
  sevenBlock! R 10765 19 3 1 156 12 vR31_168

private theorem pR31_156 :
    Dense.pack ((R.drop 156).take 12) 10765 19 3 1 vR31_168 = vR31_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_156 : Dense.pack (R.drop 156) 10765 19 3 1 0 = vR31_156 :=
  Dense.suffix (start := 156) (count := 12) qR31_168 pR31_156

private noncomputable def vR31_144 : Nat :=
  sevenBlock! R 10765 19 3 1 144 12 vR31_156

private theorem pR31_144 :
    Dense.pack ((R.drop 144).take 12) 10765 19 3 1 vR31_156 = vR31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_144 : Dense.pack (R.drop 144) 10765 19 3 1 0 = vR31_144 :=
  Dense.suffix (start := 144) (count := 12) qR31_156 pR31_144

private noncomputable def vR31_132 : Nat :=
  sevenBlock! R 10765 19 3 1 132 12 vR31_144

private theorem pR31_132 :
    Dense.pack ((R.drop 132).take 12) 10765 19 3 1 vR31_144 = vR31_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_132 : Dense.pack (R.drop 132) 10765 19 3 1 0 = vR31_132 :=
  Dense.suffix (start := 132) (count := 12) qR31_144 pR31_132

private noncomputable def vR31_120 : Nat :=
  sevenBlock! R 10765 19 3 1 120 12 vR31_132

private theorem pR31_120 :
    Dense.pack ((R.drop 120).take 12) 10765 19 3 1 vR31_132 = vR31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_120 : Dense.pack (R.drop 120) 10765 19 3 1 0 = vR31_120 :=
  Dense.suffix (start := 120) (count := 12) qR31_132 pR31_120

private noncomputable def vR31_108 : Nat :=
  sevenBlock! R 10765 19 3 1 108 12 vR31_120

private theorem pR31_108 :
    Dense.pack ((R.drop 108).take 12) 10765 19 3 1 vR31_120 = vR31_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_108 : Dense.pack (R.drop 108) 10765 19 3 1 0 = vR31_108 :=
  Dense.suffix (start := 108) (count := 12) qR31_120 pR31_108

private noncomputable def vR31_96 : Nat :=
  sevenBlock! R 10765 19 3 1 96 12 vR31_108

private theorem pR31_96 :
    Dense.pack ((R.drop 96).take 12) 10765 19 3 1 vR31_108 = vR31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_96 : Dense.pack (R.drop 96) 10765 19 3 1 0 = vR31_96 :=
  Dense.suffix (start := 96) (count := 12) qR31_108 pR31_96

private noncomputable def vR31_84 : Nat :=
  sevenBlock! R 10765 19 3 1 84 12 vR31_96

private theorem pR31_84 :
    Dense.pack ((R.drop 84).take 12) 10765 19 3 1 vR31_96 = vR31_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_84 : Dense.pack (R.drop 84) 10765 19 3 1 0 = vR31_84 :=
  Dense.suffix (start := 84) (count := 12) qR31_96 pR31_84

private noncomputable def vR31_72 : Nat :=
  sevenBlock! R 10765 19 3 1 72 12 vR31_84

private theorem pR31_72 :
    Dense.pack ((R.drop 72).take 12) 10765 19 3 1 vR31_84 = vR31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_72 : Dense.pack (R.drop 72) 10765 19 3 1 0 = vR31_72 :=
  Dense.suffix (start := 72) (count := 12) qR31_84 pR31_72

private noncomputable def vR31_60 : Nat :=
  sevenBlock! R 10765 19 3 1 60 12 vR31_72

private theorem pR31_60 :
    Dense.pack ((R.drop 60).take 12) 10765 19 3 1 vR31_72 = vR31_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_60 : Dense.pack (R.drop 60) 10765 19 3 1 0 = vR31_60 :=
  Dense.suffix (start := 60) (count := 12) qR31_72 pR31_60

private noncomputable def vR31_48 : Nat :=
  sevenBlock! R 10765 19 3 1 48 12 vR31_60

private theorem pR31_48 :
    Dense.pack ((R.drop 48).take 12) 10765 19 3 1 vR31_60 = vR31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_48 : Dense.pack (R.drop 48) 10765 19 3 1 0 = vR31_48 :=
  Dense.suffix (start := 48) (count := 12) qR31_60 pR31_48

private noncomputable def vR31_36 : Nat :=
  sevenBlock! R 10765 19 3 1 36 12 vR31_48

private theorem pR31_36 :
    Dense.pack ((R.drop 36).take 12) 10765 19 3 1 vR31_48 = vR31_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_36 : Dense.pack (R.drop 36) 10765 19 3 1 0 = vR31_36 :=
  Dense.suffix (start := 36) (count := 12) qR31_48 pR31_36

private noncomputable def vR31_24 : Nat :=
  sevenBlock! R 10765 19 3 1 24 12 vR31_36

private theorem pR31_24 :
    Dense.pack ((R.drop 24).take 12) 10765 19 3 1 vR31_36 = vR31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_24 : Dense.pack (R.drop 24) 10765 19 3 1 0 = vR31_24 :=
  Dense.suffix (start := 24) (count := 12) qR31_36 pR31_24

private noncomputable def vR31_12 : Nat :=
  sevenBlock! R 10765 19 3 1 12 12 vR31_24

private theorem pR31_12 :
    Dense.pack ((R.drop 12).take 12) 10765 19 3 1 vR31_24 = vR31_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_12 : Dense.pack (R.drop 12) 10765 19 3 1 0 = vR31_12 :=
  Dense.suffix (start := 12) (count := 12) qR31_24 pR31_12

private theorem pR31_0 :
    Dense.pack (R.take 12) 10765 19 3 1 vR31_12 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_0 : Dense.pack R 10765 19 3 1 0 = result31 :=
  Dense.first (count := 12) qR31_12 pR31_0

theorem lightA31 : Dense.widePack L 10765 19 3 1 0 = Dense.widePack R 10765 19 3 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL31_0,qR31_0]

end Erdos699.Peaks.Eight.Ord0341.P194
