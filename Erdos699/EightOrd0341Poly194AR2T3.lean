module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (2, 3) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL23_192 : Nat :=
  sevenBlock! L 10765 43 2 3 192 3 0

private theorem qL23_192 : Dense.pack (L.drop 192) 10765 43 2 3 0 = vL23_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL23_184 : Nat :=
  sevenBlock! L 10765 43 2 3 184 8 vL23_192

private theorem pL23_184 :
    Dense.pack ((L.drop 184).take 8) 10765 43 2 3 vL23_192 = vL23_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_184 : Dense.pack (L.drop 184) 10765 43 2 3 0 = vL23_184 :=
  Dense.suffix (start := 184) (count := 8) qL23_192 pL23_184

private noncomputable def vL23_176 : Nat :=
  sevenBlock! L 10765 43 2 3 176 8 vL23_184

private theorem pL23_176 :
    Dense.pack ((L.drop 176).take 8) 10765 43 2 3 vL23_184 = vL23_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_176 : Dense.pack (L.drop 176) 10765 43 2 3 0 = vL23_176 :=
  Dense.suffix (start := 176) (count := 8) qL23_184 pL23_176

private noncomputable def vL23_168 : Nat :=
  sevenBlock! L 10765 43 2 3 168 8 vL23_176

private theorem pL23_168 :
    Dense.pack ((L.drop 168).take 8) 10765 43 2 3 vL23_176 = vL23_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_168 : Dense.pack (L.drop 168) 10765 43 2 3 0 = vL23_168 :=
  Dense.suffix (start := 168) (count := 8) qL23_176 pL23_168

private noncomputable def vL23_160 : Nat :=
  sevenBlock! L 10765 43 2 3 160 8 vL23_168

private theorem pL23_160 :
    Dense.pack ((L.drop 160).take 8) 10765 43 2 3 vL23_168 = vL23_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_160 : Dense.pack (L.drop 160) 10765 43 2 3 0 = vL23_160 :=
  Dense.suffix (start := 160) (count := 8) qL23_168 pL23_160

private noncomputable def vL23_152 : Nat :=
  sevenBlock! L 10765 43 2 3 152 8 vL23_160

private theorem pL23_152 :
    Dense.pack ((L.drop 152).take 8) 10765 43 2 3 vL23_160 = vL23_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_152 : Dense.pack (L.drop 152) 10765 43 2 3 0 = vL23_152 :=
  Dense.suffix (start := 152) (count := 8) qL23_160 pL23_152

private noncomputable def vL23_144 : Nat :=
  sevenBlock! L 10765 43 2 3 144 8 vL23_152

private theorem pL23_144 :
    Dense.pack ((L.drop 144).take 8) 10765 43 2 3 vL23_152 = vL23_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_144 : Dense.pack (L.drop 144) 10765 43 2 3 0 = vL23_144 :=
  Dense.suffix (start := 144) (count := 8) qL23_152 pL23_144

private noncomputable def vL23_136 : Nat :=
  sevenBlock! L 10765 43 2 3 136 8 vL23_144

private theorem pL23_136 :
    Dense.pack ((L.drop 136).take 8) 10765 43 2 3 vL23_144 = vL23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_136 : Dense.pack (L.drop 136) 10765 43 2 3 0 = vL23_136 :=
  Dense.suffix (start := 136) (count := 8) qL23_144 pL23_136

private noncomputable def vL23_128 : Nat :=
  sevenBlock! L 10765 43 2 3 128 8 vL23_136

private theorem pL23_128 :
    Dense.pack ((L.drop 128).take 8) 10765 43 2 3 vL23_136 = vL23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_128 : Dense.pack (L.drop 128) 10765 43 2 3 0 = vL23_128 :=
  Dense.suffix (start := 128) (count := 8) qL23_136 pL23_128

private noncomputable def vL23_120 : Nat :=
  sevenBlock! L 10765 43 2 3 120 8 vL23_128

private theorem pL23_120 :
    Dense.pack ((L.drop 120).take 8) 10765 43 2 3 vL23_128 = vL23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_120 : Dense.pack (L.drop 120) 10765 43 2 3 0 = vL23_120 :=
  Dense.suffix (start := 120) (count := 8) qL23_128 pL23_120

private noncomputable def vL23_112 : Nat :=
  sevenBlock! L 10765 43 2 3 112 8 vL23_120

private theorem pL23_112 :
    Dense.pack ((L.drop 112).take 8) 10765 43 2 3 vL23_120 = vL23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_112 : Dense.pack (L.drop 112) 10765 43 2 3 0 = vL23_112 :=
  Dense.suffix (start := 112) (count := 8) qL23_120 pL23_112

private noncomputable def vL23_104 : Nat :=
  sevenBlock! L 10765 43 2 3 104 8 vL23_112

private theorem pL23_104 :
    Dense.pack ((L.drop 104).take 8) 10765 43 2 3 vL23_112 = vL23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_104 : Dense.pack (L.drop 104) 10765 43 2 3 0 = vL23_104 :=
  Dense.suffix (start := 104) (count := 8) qL23_112 pL23_104

private noncomputable def vL23_96 : Nat :=
  sevenBlock! L 10765 43 2 3 96 8 vL23_104

private theorem pL23_96 :
    Dense.pack ((L.drop 96).take 8) 10765 43 2 3 vL23_104 = vL23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_96 : Dense.pack (L.drop 96) 10765 43 2 3 0 = vL23_96 :=
  Dense.suffix (start := 96) (count := 8) qL23_104 pL23_96

private noncomputable def vL23_88 : Nat :=
  sevenBlock! L 10765 43 2 3 88 8 vL23_96

private theorem pL23_88 :
    Dense.pack ((L.drop 88).take 8) 10765 43 2 3 vL23_96 = vL23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_88 : Dense.pack (L.drop 88) 10765 43 2 3 0 = vL23_88 :=
  Dense.suffix (start := 88) (count := 8) qL23_96 pL23_88

private noncomputable def vL23_80 : Nat :=
  sevenBlock! L 10765 43 2 3 80 8 vL23_88

private theorem pL23_80 :
    Dense.pack ((L.drop 80).take 8) 10765 43 2 3 vL23_88 = vL23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_80 : Dense.pack (L.drop 80) 10765 43 2 3 0 = vL23_80 :=
  Dense.suffix (start := 80) (count := 8) qL23_88 pL23_80

private noncomputable def vL23_72 : Nat :=
  sevenBlock! L 10765 43 2 3 72 8 vL23_80

private theorem pL23_72 :
    Dense.pack ((L.drop 72).take 8) 10765 43 2 3 vL23_80 = vL23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_72 : Dense.pack (L.drop 72) 10765 43 2 3 0 = vL23_72 :=
  Dense.suffix (start := 72) (count := 8) qL23_80 pL23_72

private noncomputable def vL23_64 : Nat :=
  sevenBlock! L 10765 43 2 3 64 8 vL23_72

private theorem pL23_64 :
    Dense.pack ((L.drop 64).take 8) 10765 43 2 3 vL23_72 = vL23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_64 : Dense.pack (L.drop 64) 10765 43 2 3 0 = vL23_64 :=
  Dense.suffix (start := 64) (count := 8) qL23_72 pL23_64

private noncomputable def vL23_56 : Nat :=
  sevenBlock! L 10765 43 2 3 56 8 vL23_64

private theorem pL23_56 :
    Dense.pack ((L.drop 56).take 8) 10765 43 2 3 vL23_64 = vL23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_56 : Dense.pack (L.drop 56) 10765 43 2 3 0 = vL23_56 :=
  Dense.suffix (start := 56) (count := 8) qL23_64 pL23_56

private noncomputable def vL23_48 : Nat :=
  sevenBlock! L 10765 43 2 3 48 8 vL23_56

private theorem pL23_48 :
    Dense.pack ((L.drop 48).take 8) 10765 43 2 3 vL23_56 = vL23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_48 : Dense.pack (L.drop 48) 10765 43 2 3 0 = vL23_48 :=
  Dense.suffix (start := 48) (count := 8) qL23_56 pL23_48

private noncomputable def vL23_40 : Nat :=
  sevenBlock! L 10765 43 2 3 40 8 vL23_48

private theorem pL23_40 :
    Dense.pack ((L.drop 40).take 8) 10765 43 2 3 vL23_48 = vL23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_40 : Dense.pack (L.drop 40) 10765 43 2 3 0 = vL23_40 :=
  Dense.suffix (start := 40) (count := 8) qL23_48 pL23_40

private noncomputable def vL23_32 : Nat :=
  sevenBlock! L 10765 43 2 3 32 8 vL23_40

private theorem pL23_32 :
    Dense.pack ((L.drop 32).take 8) 10765 43 2 3 vL23_40 = vL23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_32 : Dense.pack (L.drop 32) 10765 43 2 3 0 = vL23_32 :=
  Dense.suffix (start := 32) (count := 8) qL23_40 pL23_32

private noncomputable def vL23_24 : Nat :=
  sevenBlock! L 10765 43 2 3 24 8 vL23_32

private theorem pL23_24 :
    Dense.pack ((L.drop 24).take 8) 10765 43 2 3 vL23_32 = vL23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_24 : Dense.pack (L.drop 24) 10765 43 2 3 0 = vL23_24 :=
  Dense.suffix (start := 24) (count := 8) qL23_32 pL23_24

private noncomputable def vL23_16 : Nat :=
  sevenBlock! L 10765 43 2 3 16 8 vL23_24

private theorem pL23_16 :
    Dense.pack ((L.drop 16).take 8) 10765 43 2 3 vL23_24 = vL23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_16 : Dense.pack (L.drop 16) 10765 43 2 3 0 = vL23_16 :=
  Dense.suffix (start := 16) (count := 8) qL23_24 pL23_16

private noncomputable def vL23_8 : Nat :=
  sevenBlock! L 10765 43 2 3 8 8 vL23_16

private theorem pL23_8 :
    Dense.pack ((L.drop 8).take 8) 10765 43 2 3 vL23_16 = vL23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_8 : Dense.pack (L.drop 8) 10765 43 2 3 0 = vL23_8 :=
  Dense.suffix (start := 8) (count := 8) qL23_16 pL23_8

private noncomputable def result23 : Nat :=
  sevenBlock! L 10765 43 2 3 0 8 vL23_8

private theorem pL23_0 :
    Dense.pack (L.take 8) 10765 43 2 3 vL23_8 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_0 : Dense.pack L 10765 43 2 3 0 = result23 :=
  Dense.first (count := 8) qL23_8 pL23_0

private noncomputable def vR23_192 : Nat :=
  sevenBlock! R 10765 43 2 3 192 3 0

private theorem qR23_192 : Dense.pack (R.drop 192) 10765 43 2 3 0 = vR23_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR23_184 : Nat :=
  sevenBlock! R 10765 43 2 3 184 8 vR23_192

private theorem pR23_184 :
    Dense.pack ((R.drop 184).take 8) 10765 43 2 3 vR23_192 = vR23_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_184 : Dense.pack (R.drop 184) 10765 43 2 3 0 = vR23_184 :=
  Dense.suffix (start := 184) (count := 8) qR23_192 pR23_184

private noncomputable def vR23_176 : Nat :=
  sevenBlock! R 10765 43 2 3 176 8 vR23_184

private theorem pR23_176 :
    Dense.pack ((R.drop 176).take 8) 10765 43 2 3 vR23_184 = vR23_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_176 : Dense.pack (R.drop 176) 10765 43 2 3 0 = vR23_176 :=
  Dense.suffix (start := 176) (count := 8) qR23_184 pR23_176

private noncomputable def vR23_168 : Nat :=
  sevenBlock! R 10765 43 2 3 168 8 vR23_176

private theorem pR23_168 :
    Dense.pack ((R.drop 168).take 8) 10765 43 2 3 vR23_176 = vR23_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_168 : Dense.pack (R.drop 168) 10765 43 2 3 0 = vR23_168 :=
  Dense.suffix (start := 168) (count := 8) qR23_176 pR23_168

private noncomputable def vR23_160 : Nat :=
  sevenBlock! R 10765 43 2 3 160 8 vR23_168

private theorem pR23_160 :
    Dense.pack ((R.drop 160).take 8) 10765 43 2 3 vR23_168 = vR23_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_160 : Dense.pack (R.drop 160) 10765 43 2 3 0 = vR23_160 :=
  Dense.suffix (start := 160) (count := 8) qR23_168 pR23_160

private noncomputable def vR23_152 : Nat :=
  sevenBlock! R 10765 43 2 3 152 8 vR23_160

private theorem pR23_152 :
    Dense.pack ((R.drop 152).take 8) 10765 43 2 3 vR23_160 = vR23_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_152 : Dense.pack (R.drop 152) 10765 43 2 3 0 = vR23_152 :=
  Dense.suffix (start := 152) (count := 8) qR23_160 pR23_152

private noncomputable def vR23_144 : Nat :=
  sevenBlock! R 10765 43 2 3 144 8 vR23_152

private theorem pR23_144 :
    Dense.pack ((R.drop 144).take 8) 10765 43 2 3 vR23_152 = vR23_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_144 : Dense.pack (R.drop 144) 10765 43 2 3 0 = vR23_144 :=
  Dense.suffix (start := 144) (count := 8) qR23_152 pR23_144

private noncomputable def vR23_136 : Nat :=
  sevenBlock! R 10765 43 2 3 136 8 vR23_144

private theorem pR23_136 :
    Dense.pack ((R.drop 136).take 8) 10765 43 2 3 vR23_144 = vR23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_136 : Dense.pack (R.drop 136) 10765 43 2 3 0 = vR23_136 :=
  Dense.suffix (start := 136) (count := 8) qR23_144 pR23_136

private noncomputable def vR23_128 : Nat :=
  sevenBlock! R 10765 43 2 3 128 8 vR23_136

private theorem pR23_128 :
    Dense.pack ((R.drop 128).take 8) 10765 43 2 3 vR23_136 = vR23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_128 : Dense.pack (R.drop 128) 10765 43 2 3 0 = vR23_128 :=
  Dense.suffix (start := 128) (count := 8) qR23_136 pR23_128

private noncomputable def vR23_120 : Nat :=
  sevenBlock! R 10765 43 2 3 120 8 vR23_128

private theorem pR23_120 :
    Dense.pack ((R.drop 120).take 8) 10765 43 2 3 vR23_128 = vR23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_120 : Dense.pack (R.drop 120) 10765 43 2 3 0 = vR23_120 :=
  Dense.suffix (start := 120) (count := 8) qR23_128 pR23_120

private noncomputable def vR23_112 : Nat :=
  sevenBlock! R 10765 43 2 3 112 8 vR23_120

private theorem pR23_112 :
    Dense.pack ((R.drop 112).take 8) 10765 43 2 3 vR23_120 = vR23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_112 : Dense.pack (R.drop 112) 10765 43 2 3 0 = vR23_112 :=
  Dense.suffix (start := 112) (count := 8) qR23_120 pR23_112

private noncomputable def vR23_104 : Nat :=
  sevenBlock! R 10765 43 2 3 104 8 vR23_112

private theorem pR23_104 :
    Dense.pack ((R.drop 104).take 8) 10765 43 2 3 vR23_112 = vR23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_104 : Dense.pack (R.drop 104) 10765 43 2 3 0 = vR23_104 :=
  Dense.suffix (start := 104) (count := 8) qR23_112 pR23_104

private noncomputable def vR23_96 : Nat :=
  sevenBlock! R 10765 43 2 3 96 8 vR23_104

private theorem pR23_96 :
    Dense.pack ((R.drop 96).take 8) 10765 43 2 3 vR23_104 = vR23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_96 : Dense.pack (R.drop 96) 10765 43 2 3 0 = vR23_96 :=
  Dense.suffix (start := 96) (count := 8) qR23_104 pR23_96

private noncomputable def vR23_88 : Nat :=
  sevenBlock! R 10765 43 2 3 88 8 vR23_96

private theorem pR23_88 :
    Dense.pack ((R.drop 88).take 8) 10765 43 2 3 vR23_96 = vR23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_88 : Dense.pack (R.drop 88) 10765 43 2 3 0 = vR23_88 :=
  Dense.suffix (start := 88) (count := 8) qR23_96 pR23_88

private noncomputable def vR23_80 : Nat :=
  sevenBlock! R 10765 43 2 3 80 8 vR23_88

private theorem pR23_80 :
    Dense.pack ((R.drop 80).take 8) 10765 43 2 3 vR23_88 = vR23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_80 : Dense.pack (R.drop 80) 10765 43 2 3 0 = vR23_80 :=
  Dense.suffix (start := 80) (count := 8) qR23_88 pR23_80

private noncomputable def vR23_72 : Nat :=
  sevenBlock! R 10765 43 2 3 72 8 vR23_80

private theorem pR23_72 :
    Dense.pack ((R.drop 72).take 8) 10765 43 2 3 vR23_80 = vR23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_72 : Dense.pack (R.drop 72) 10765 43 2 3 0 = vR23_72 :=
  Dense.suffix (start := 72) (count := 8) qR23_80 pR23_72

private noncomputable def vR23_64 : Nat :=
  sevenBlock! R 10765 43 2 3 64 8 vR23_72

private theorem pR23_64 :
    Dense.pack ((R.drop 64).take 8) 10765 43 2 3 vR23_72 = vR23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_64 : Dense.pack (R.drop 64) 10765 43 2 3 0 = vR23_64 :=
  Dense.suffix (start := 64) (count := 8) qR23_72 pR23_64

private noncomputable def vR23_56 : Nat :=
  sevenBlock! R 10765 43 2 3 56 8 vR23_64

private theorem pR23_56 :
    Dense.pack ((R.drop 56).take 8) 10765 43 2 3 vR23_64 = vR23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_56 : Dense.pack (R.drop 56) 10765 43 2 3 0 = vR23_56 :=
  Dense.suffix (start := 56) (count := 8) qR23_64 pR23_56

private noncomputable def vR23_48 : Nat :=
  sevenBlock! R 10765 43 2 3 48 8 vR23_56

private theorem pR23_48 :
    Dense.pack ((R.drop 48).take 8) 10765 43 2 3 vR23_56 = vR23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_48 : Dense.pack (R.drop 48) 10765 43 2 3 0 = vR23_48 :=
  Dense.suffix (start := 48) (count := 8) qR23_56 pR23_48

private noncomputable def vR23_40 : Nat :=
  sevenBlock! R 10765 43 2 3 40 8 vR23_48

private theorem pR23_40 :
    Dense.pack ((R.drop 40).take 8) 10765 43 2 3 vR23_48 = vR23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_40 : Dense.pack (R.drop 40) 10765 43 2 3 0 = vR23_40 :=
  Dense.suffix (start := 40) (count := 8) qR23_48 pR23_40

private noncomputable def vR23_32 : Nat :=
  sevenBlock! R 10765 43 2 3 32 8 vR23_40

private theorem pR23_32 :
    Dense.pack ((R.drop 32).take 8) 10765 43 2 3 vR23_40 = vR23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_32 : Dense.pack (R.drop 32) 10765 43 2 3 0 = vR23_32 :=
  Dense.suffix (start := 32) (count := 8) qR23_40 pR23_32

private noncomputable def vR23_24 : Nat :=
  sevenBlock! R 10765 43 2 3 24 8 vR23_32

private theorem pR23_24 :
    Dense.pack ((R.drop 24).take 8) 10765 43 2 3 vR23_32 = vR23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_24 : Dense.pack (R.drop 24) 10765 43 2 3 0 = vR23_24 :=
  Dense.suffix (start := 24) (count := 8) qR23_32 pR23_24

private noncomputable def vR23_16 : Nat :=
  sevenBlock! R 10765 43 2 3 16 8 vR23_24

private theorem pR23_16 :
    Dense.pack ((R.drop 16).take 8) 10765 43 2 3 vR23_24 = vR23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_16 : Dense.pack (R.drop 16) 10765 43 2 3 0 = vR23_16 :=
  Dense.suffix (start := 16) (count := 8) qR23_24 pR23_16

private noncomputable def vR23_8 : Nat :=
  sevenBlock! R 10765 43 2 3 8 8 vR23_16

private theorem pR23_8 :
    Dense.pack ((R.drop 8).take 8) 10765 43 2 3 vR23_16 = vR23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_8 : Dense.pack (R.drop 8) 10765 43 2 3 0 = vR23_8 :=
  Dense.suffix (start := 8) (count := 8) qR23_16 pR23_8

private theorem pR23_0 :
    Dense.pack (R.take 8) 10765 43 2 3 vR23_8 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_0 : Dense.pack R 10765 43 2 3 0 = result23 :=
  Dense.first (count := 8) qR23_8 pR23_0

theorem verifyA23 : Dense.widePack L 10765 43 2 3 0 = Dense.widePack R 10765 43 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL23_0,qR23_0]

end Erdos699.Peaks.Eight.Ord0341.P194
