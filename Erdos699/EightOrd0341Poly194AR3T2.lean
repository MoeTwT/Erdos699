module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (3, 2) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL32_192 : Nat :=
  sevenBlock! L 10765 43 3 2 192 3 0

private theorem qL32_192 : Dense.pack (L.drop 192) 10765 43 3 2 0 = vL32_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL32_184 : Nat :=
  sevenBlock! L 10765 43 3 2 184 8 vL32_192

private theorem pL32_184 :
    Dense.pack ((L.drop 184).take 8) 10765 43 3 2 vL32_192 = vL32_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_184 : Dense.pack (L.drop 184) 10765 43 3 2 0 = vL32_184 :=
  Dense.suffix (start := 184) (count := 8) qL32_192 pL32_184

private noncomputable def vL32_176 : Nat :=
  sevenBlock! L 10765 43 3 2 176 8 vL32_184

private theorem pL32_176 :
    Dense.pack ((L.drop 176).take 8) 10765 43 3 2 vL32_184 = vL32_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_176 : Dense.pack (L.drop 176) 10765 43 3 2 0 = vL32_176 :=
  Dense.suffix (start := 176) (count := 8) qL32_184 pL32_176

private noncomputable def vL32_168 : Nat :=
  sevenBlock! L 10765 43 3 2 168 8 vL32_176

private theorem pL32_168 :
    Dense.pack ((L.drop 168).take 8) 10765 43 3 2 vL32_176 = vL32_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_168 : Dense.pack (L.drop 168) 10765 43 3 2 0 = vL32_168 :=
  Dense.suffix (start := 168) (count := 8) qL32_176 pL32_168

private noncomputable def vL32_160 : Nat :=
  sevenBlock! L 10765 43 3 2 160 8 vL32_168

private theorem pL32_160 :
    Dense.pack ((L.drop 160).take 8) 10765 43 3 2 vL32_168 = vL32_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_160 : Dense.pack (L.drop 160) 10765 43 3 2 0 = vL32_160 :=
  Dense.suffix (start := 160) (count := 8) qL32_168 pL32_160

private noncomputable def vL32_152 : Nat :=
  sevenBlock! L 10765 43 3 2 152 8 vL32_160

private theorem pL32_152 :
    Dense.pack ((L.drop 152).take 8) 10765 43 3 2 vL32_160 = vL32_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_152 : Dense.pack (L.drop 152) 10765 43 3 2 0 = vL32_152 :=
  Dense.suffix (start := 152) (count := 8) qL32_160 pL32_152

private noncomputable def vL32_144 : Nat :=
  sevenBlock! L 10765 43 3 2 144 8 vL32_152

private theorem pL32_144 :
    Dense.pack ((L.drop 144).take 8) 10765 43 3 2 vL32_152 = vL32_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_144 : Dense.pack (L.drop 144) 10765 43 3 2 0 = vL32_144 :=
  Dense.suffix (start := 144) (count := 8) qL32_152 pL32_144

private noncomputable def vL32_136 : Nat :=
  sevenBlock! L 10765 43 3 2 136 8 vL32_144

private theorem pL32_136 :
    Dense.pack ((L.drop 136).take 8) 10765 43 3 2 vL32_144 = vL32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_136 : Dense.pack (L.drop 136) 10765 43 3 2 0 = vL32_136 :=
  Dense.suffix (start := 136) (count := 8) qL32_144 pL32_136

private noncomputable def vL32_128 : Nat :=
  sevenBlock! L 10765 43 3 2 128 8 vL32_136

private theorem pL32_128 :
    Dense.pack ((L.drop 128).take 8) 10765 43 3 2 vL32_136 = vL32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_128 : Dense.pack (L.drop 128) 10765 43 3 2 0 = vL32_128 :=
  Dense.suffix (start := 128) (count := 8) qL32_136 pL32_128

private noncomputable def vL32_120 : Nat :=
  sevenBlock! L 10765 43 3 2 120 8 vL32_128

private theorem pL32_120 :
    Dense.pack ((L.drop 120).take 8) 10765 43 3 2 vL32_128 = vL32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_120 : Dense.pack (L.drop 120) 10765 43 3 2 0 = vL32_120 :=
  Dense.suffix (start := 120) (count := 8) qL32_128 pL32_120

private noncomputable def vL32_112 : Nat :=
  sevenBlock! L 10765 43 3 2 112 8 vL32_120

private theorem pL32_112 :
    Dense.pack ((L.drop 112).take 8) 10765 43 3 2 vL32_120 = vL32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_112 : Dense.pack (L.drop 112) 10765 43 3 2 0 = vL32_112 :=
  Dense.suffix (start := 112) (count := 8) qL32_120 pL32_112

private noncomputable def vL32_104 : Nat :=
  sevenBlock! L 10765 43 3 2 104 8 vL32_112

private theorem pL32_104 :
    Dense.pack ((L.drop 104).take 8) 10765 43 3 2 vL32_112 = vL32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_104 : Dense.pack (L.drop 104) 10765 43 3 2 0 = vL32_104 :=
  Dense.suffix (start := 104) (count := 8) qL32_112 pL32_104

private noncomputable def vL32_96 : Nat :=
  sevenBlock! L 10765 43 3 2 96 8 vL32_104

private theorem pL32_96 :
    Dense.pack ((L.drop 96).take 8) 10765 43 3 2 vL32_104 = vL32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_96 : Dense.pack (L.drop 96) 10765 43 3 2 0 = vL32_96 :=
  Dense.suffix (start := 96) (count := 8) qL32_104 pL32_96

private noncomputable def vL32_88 : Nat :=
  sevenBlock! L 10765 43 3 2 88 8 vL32_96

private theorem pL32_88 :
    Dense.pack ((L.drop 88).take 8) 10765 43 3 2 vL32_96 = vL32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_88 : Dense.pack (L.drop 88) 10765 43 3 2 0 = vL32_88 :=
  Dense.suffix (start := 88) (count := 8) qL32_96 pL32_88

private noncomputable def vL32_80 : Nat :=
  sevenBlock! L 10765 43 3 2 80 8 vL32_88

private theorem pL32_80 :
    Dense.pack ((L.drop 80).take 8) 10765 43 3 2 vL32_88 = vL32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_80 : Dense.pack (L.drop 80) 10765 43 3 2 0 = vL32_80 :=
  Dense.suffix (start := 80) (count := 8) qL32_88 pL32_80

private noncomputable def vL32_72 : Nat :=
  sevenBlock! L 10765 43 3 2 72 8 vL32_80

private theorem pL32_72 :
    Dense.pack ((L.drop 72).take 8) 10765 43 3 2 vL32_80 = vL32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_72 : Dense.pack (L.drop 72) 10765 43 3 2 0 = vL32_72 :=
  Dense.suffix (start := 72) (count := 8) qL32_80 pL32_72

private noncomputable def vL32_64 : Nat :=
  sevenBlock! L 10765 43 3 2 64 8 vL32_72

private theorem pL32_64 :
    Dense.pack ((L.drop 64).take 8) 10765 43 3 2 vL32_72 = vL32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_64 : Dense.pack (L.drop 64) 10765 43 3 2 0 = vL32_64 :=
  Dense.suffix (start := 64) (count := 8) qL32_72 pL32_64

private noncomputable def vL32_56 : Nat :=
  sevenBlock! L 10765 43 3 2 56 8 vL32_64

private theorem pL32_56 :
    Dense.pack ((L.drop 56).take 8) 10765 43 3 2 vL32_64 = vL32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_56 : Dense.pack (L.drop 56) 10765 43 3 2 0 = vL32_56 :=
  Dense.suffix (start := 56) (count := 8) qL32_64 pL32_56

private noncomputable def vL32_48 : Nat :=
  sevenBlock! L 10765 43 3 2 48 8 vL32_56

private theorem pL32_48 :
    Dense.pack ((L.drop 48).take 8) 10765 43 3 2 vL32_56 = vL32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_48 : Dense.pack (L.drop 48) 10765 43 3 2 0 = vL32_48 :=
  Dense.suffix (start := 48) (count := 8) qL32_56 pL32_48

private noncomputable def vL32_40 : Nat :=
  sevenBlock! L 10765 43 3 2 40 8 vL32_48

private theorem pL32_40 :
    Dense.pack ((L.drop 40).take 8) 10765 43 3 2 vL32_48 = vL32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_40 : Dense.pack (L.drop 40) 10765 43 3 2 0 = vL32_40 :=
  Dense.suffix (start := 40) (count := 8) qL32_48 pL32_40

private noncomputable def vL32_32 : Nat :=
  sevenBlock! L 10765 43 3 2 32 8 vL32_40

private theorem pL32_32 :
    Dense.pack ((L.drop 32).take 8) 10765 43 3 2 vL32_40 = vL32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_32 : Dense.pack (L.drop 32) 10765 43 3 2 0 = vL32_32 :=
  Dense.suffix (start := 32) (count := 8) qL32_40 pL32_32

private noncomputable def vL32_24 : Nat :=
  sevenBlock! L 10765 43 3 2 24 8 vL32_32

private theorem pL32_24 :
    Dense.pack ((L.drop 24).take 8) 10765 43 3 2 vL32_32 = vL32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_24 : Dense.pack (L.drop 24) 10765 43 3 2 0 = vL32_24 :=
  Dense.suffix (start := 24) (count := 8) qL32_32 pL32_24

private noncomputable def vL32_16 : Nat :=
  sevenBlock! L 10765 43 3 2 16 8 vL32_24

private theorem pL32_16 :
    Dense.pack ((L.drop 16).take 8) 10765 43 3 2 vL32_24 = vL32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_16 : Dense.pack (L.drop 16) 10765 43 3 2 0 = vL32_16 :=
  Dense.suffix (start := 16) (count := 8) qL32_24 pL32_16

private noncomputable def vL32_8 : Nat :=
  sevenBlock! L 10765 43 3 2 8 8 vL32_16

private theorem pL32_8 :
    Dense.pack ((L.drop 8).take 8) 10765 43 3 2 vL32_16 = vL32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_8 : Dense.pack (L.drop 8) 10765 43 3 2 0 = vL32_8 :=
  Dense.suffix (start := 8) (count := 8) qL32_16 pL32_8

private noncomputable def result32 : Nat :=
  sevenBlock! L 10765 43 3 2 0 8 vL32_8

private theorem pL32_0 :
    Dense.pack (L.take 8) 10765 43 3 2 vL32_8 = result32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_0 : Dense.pack L 10765 43 3 2 0 = result32 :=
  Dense.first (count := 8) qL32_8 pL32_0

private noncomputable def vR32_192 : Nat :=
  sevenBlock! R 10765 43 3 2 192 3 0

private theorem qR32_192 : Dense.pack (R.drop 192) 10765 43 3 2 0 = vR32_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR32_184 : Nat :=
  sevenBlock! R 10765 43 3 2 184 8 vR32_192

private theorem pR32_184 :
    Dense.pack ((R.drop 184).take 8) 10765 43 3 2 vR32_192 = vR32_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_184 : Dense.pack (R.drop 184) 10765 43 3 2 0 = vR32_184 :=
  Dense.suffix (start := 184) (count := 8) qR32_192 pR32_184

private noncomputable def vR32_176 : Nat :=
  sevenBlock! R 10765 43 3 2 176 8 vR32_184

private theorem pR32_176 :
    Dense.pack ((R.drop 176).take 8) 10765 43 3 2 vR32_184 = vR32_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_176 : Dense.pack (R.drop 176) 10765 43 3 2 0 = vR32_176 :=
  Dense.suffix (start := 176) (count := 8) qR32_184 pR32_176

private noncomputable def vR32_168 : Nat :=
  sevenBlock! R 10765 43 3 2 168 8 vR32_176

private theorem pR32_168 :
    Dense.pack ((R.drop 168).take 8) 10765 43 3 2 vR32_176 = vR32_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_168 : Dense.pack (R.drop 168) 10765 43 3 2 0 = vR32_168 :=
  Dense.suffix (start := 168) (count := 8) qR32_176 pR32_168

private noncomputable def vR32_160 : Nat :=
  sevenBlock! R 10765 43 3 2 160 8 vR32_168

private theorem pR32_160 :
    Dense.pack ((R.drop 160).take 8) 10765 43 3 2 vR32_168 = vR32_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_160 : Dense.pack (R.drop 160) 10765 43 3 2 0 = vR32_160 :=
  Dense.suffix (start := 160) (count := 8) qR32_168 pR32_160

private noncomputable def vR32_152 : Nat :=
  sevenBlock! R 10765 43 3 2 152 8 vR32_160

private theorem pR32_152 :
    Dense.pack ((R.drop 152).take 8) 10765 43 3 2 vR32_160 = vR32_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_152 : Dense.pack (R.drop 152) 10765 43 3 2 0 = vR32_152 :=
  Dense.suffix (start := 152) (count := 8) qR32_160 pR32_152

private noncomputable def vR32_144 : Nat :=
  sevenBlock! R 10765 43 3 2 144 8 vR32_152

private theorem pR32_144 :
    Dense.pack ((R.drop 144).take 8) 10765 43 3 2 vR32_152 = vR32_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_144 : Dense.pack (R.drop 144) 10765 43 3 2 0 = vR32_144 :=
  Dense.suffix (start := 144) (count := 8) qR32_152 pR32_144

private noncomputable def vR32_136 : Nat :=
  sevenBlock! R 10765 43 3 2 136 8 vR32_144

private theorem pR32_136 :
    Dense.pack ((R.drop 136).take 8) 10765 43 3 2 vR32_144 = vR32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_136 : Dense.pack (R.drop 136) 10765 43 3 2 0 = vR32_136 :=
  Dense.suffix (start := 136) (count := 8) qR32_144 pR32_136

private noncomputable def vR32_128 : Nat :=
  sevenBlock! R 10765 43 3 2 128 8 vR32_136

private theorem pR32_128 :
    Dense.pack ((R.drop 128).take 8) 10765 43 3 2 vR32_136 = vR32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_128 : Dense.pack (R.drop 128) 10765 43 3 2 0 = vR32_128 :=
  Dense.suffix (start := 128) (count := 8) qR32_136 pR32_128

private noncomputable def vR32_120 : Nat :=
  sevenBlock! R 10765 43 3 2 120 8 vR32_128

private theorem pR32_120 :
    Dense.pack ((R.drop 120).take 8) 10765 43 3 2 vR32_128 = vR32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_120 : Dense.pack (R.drop 120) 10765 43 3 2 0 = vR32_120 :=
  Dense.suffix (start := 120) (count := 8) qR32_128 pR32_120

private noncomputable def vR32_112 : Nat :=
  sevenBlock! R 10765 43 3 2 112 8 vR32_120

private theorem pR32_112 :
    Dense.pack ((R.drop 112).take 8) 10765 43 3 2 vR32_120 = vR32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_112 : Dense.pack (R.drop 112) 10765 43 3 2 0 = vR32_112 :=
  Dense.suffix (start := 112) (count := 8) qR32_120 pR32_112

private noncomputable def vR32_104 : Nat :=
  sevenBlock! R 10765 43 3 2 104 8 vR32_112

private theorem pR32_104 :
    Dense.pack ((R.drop 104).take 8) 10765 43 3 2 vR32_112 = vR32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_104 : Dense.pack (R.drop 104) 10765 43 3 2 0 = vR32_104 :=
  Dense.suffix (start := 104) (count := 8) qR32_112 pR32_104

private noncomputable def vR32_96 : Nat :=
  sevenBlock! R 10765 43 3 2 96 8 vR32_104

private theorem pR32_96 :
    Dense.pack ((R.drop 96).take 8) 10765 43 3 2 vR32_104 = vR32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_96 : Dense.pack (R.drop 96) 10765 43 3 2 0 = vR32_96 :=
  Dense.suffix (start := 96) (count := 8) qR32_104 pR32_96

private noncomputable def vR32_88 : Nat :=
  sevenBlock! R 10765 43 3 2 88 8 vR32_96

private theorem pR32_88 :
    Dense.pack ((R.drop 88).take 8) 10765 43 3 2 vR32_96 = vR32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_88 : Dense.pack (R.drop 88) 10765 43 3 2 0 = vR32_88 :=
  Dense.suffix (start := 88) (count := 8) qR32_96 pR32_88

private noncomputable def vR32_80 : Nat :=
  sevenBlock! R 10765 43 3 2 80 8 vR32_88

private theorem pR32_80 :
    Dense.pack ((R.drop 80).take 8) 10765 43 3 2 vR32_88 = vR32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_80 : Dense.pack (R.drop 80) 10765 43 3 2 0 = vR32_80 :=
  Dense.suffix (start := 80) (count := 8) qR32_88 pR32_80

private noncomputable def vR32_72 : Nat :=
  sevenBlock! R 10765 43 3 2 72 8 vR32_80

private theorem pR32_72 :
    Dense.pack ((R.drop 72).take 8) 10765 43 3 2 vR32_80 = vR32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_72 : Dense.pack (R.drop 72) 10765 43 3 2 0 = vR32_72 :=
  Dense.suffix (start := 72) (count := 8) qR32_80 pR32_72

private noncomputable def vR32_64 : Nat :=
  sevenBlock! R 10765 43 3 2 64 8 vR32_72

private theorem pR32_64 :
    Dense.pack ((R.drop 64).take 8) 10765 43 3 2 vR32_72 = vR32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_64 : Dense.pack (R.drop 64) 10765 43 3 2 0 = vR32_64 :=
  Dense.suffix (start := 64) (count := 8) qR32_72 pR32_64

private noncomputable def vR32_56 : Nat :=
  sevenBlock! R 10765 43 3 2 56 8 vR32_64

private theorem pR32_56 :
    Dense.pack ((R.drop 56).take 8) 10765 43 3 2 vR32_64 = vR32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_56 : Dense.pack (R.drop 56) 10765 43 3 2 0 = vR32_56 :=
  Dense.suffix (start := 56) (count := 8) qR32_64 pR32_56

private noncomputable def vR32_48 : Nat :=
  sevenBlock! R 10765 43 3 2 48 8 vR32_56

private theorem pR32_48 :
    Dense.pack ((R.drop 48).take 8) 10765 43 3 2 vR32_56 = vR32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_48 : Dense.pack (R.drop 48) 10765 43 3 2 0 = vR32_48 :=
  Dense.suffix (start := 48) (count := 8) qR32_56 pR32_48

private noncomputable def vR32_40 : Nat :=
  sevenBlock! R 10765 43 3 2 40 8 vR32_48

private theorem pR32_40 :
    Dense.pack ((R.drop 40).take 8) 10765 43 3 2 vR32_48 = vR32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_40 : Dense.pack (R.drop 40) 10765 43 3 2 0 = vR32_40 :=
  Dense.suffix (start := 40) (count := 8) qR32_48 pR32_40

private noncomputable def vR32_32 : Nat :=
  sevenBlock! R 10765 43 3 2 32 8 vR32_40

private theorem pR32_32 :
    Dense.pack ((R.drop 32).take 8) 10765 43 3 2 vR32_40 = vR32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_32 : Dense.pack (R.drop 32) 10765 43 3 2 0 = vR32_32 :=
  Dense.suffix (start := 32) (count := 8) qR32_40 pR32_32

private noncomputable def vR32_24 : Nat :=
  sevenBlock! R 10765 43 3 2 24 8 vR32_32

private theorem pR32_24 :
    Dense.pack ((R.drop 24).take 8) 10765 43 3 2 vR32_32 = vR32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_24 : Dense.pack (R.drop 24) 10765 43 3 2 0 = vR32_24 :=
  Dense.suffix (start := 24) (count := 8) qR32_32 pR32_24

private noncomputable def vR32_16 : Nat :=
  sevenBlock! R 10765 43 3 2 16 8 vR32_24

private theorem pR32_16 :
    Dense.pack ((R.drop 16).take 8) 10765 43 3 2 vR32_24 = vR32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_16 : Dense.pack (R.drop 16) 10765 43 3 2 0 = vR32_16 :=
  Dense.suffix (start := 16) (count := 8) qR32_24 pR32_16

private noncomputable def vR32_8 : Nat :=
  sevenBlock! R 10765 43 3 2 8 8 vR32_16

private theorem pR32_8 :
    Dense.pack ((R.drop 8).take 8) 10765 43 3 2 vR32_16 = vR32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_8 : Dense.pack (R.drop 8) 10765 43 3 2 0 = vR32_8 :=
  Dense.suffix (start := 8) (count := 8) qR32_16 pR32_8

private theorem pR32_0 :
    Dense.pack (R.take 8) 10765 43 3 2 vR32_8 = result32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_0 : Dense.pack R 10765 43 3 2 0 = result32 :=
  Dense.first (count := 8) qR32_8 pR32_0

theorem verifyA32 : Dense.widePack L 10765 43 3 2 0 = Dense.widePack R 10765 43 3 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL32_0,qR32_0]

end Erdos699.Peaks.Eight.Ord0341.P194
