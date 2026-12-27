module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 0 for the smaller multiplicities of form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL00_192 : Nat :=
  sevenBlock! L 10765 21 0 0 192 3 0

private theorem qL00_192 : Dense.pack (L.drop 192) 10765 21 0 0 0 = vL00_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL00_180 : Nat :=
  sevenBlock! L 10765 21 0 0 180 12 vL00_192

private theorem pL00_180 :
    Dense.pack ((L.drop 180).take 12) 10765 21 0 0 vL00_192 = vL00_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_180 : Dense.pack (L.drop 180) 10765 21 0 0 0 = vL00_180 :=
  Dense.suffix (start := 180) (count := 12) qL00_192 pL00_180

private noncomputable def vL00_168 : Nat :=
  sevenBlock! L 10765 21 0 0 168 12 vL00_180

private theorem pL00_168 :
    Dense.pack ((L.drop 168).take 12) 10765 21 0 0 vL00_180 = vL00_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_168 : Dense.pack (L.drop 168) 10765 21 0 0 0 = vL00_168 :=
  Dense.suffix (start := 168) (count := 12) qL00_180 pL00_168

private noncomputable def vL00_156 : Nat :=
  sevenBlock! L 10765 21 0 0 156 12 vL00_168

private theorem pL00_156 :
    Dense.pack ((L.drop 156).take 12) 10765 21 0 0 vL00_168 = vL00_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_156 : Dense.pack (L.drop 156) 10765 21 0 0 0 = vL00_156 :=
  Dense.suffix (start := 156) (count := 12) qL00_168 pL00_156

private noncomputable def vL00_144 : Nat :=
  sevenBlock! L 10765 21 0 0 144 12 vL00_156

private theorem pL00_144 :
    Dense.pack ((L.drop 144).take 12) 10765 21 0 0 vL00_156 = vL00_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_144 : Dense.pack (L.drop 144) 10765 21 0 0 0 = vL00_144 :=
  Dense.suffix (start := 144) (count := 12) qL00_156 pL00_144

private noncomputable def vL00_132 : Nat :=
  sevenBlock! L 10765 21 0 0 132 12 vL00_144

private theorem pL00_132 :
    Dense.pack ((L.drop 132).take 12) 10765 21 0 0 vL00_144 = vL00_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_132 : Dense.pack (L.drop 132) 10765 21 0 0 0 = vL00_132 :=
  Dense.suffix (start := 132) (count := 12) qL00_144 pL00_132

private noncomputable def vL00_120 : Nat :=
  sevenBlock! L 10765 21 0 0 120 12 vL00_132

private theorem pL00_120 :
    Dense.pack ((L.drop 120).take 12) 10765 21 0 0 vL00_132 = vL00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_120 : Dense.pack (L.drop 120) 10765 21 0 0 0 = vL00_120 :=
  Dense.suffix (start := 120) (count := 12) qL00_132 pL00_120

private noncomputable def vL00_108 : Nat :=
  sevenBlock! L 10765 21 0 0 108 12 vL00_120

private theorem pL00_108 :
    Dense.pack ((L.drop 108).take 12) 10765 21 0 0 vL00_120 = vL00_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_108 : Dense.pack (L.drop 108) 10765 21 0 0 0 = vL00_108 :=
  Dense.suffix (start := 108) (count := 12) qL00_120 pL00_108

private noncomputable def vL00_96 : Nat :=
  sevenBlock! L 10765 21 0 0 96 12 vL00_108

private theorem pL00_96 :
    Dense.pack ((L.drop 96).take 12) 10765 21 0 0 vL00_108 = vL00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_96 : Dense.pack (L.drop 96) 10765 21 0 0 0 = vL00_96 :=
  Dense.suffix (start := 96) (count := 12) qL00_108 pL00_96

private noncomputable def vL00_84 : Nat :=
  sevenBlock! L 10765 21 0 0 84 12 vL00_96

private theorem pL00_84 :
    Dense.pack ((L.drop 84).take 12) 10765 21 0 0 vL00_96 = vL00_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_84 : Dense.pack (L.drop 84) 10765 21 0 0 0 = vL00_84 :=
  Dense.suffix (start := 84) (count := 12) qL00_96 pL00_84

private noncomputable def vL00_72 : Nat :=
  sevenBlock! L 10765 21 0 0 72 12 vL00_84

private theorem pL00_72 :
    Dense.pack ((L.drop 72).take 12) 10765 21 0 0 vL00_84 = vL00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_72 : Dense.pack (L.drop 72) 10765 21 0 0 0 = vL00_72 :=
  Dense.suffix (start := 72) (count := 12) qL00_84 pL00_72

private noncomputable def vL00_60 : Nat :=
  sevenBlock! L 10765 21 0 0 60 12 vL00_72

private theorem pL00_60 :
    Dense.pack ((L.drop 60).take 12) 10765 21 0 0 vL00_72 = vL00_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_60 : Dense.pack (L.drop 60) 10765 21 0 0 0 = vL00_60 :=
  Dense.suffix (start := 60) (count := 12) qL00_72 pL00_60

private noncomputable def vL00_48 : Nat :=
  sevenBlock! L 10765 21 0 0 48 12 vL00_60

private theorem pL00_48 :
    Dense.pack ((L.drop 48).take 12) 10765 21 0 0 vL00_60 = vL00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_48 : Dense.pack (L.drop 48) 10765 21 0 0 0 = vL00_48 :=
  Dense.suffix (start := 48) (count := 12) qL00_60 pL00_48

private noncomputable def vL00_36 : Nat :=
  sevenBlock! L 10765 21 0 0 36 12 vL00_48

private theorem pL00_36 :
    Dense.pack ((L.drop 36).take 12) 10765 21 0 0 vL00_48 = vL00_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_36 : Dense.pack (L.drop 36) 10765 21 0 0 0 = vL00_36 :=
  Dense.suffix (start := 36) (count := 12) qL00_48 pL00_36

private noncomputable def vL00_24 : Nat :=
  sevenBlock! L 10765 21 0 0 24 12 vL00_36

private theorem pL00_24 :
    Dense.pack ((L.drop 24).take 12) 10765 21 0 0 vL00_36 = vL00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_24 : Dense.pack (L.drop 24) 10765 21 0 0 0 = vL00_24 :=
  Dense.suffix (start := 24) (count := 12) qL00_36 pL00_24

private noncomputable def vL00_12 : Nat :=
  sevenBlock! L 10765 21 0 0 12 12 vL00_24

private theorem pL00_12 :
    Dense.pack ((L.drop 12).take 12) 10765 21 0 0 vL00_24 = vL00_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_12 : Dense.pack (L.drop 12) 10765 21 0 0 0 = vL00_12 :=
  Dense.suffix (start := 12) (count := 12) qL00_24 pL00_12

private noncomputable def result00 : Nat :=
  sevenBlock! L 10765 21 0 0 0 12 vL00_12

private theorem pL00_0 :
    Dense.pack (L.take 12) 10765 21 0 0 vL00_12 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_0 : Dense.pack L 10765 21 0 0 0 = result00 :=
  Dense.first (count := 12) qL00_12 pL00_0

private noncomputable def vR00_192 : Nat :=
  sevenBlock! R 10765 21 0 0 192 3 0

private theorem qR00_192 : Dense.pack (R.drop 192) 10765 21 0 0 0 = vR00_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR00_180 : Nat :=
  sevenBlock! R 10765 21 0 0 180 12 vR00_192

private theorem pR00_180 :
    Dense.pack ((R.drop 180).take 12) 10765 21 0 0 vR00_192 = vR00_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_180 : Dense.pack (R.drop 180) 10765 21 0 0 0 = vR00_180 :=
  Dense.suffix (start := 180) (count := 12) qR00_192 pR00_180

private noncomputable def vR00_168 : Nat :=
  sevenBlock! R 10765 21 0 0 168 12 vR00_180

private theorem pR00_168 :
    Dense.pack ((R.drop 168).take 12) 10765 21 0 0 vR00_180 = vR00_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_168 : Dense.pack (R.drop 168) 10765 21 0 0 0 = vR00_168 :=
  Dense.suffix (start := 168) (count := 12) qR00_180 pR00_168

private noncomputable def vR00_156 : Nat :=
  sevenBlock! R 10765 21 0 0 156 12 vR00_168

private theorem pR00_156 :
    Dense.pack ((R.drop 156).take 12) 10765 21 0 0 vR00_168 = vR00_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_156 : Dense.pack (R.drop 156) 10765 21 0 0 0 = vR00_156 :=
  Dense.suffix (start := 156) (count := 12) qR00_168 pR00_156

private noncomputable def vR00_144 : Nat :=
  sevenBlock! R 10765 21 0 0 144 12 vR00_156

private theorem pR00_144 :
    Dense.pack ((R.drop 144).take 12) 10765 21 0 0 vR00_156 = vR00_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_144 : Dense.pack (R.drop 144) 10765 21 0 0 0 = vR00_144 :=
  Dense.suffix (start := 144) (count := 12) qR00_156 pR00_144

private noncomputable def vR00_132 : Nat :=
  sevenBlock! R 10765 21 0 0 132 12 vR00_144

private theorem pR00_132 :
    Dense.pack ((R.drop 132).take 12) 10765 21 0 0 vR00_144 = vR00_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_132 : Dense.pack (R.drop 132) 10765 21 0 0 0 = vR00_132 :=
  Dense.suffix (start := 132) (count := 12) qR00_144 pR00_132

private noncomputable def vR00_120 : Nat :=
  sevenBlock! R 10765 21 0 0 120 12 vR00_132

private theorem pR00_120 :
    Dense.pack ((R.drop 120).take 12) 10765 21 0 0 vR00_132 = vR00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_120 : Dense.pack (R.drop 120) 10765 21 0 0 0 = vR00_120 :=
  Dense.suffix (start := 120) (count := 12) qR00_132 pR00_120

private noncomputable def vR00_108 : Nat :=
  sevenBlock! R 10765 21 0 0 108 12 vR00_120

private theorem pR00_108 :
    Dense.pack ((R.drop 108).take 12) 10765 21 0 0 vR00_120 = vR00_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_108 : Dense.pack (R.drop 108) 10765 21 0 0 0 = vR00_108 :=
  Dense.suffix (start := 108) (count := 12) qR00_120 pR00_108

private noncomputable def vR00_96 : Nat :=
  sevenBlock! R 10765 21 0 0 96 12 vR00_108

private theorem pR00_96 :
    Dense.pack ((R.drop 96).take 12) 10765 21 0 0 vR00_108 = vR00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_96 : Dense.pack (R.drop 96) 10765 21 0 0 0 = vR00_96 :=
  Dense.suffix (start := 96) (count := 12) qR00_108 pR00_96

private noncomputable def vR00_84 : Nat :=
  sevenBlock! R 10765 21 0 0 84 12 vR00_96

private theorem pR00_84 :
    Dense.pack ((R.drop 84).take 12) 10765 21 0 0 vR00_96 = vR00_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_84 : Dense.pack (R.drop 84) 10765 21 0 0 0 = vR00_84 :=
  Dense.suffix (start := 84) (count := 12) qR00_96 pR00_84

private noncomputable def vR00_72 : Nat :=
  sevenBlock! R 10765 21 0 0 72 12 vR00_84

private theorem pR00_72 :
    Dense.pack ((R.drop 72).take 12) 10765 21 0 0 vR00_84 = vR00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_72 : Dense.pack (R.drop 72) 10765 21 0 0 0 = vR00_72 :=
  Dense.suffix (start := 72) (count := 12) qR00_84 pR00_72

private noncomputable def vR00_60 : Nat :=
  sevenBlock! R 10765 21 0 0 60 12 vR00_72

private theorem pR00_60 :
    Dense.pack ((R.drop 60).take 12) 10765 21 0 0 vR00_72 = vR00_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_60 : Dense.pack (R.drop 60) 10765 21 0 0 0 = vR00_60 :=
  Dense.suffix (start := 60) (count := 12) qR00_72 pR00_60

private noncomputable def vR00_48 : Nat :=
  sevenBlock! R 10765 21 0 0 48 12 vR00_60

private theorem pR00_48 :
    Dense.pack ((R.drop 48).take 12) 10765 21 0 0 vR00_60 = vR00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_48 : Dense.pack (R.drop 48) 10765 21 0 0 0 = vR00_48 :=
  Dense.suffix (start := 48) (count := 12) qR00_60 pR00_48

private noncomputable def vR00_36 : Nat :=
  sevenBlock! R 10765 21 0 0 36 12 vR00_48

private theorem pR00_36 :
    Dense.pack ((R.drop 36).take 12) 10765 21 0 0 vR00_48 = vR00_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_36 : Dense.pack (R.drop 36) 10765 21 0 0 0 = vR00_36 :=
  Dense.suffix (start := 36) (count := 12) qR00_48 pR00_36

private noncomputable def vR00_24 : Nat :=
  sevenBlock! R 10765 21 0 0 24 12 vR00_36

private theorem pR00_24 :
    Dense.pack ((R.drop 24).take 12) 10765 21 0 0 vR00_36 = vR00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_24 : Dense.pack (R.drop 24) 10765 21 0 0 0 = vR00_24 :=
  Dense.suffix (start := 24) (count := 12) qR00_36 pR00_24

private noncomputable def vR00_12 : Nat :=
  sevenBlock! R 10765 21 0 0 12 12 vR00_24

private theorem pR00_12 :
    Dense.pack ((R.drop 12).take 12) 10765 21 0 0 vR00_24 = vR00_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_12 : Dense.pack (R.drop 12) 10765 21 0 0 0 = vR00_12 :=
  Dense.suffix (start := 12) (count := 12) qR00_24 pR00_12

private theorem pR00_0 :
    Dense.pack (R.take 12) 10765 21 0 0 vR00_12 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_0 : Dense.pack R 10765 21 0 0 0 = result00 :=
  Dense.first (count := 12) qR00_12 pR00_0

theorem lightA00 : Dense.widePack L 10765 21 0 0 0 = Dense.widePack R 10765 21 0 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL00_0,qR00_0]

private noncomputable def vL01_192 : Nat :=
  sevenBlock! L 10765 33 0 1 192 3 0

private theorem qL01_192 : Dense.pack (L.drop 192) 10765 33 0 1 0 = vL01_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL01_184 : Nat :=
  sevenBlock! L 10765 33 0 1 184 8 vL01_192

private theorem pL01_184 :
    Dense.pack ((L.drop 184).take 8) 10765 33 0 1 vL01_192 = vL01_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_184 : Dense.pack (L.drop 184) 10765 33 0 1 0 = vL01_184 :=
  Dense.suffix (start := 184) (count := 8) qL01_192 pL01_184

private noncomputable def vL01_176 : Nat :=
  sevenBlock! L 10765 33 0 1 176 8 vL01_184

private theorem pL01_176 :
    Dense.pack ((L.drop 176).take 8) 10765 33 0 1 vL01_184 = vL01_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_176 : Dense.pack (L.drop 176) 10765 33 0 1 0 = vL01_176 :=
  Dense.suffix (start := 176) (count := 8) qL01_184 pL01_176

private noncomputable def vL01_168 : Nat :=
  sevenBlock! L 10765 33 0 1 168 8 vL01_176

private theorem pL01_168 :
    Dense.pack ((L.drop 168).take 8) 10765 33 0 1 vL01_176 = vL01_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_168 : Dense.pack (L.drop 168) 10765 33 0 1 0 = vL01_168 :=
  Dense.suffix (start := 168) (count := 8) qL01_176 pL01_168

private noncomputable def vL01_160 : Nat :=
  sevenBlock! L 10765 33 0 1 160 8 vL01_168

private theorem pL01_160 :
    Dense.pack ((L.drop 160).take 8) 10765 33 0 1 vL01_168 = vL01_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_160 : Dense.pack (L.drop 160) 10765 33 0 1 0 = vL01_160 :=
  Dense.suffix (start := 160) (count := 8) qL01_168 pL01_160

private noncomputable def vL01_152 : Nat :=
  sevenBlock! L 10765 33 0 1 152 8 vL01_160

private theorem pL01_152 :
    Dense.pack ((L.drop 152).take 8) 10765 33 0 1 vL01_160 = vL01_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_152 : Dense.pack (L.drop 152) 10765 33 0 1 0 = vL01_152 :=
  Dense.suffix (start := 152) (count := 8) qL01_160 pL01_152

private noncomputable def vL01_144 : Nat :=
  sevenBlock! L 10765 33 0 1 144 8 vL01_152

private theorem pL01_144 :
    Dense.pack ((L.drop 144).take 8) 10765 33 0 1 vL01_152 = vL01_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_144 : Dense.pack (L.drop 144) 10765 33 0 1 0 = vL01_144 :=
  Dense.suffix (start := 144) (count := 8) qL01_152 pL01_144

private noncomputable def vL01_136 : Nat :=
  sevenBlock! L 10765 33 0 1 136 8 vL01_144

private theorem pL01_136 :
    Dense.pack ((L.drop 136).take 8) 10765 33 0 1 vL01_144 = vL01_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_136 : Dense.pack (L.drop 136) 10765 33 0 1 0 = vL01_136 :=
  Dense.suffix (start := 136) (count := 8) qL01_144 pL01_136

private noncomputable def vL01_128 : Nat :=
  sevenBlock! L 10765 33 0 1 128 8 vL01_136

private theorem pL01_128 :
    Dense.pack ((L.drop 128).take 8) 10765 33 0 1 vL01_136 = vL01_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_128 : Dense.pack (L.drop 128) 10765 33 0 1 0 = vL01_128 :=
  Dense.suffix (start := 128) (count := 8) qL01_136 pL01_128

private noncomputable def vL01_120 : Nat :=
  sevenBlock! L 10765 33 0 1 120 8 vL01_128

private theorem pL01_120 :
    Dense.pack ((L.drop 120).take 8) 10765 33 0 1 vL01_128 = vL01_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_120 : Dense.pack (L.drop 120) 10765 33 0 1 0 = vL01_120 :=
  Dense.suffix (start := 120) (count := 8) qL01_128 pL01_120

private noncomputable def vL01_112 : Nat :=
  sevenBlock! L 10765 33 0 1 112 8 vL01_120

private theorem pL01_112 :
    Dense.pack ((L.drop 112).take 8) 10765 33 0 1 vL01_120 = vL01_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_112 : Dense.pack (L.drop 112) 10765 33 0 1 0 = vL01_112 :=
  Dense.suffix (start := 112) (count := 8) qL01_120 pL01_112

private noncomputable def vL01_104 : Nat :=
  sevenBlock! L 10765 33 0 1 104 8 vL01_112

private theorem pL01_104 :
    Dense.pack ((L.drop 104).take 8) 10765 33 0 1 vL01_112 = vL01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_104 : Dense.pack (L.drop 104) 10765 33 0 1 0 = vL01_104 :=
  Dense.suffix (start := 104) (count := 8) qL01_112 pL01_104

private noncomputable def vL01_96 : Nat :=
  sevenBlock! L 10765 33 0 1 96 8 vL01_104

private theorem pL01_96 :
    Dense.pack ((L.drop 96).take 8) 10765 33 0 1 vL01_104 = vL01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_96 : Dense.pack (L.drop 96) 10765 33 0 1 0 = vL01_96 :=
  Dense.suffix (start := 96) (count := 8) qL01_104 pL01_96

private noncomputable def vL01_88 : Nat :=
  sevenBlock! L 10765 33 0 1 88 8 vL01_96

private theorem pL01_88 :
    Dense.pack ((L.drop 88).take 8) 10765 33 0 1 vL01_96 = vL01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_88 : Dense.pack (L.drop 88) 10765 33 0 1 0 = vL01_88 :=
  Dense.suffix (start := 88) (count := 8) qL01_96 pL01_88

private noncomputable def vL01_80 : Nat :=
  sevenBlock! L 10765 33 0 1 80 8 vL01_88

private theorem pL01_80 :
    Dense.pack ((L.drop 80).take 8) 10765 33 0 1 vL01_88 = vL01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_80 : Dense.pack (L.drop 80) 10765 33 0 1 0 = vL01_80 :=
  Dense.suffix (start := 80) (count := 8) qL01_88 pL01_80

private noncomputable def vL01_72 : Nat :=
  sevenBlock! L 10765 33 0 1 72 8 vL01_80

private theorem pL01_72 :
    Dense.pack ((L.drop 72).take 8) 10765 33 0 1 vL01_80 = vL01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_72 : Dense.pack (L.drop 72) 10765 33 0 1 0 = vL01_72 :=
  Dense.suffix (start := 72) (count := 8) qL01_80 pL01_72

private noncomputable def vL01_64 : Nat :=
  sevenBlock! L 10765 33 0 1 64 8 vL01_72

private theorem pL01_64 :
    Dense.pack ((L.drop 64).take 8) 10765 33 0 1 vL01_72 = vL01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_64 : Dense.pack (L.drop 64) 10765 33 0 1 0 = vL01_64 :=
  Dense.suffix (start := 64) (count := 8) qL01_72 pL01_64

private noncomputable def vL01_56 : Nat :=
  sevenBlock! L 10765 33 0 1 56 8 vL01_64

private theorem pL01_56 :
    Dense.pack ((L.drop 56).take 8) 10765 33 0 1 vL01_64 = vL01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_56 : Dense.pack (L.drop 56) 10765 33 0 1 0 = vL01_56 :=
  Dense.suffix (start := 56) (count := 8) qL01_64 pL01_56

private noncomputable def vL01_48 : Nat :=
  sevenBlock! L 10765 33 0 1 48 8 vL01_56

private theorem pL01_48 :
    Dense.pack ((L.drop 48).take 8) 10765 33 0 1 vL01_56 = vL01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_48 : Dense.pack (L.drop 48) 10765 33 0 1 0 = vL01_48 :=
  Dense.suffix (start := 48) (count := 8) qL01_56 pL01_48

private noncomputable def vL01_40 : Nat :=
  sevenBlock! L 10765 33 0 1 40 8 vL01_48

private theorem pL01_40 :
    Dense.pack ((L.drop 40).take 8) 10765 33 0 1 vL01_48 = vL01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_40 : Dense.pack (L.drop 40) 10765 33 0 1 0 = vL01_40 :=
  Dense.suffix (start := 40) (count := 8) qL01_48 pL01_40

private noncomputable def vL01_32 : Nat :=
  sevenBlock! L 10765 33 0 1 32 8 vL01_40

private theorem pL01_32 :
    Dense.pack ((L.drop 32).take 8) 10765 33 0 1 vL01_40 = vL01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_32 : Dense.pack (L.drop 32) 10765 33 0 1 0 = vL01_32 :=
  Dense.suffix (start := 32) (count := 8) qL01_40 pL01_32

private noncomputable def vL01_24 : Nat :=
  sevenBlock! L 10765 33 0 1 24 8 vL01_32

private theorem pL01_24 :
    Dense.pack ((L.drop 24).take 8) 10765 33 0 1 vL01_32 = vL01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_24 : Dense.pack (L.drop 24) 10765 33 0 1 0 = vL01_24 :=
  Dense.suffix (start := 24) (count := 8) qL01_32 pL01_24

private noncomputable def vL01_16 : Nat :=
  sevenBlock! L 10765 33 0 1 16 8 vL01_24

private theorem pL01_16 :
    Dense.pack ((L.drop 16).take 8) 10765 33 0 1 vL01_24 = vL01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_16 : Dense.pack (L.drop 16) 10765 33 0 1 0 = vL01_16 :=
  Dense.suffix (start := 16) (count := 8) qL01_24 pL01_16

private noncomputable def vL01_8 : Nat :=
  sevenBlock! L 10765 33 0 1 8 8 vL01_16

private theorem pL01_8 :
    Dense.pack ((L.drop 8).take 8) 10765 33 0 1 vL01_16 = vL01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_8 : Dense.pack (L.drop 8) 10765 33 0 1 0 = vL01_8 :=
  Dense.suffix (start := 8) (count := 8) qL01_16 pL01_8

private noncomputable def result01 : Nat :=
  sevenBlock! L 10765 33 0 1 0 8 vL01_8

private theorem pL01_0 :
    Dense.pack (L.take 8) 10765 33 0 1 vL01_8 = result01 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_0 : Dense.pack L 10765 33 0 1 0 = result01 :=
  Dense.first (count := 8) qL01_8 pL01_0

private noncomputable def vR01_192 : Nat :=
  sevenBlock! R 10765 33 0 1 192 3 0

private theorem qR01_192 : Dense.pack (R.drop 192) 10765 33 0 1 0 = vR01_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR01_184 : Nat :=
  sevenBlock! R 10765 33 0 1 184 8 vR01_192

private theorem pR01_184 :
    Dense.pack ((R.drop 184).take 8) 10765 33 0 1 vR01_192 = vR01_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_184 : Dense.pack (R.drop 184) 10765 33 0 1 0 = vR01_184 :=
  Dense.suffix (start := 184) (count := 8) qR01_192 pR01_184

private noncomputable def vR01_176 : Nat :=
  sevenBlock! R 10765 33 0 1 176 8 vR01_184

private theorem pR01_176 :
    Dense.pack ((R.drop 176).take 8) 10765 33 0 1 vR01_184 = vR01_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_176 : Dense.pack (R.drop 176) 10765 33 0 1 0 = vR01_176 :=
  Dense.suffix (start := 176) (count := 8) qR01_184 pR01_176

private noncomputable def vR01_168 : Nat :=
  sevenBlock! R 10765 33 0 1 168 8 vR01_176

private theorem pR01_168 :
    Dense.pack ((R.drop 168).take 8) 10765 33 0 1 vR01_176 = vR01_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_168 : Dense.pack (R.drop 168) 10765 33 0 1 0 = vR01_168 :=
  Dense.suffix (start := 168) (count := 8) qR01_176 pR01_168

private noncomputable def vR01_160 : Nat :=
  sevenBlock! R 10765 33 0 1 160 8 vR01_168

private theorem pR01_160 :
    Dense.pack ((R.drop 160).take 8) 10765 33 0 1 vR01_168 = vR01_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_160 : Dense.pack (R.drop 160) 10765 33 0 1 0 = vR01_160 :=
  Dense.suffix (start := 160) (count := 8) qR01_168 pR01_160

private noncomputable def vR01_152 : Nat :=
  sevenBlock! R 10765 33 0 1 152 8 vR01_160

private theorem pR01_152 :
    Dense.pack ((R.drop 152).take 8) 10765 33 0 1 vR01_160 = vR01_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_152 : Dense.pack (R.drop 152) 10765 33 0 1 0 = vR01_152 :=
  Dense.suffix (start := 152) (count := 8) qR01_160 pR01_152

private noncomputable def vR01_144 : Nat :=
  sevenBlock! R 10765 33 0 1 144 8 vR01_152

private theorem pR01_144 :
    Dense.pack ((R.drop 144).take 8) 10765 33 0 1 vR01_152 = vR01_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_144 : Dense.pack (R.drop 144) 10765 33 0 1 0 = vR01_144 :=
  Dense.suffix (start := 144) (count := 8) qR01_152 pR01_144

private noncomputable def vR01_136 : Nat :=
  sevenBlock! R 10765 33 0 1 136 8 vR01_144

private theorem pR01_136 :
    Dense.pack ((R.drop 136).take 8) 10765 33 0 1 vR01_144 = vR01_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_136 : Dense.pack (R.drop 136) 10765 33 0 1 0 = vR01_136 :=
  Dense.suffix (start := 136) (count := 8) qR01_144 pR01_136

private noncomputable def vR01_128 : Nat :=
  sevenBlock! R 10765 33 0 1 128 8 vR01_136

private theorem pR01_128 :
    Dense.pack ((R.drop 128).take 8) 10765 33 0 1 vR01_136 = vR01_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_128 : Dense.pack (R.drop 128) 10765 33 0 1 0 = vR01_128 :=
  Dense.suffix (start := 128) (count := 8) qR01_136 pR01_128

private noncomputable def vR01_120 : Nat :=
  sevenBlock! R 10765 33 0 1 120 8 vR01_128

private theorem pR01_120 :
    Dense.pack ((R.drop 120).take 8) 10765 33 0 1 vR01_128 = vR01_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_120 : Dense.pack (R.drop 120) 10765 33 0 1 0 = vR01_120 :=
  Dense.suffix (start := 120) (count := 8) qR01_128 pR01_120

private noncomputable def vR01_112 : Nat :=
  sevenBlock! R 10765 33 0 1 112 8 vR01_120

private theorem pR01_112 :
    Dense.pack ((R.drop 112).take 8) 10765 33 0 1 vR01_120 = vR01_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_112 : Dense.pack (R.drop 112) 10765 33 0 1 0 = vR01_112 :=
  Dense.suffix (start := 112) (count := 8) qR01_120 pR01_112

private noncomputable def vR01_104 : Nat :=
  sevenBlock! R 10765 33 0 1 104 8 vR01_112

private theorem pR01_104 :
    Dense.pack ((R.drop 104).take 8) 10765 33 0 1 vR01_112 = vR01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_104 : Dense.pack (R.drop 104) 10765 33 0 1 0 = vR01_104 :=
  Dense.suffix (start := 104) (count := 8) qR01_112 pR01_104

private noncomputable def vR01_96 : Nat :=
  sevenBlock! R 10765 33 0 1 96 8 vR01_104

private theorem pR01_96 :
    Dense.pack ((R.drop 96).take 8) 10765 33 0 1 vR01_104 = vR01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_96 : Dense.pack (R.drop 96) 10765 33 0 1 0 = vR01_96 :=
  Dense.suffix (start := 96) (count := 8) qR01_104 pR01_96

private noncomputable def vR01_88 : Nat :=
  sevenBlock! R 10765 33 0 1 88 8 vR01_96

private theorem pR01_88 :
    Dense.pack ((R.drop 88).take 8) 10765 33 0 1 vR01_96 = vR01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_88 : Dense.pack (R.drop 88) 10765 33 0 1 0 = vR01_88 :=
  Dense.suffix (start := 88) (count := 8) qR01_96 pR01_88

private noncomputable def vR01_80 : Nat :=
  sevenBlock! R 10765 33 0 1 80 8 vR01_88

private theorem pR01_80 :
    Dense.pack ((R.drop 80).take 8) 10765 33 0 1 vR01_88 = vR01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_80 : Dense.pack (R.drop 80) 10765 33 0 1 0 = vR01_80 :=
  Dense.suffix (start := 80) (count := 8) qR01_88 pR01_80

private noncomputable def vR01_72 : Nat :=
  sevenBlock! R 10765 33 0 1 72 8 vR01_80

private theorem pR01_72 :
    Dense.pack ((R.drop 72).take 8) 10765 33 0 1 vR01_80 = vR01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_72 : Dense.pack (R.drop 72) 10765 33 0 1 0 = vR01_72 :=
  Dense.suffix (start := 72) (count := 8) qR01_80 pR01_72

private noncomputable def vR01_64 : Nat :=
  sevenBlock! R 10765 33 0 1 64 8 vR01_72

private theorem pR01_64 :
    Dense.pack ((R.drop 64).take 8) 10765 33 0 1 vR01_72 = vR01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_64 : Dense.pack (R.drop 64) 10765 33 0 1 0 = vR01_64 :=
  Dense.suffix (start := 64) (count := 8) qR01_72 pR01_64

private noncomputable def vR01_56 : Nat :=
  sevenBlock! R 10765 33 0 1 56 8 vR01_64

private theorem pR01_56 :
    Dense.pack ((R.drop 56).take 8) 10765 33 0 1 vR01_64 = vR01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_56 : Dense.pack (R.drop 56) 10765 33 0 1 0 = vR01_56 :=
  Dense.suffix (start := 56) (count := 8) qR01_64 pR01_56

private noncomputable def vR01_48 : Nat :=
  sevenBlock! R 10765 33 0 1 48 8 vR01_56

private theorem pR01_48 :
    Dense.pack ((R.drop 48).take 8) 10765 33 0 1 vR01_56 = vR01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_48 : Dense.pack (R.drop 48) 10765 33 0 1 0 = vR01_48 :=
  Dense.suffix (start := 48) (count := 8) qR01_56 pR01_48

private noncomputable def vR01_40 : Nat :=
  sevenBlock! R 10765 33 0 1 40 8 vR01_48

private theorem pR01_40 :
    Dense.pack ((R.drop 40).take 8) 10765 33 0 1 vR01_48 = vR01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_40 : Dense.pack (R.drop 40) 10765 33 0 1 0 = vR01_40 :=
  Dense.suffix (start := 40) (count := 8) qR01_48 pR01_40

private noncomputable def vR01_32 : Nat :=
  sevenBlock! R 10765 33 0 1 32 8 vR01_40

private theorem pR01_32 :
    Dense.pack ((R.drop 32).take 8) 10765 33 0 1 vR01_40 = vR01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_32 : Dense.pack (R.drop 32) 10765 33 0 1 0 = vR01_32 :=
  Dense.suffix (start := 32) (count := 8) qR01_40 pR01_32

private noncomputable def vR01_24 : Nat :=
  sevenBlock! R 10765 33 0 1 24 8 vR01_32

private theorem pR01_24 :
    Dense.pack ((R.drop 24).take 8) 10765 33 0 1 vR01_32 = vR01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_24 : Dense.pack (R.drop 24) 10765 33 0 1 0 = vR01_24 :=
  Dense.suffix (start := 24) (count := 8) qR01_32 pR01_24

private noncomputable def vR01_16 : Nat :=
  sevenBlock! R 10765 33 0 1 16 8 vR01_24

private theorem pR01_16 :
    Dense.pack ((R.drop 16).take 8) 10765 33 0 1 vR01_24 = vR01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_16 : Dense.pack (R.drop 16) 10765 33 0 1 0 = vR01_16 :=
  Dense.suffix (start := 16) (count := 8) qR01_24 pR01_16

private noncomputable def vR01_8 : Nat :=
  sevenBlock! R 10765 33 0 1 8 8 vR01_16

private theorem pR01_8 :
    Dense.pack ((R.drop 8).take 8) 10765 33 0 1 vR01_16 = vR01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_8 : Dense.pack (R.drop 8) 10765 33 0 1 0 = vR01_8 :=
  Dense.suffix (start := 8) (count := 8) qR01_16 pR01_8

private theorem pR01_0 :
    Dense.pack (R.take 8) 10765 33 0 1 vR01_8 = result01 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_0 : Dense.pack R 10765 33 0 1 0 = result01 :=
  Dense.first (count := 8) qR01_8 pR01_0

theorem lightA01 : Dense.widePack L 10765 33 0 1 0 = Dense.widePack R 10765 33 0 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL01_0,qR01_0]

private noncomputable def vL03_192 : Nat :=
  sevenBlock! L 10765 23 0 3 192 3 0

private theorem qL03_192 : Dense.pack (L.drop 192) 10765 23 0 3 0 = vL03_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL03_184 : Nat :=
  sevenBlock! L 10765 23 0 3 184 8 vL03_192

private theorem pL03_184 :
    Dense.pack ((L.drop 184).take 8) 10765 23 0 3 vL03_192 = vL03_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_184 : Dense.pack (L.drop 184) 10765 23 0 3 0 = vL03_184 :=
  Dense.suffix (start := 184) (count := 8) qL03_192 pL03_184

private noncomputable def vL03_176 : Nat :=
  sevenBlock! L 10765 23 0 3 176 8 vL03_184

private theorem pL03_176 :
    Dense.pack ((L.drop 176).take 8) 10765 23 0 3 vL03_184 = vL03_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_176 : Dense.pack (L.drop 176) 10765 23 0 3 0 = vL03_176 :=
  Dense.suffix (start := 176) (count := 8) qL03_184 pL03_176

private noncomputable def vL03_168 : Nat :=
  sevenBlock! L 10765 23 0 3 168 8 vL03_176

private theorem pL03_168 :
    Dense.pack ((L.drop 168).take 8) 10765 23 0 3 vL03_176 = vL03_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_168 : Dense.pack (L.drop 168) 10765 23 0 3 0 = vL03_168 :=
  Dense.suffix (start := 168) (count := 8) qL03_176 pL03_168

private noncomputable def vL03_160 : Nat :=
  sevenBlock! L 10765 23 0 3 160 8 vL03_168

private theorem pL03_160 :
    Dense.pack ((L.drop 160).take 8) 10765 23 0 3 vL03_168 = vL03_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_160 : Dense.pack (L.drop 160) 10765 23 0 3 0 = vL03_160 :=
  Dense.suffix (start := 160) (count := 8) qL03_168 pL03_160

private noncomputable def vL03_152 : Nat :=
  sevenBlock! L 10765 23 0 3 152 8 vL03_160

private theorem pL03_152 :
    Dense.pack ((L.drop 152).take 8) 10765 23 0 3 vL03_160 = vL03_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_152 : Dense.pack (L.drop 152) 10765 23 0 3 0 = vL03_152 :=
  Dense.suffix (start := 152) (count := 8) qL03_160 pL03_152

private noncomputable def vL03_144 : Nat :=
  sevenBlock! L 10765 23 0 3 144 8 vL03_152

private theorem pL03_144 :
    Dense.pack ((L.drop 144).take 8) 10765 23 0 3 vL03_152 = vL03_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_144 : Dense.pack (L.drop 144) 10765 23 0 3 0 = vL03_144 :=
  Dense.suffix (start := 144) (count := 8) qL03_152 pL03_144

private noncomputable def vL03_136 : Nat :=
  sevenBlock! L 10765 23 0 3 136 8 vL03_144

private theorem pL03_136 :
    Dense.pack ((L.drop 136).take 8) 10765 23 0 3 vL03_144 = vL03_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_136 : Dense.pack (L.drop 136) 10765 23 0 3 0 = vL03_136 :=
  Dense.suffix (start := 136) (count := 8) qL03_144 pL03_136

private noncomputable def vL03_128 : Nat :=
  sevenBlock! L 10765 23 0 3 128 8 vL03_136

private theorem pL03_128 :
    Dense.pack ((L.drop 128).take 8) 10765 23 0 3 vL03_136 = vL03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_128 : Dense.pack (L.drop 128) 10765 23 0 3 0 = vL03_128 :=
  Dense.suffix (start := 128) (count := 8) qL03_136 pL03_128

private noncomputable def vL03_120 : Nat :=
  sevenBlock! L 10765 23 0 3 120 8 vL03_128

private theorem pL03_120 :
    Dense.pack ((L.drop 120).take 8) 10765 23 0 3 vL03_128 = vL03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_120 : Dense.pack (L.drop 120) 10765 23 0 3 0 = vL03_120 :=
  Dense.suffix (start := 120) (count := 8) qL03_128 pL03_120

private noncomputable def vL03_112 : Nat :=
  sevenBlock! L 10765 23 0 3 112 8 vL03_120

private theorem pL03_112 :
    Dense.pack ((L.drop 112).take 8) 10765 23 0 3 vL03_120 = vL03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_112 : Dense.pack (L.drop 112) 10765 23 0 3 0 = vL03_112 :=
  Dense.suffix (start := 112) (count := 8) qL03_120 pL03_112

private noncomputable def vL03_104 : Nat :=
  sevenBlock! L 10765 23 0 3 104 8 vL03_112

private theorem pL03_104 :
    Dense.pack ((L.drop 104).take 8) 10765 23 0 3 vL03_112 = vL03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_104 : Dense.pack (L.drop 104) 10765 23 0 3 0 = vL03_104 :=
  Dense.suffix (start := 104) (count := 8) qL03_112 pL03_104

private noncomputable def vL03_96 : Nat :=
  sevenBlock! L 10765 23 0 3 96 8 vL03_104

private theorem pL03_96 :
    Dense.pack ((L.drop 96).take 8) 10765 23 0 3 vL03_104 = vL03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_96 : Dense.pack (L.drop 96) 10765 23 0 3 0 = vL03_96 :=
  Dense.suffix (start := 96) (count := 8) qL03_104 pL03_96

private noncomputable def vL03_88 : Nat :=
  sevenBlock! L 10765 23 0 3 88 8 vL03_96

private theorem pL03_88 :
    Dense.pack ((L.drop 88).take 8) 10765 23 0 3 vL03_96 = vL03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_88 : Dense.pack (L.drop 88) 10765 23 0 3 0 = vL03_88 :=
  Dense.suffix (start := 88) (count := 8) qL03_96 pL03_88

private noncomputable def vL03_80 : Nat :=
  sevenBlock! L 10765 23 0 3 80 8 vL03_88

private theorem pL03_80 :
    Dense.pack ((L.drop 80).take 8) 10765 23 0 3 vL03_88 = vL03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_80 : Dense.pack (L.drop 80) 10765 23 0 3 0 = vL03_80 :=
  Dense.suffix (start := 80) (count := 8) qL03_88 pL03_80

private noncomputable def vL03_72 : Nat :=
  sevenBlock! L 10765 23 0 3 72 8 vL03_80

private theorem pL03_72 :
    Dense.pack ((L.drop 72).take 8) 10765 23 0 3 vL03_80 = vL03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_72 : Dense.pack (L.drop 72) 10765 23 0 3 0 = vL03_72 :=
  Dense.suffix (start := 72) (count := 8) qL03_80 pL03_72

private noncomputable def vL03_64 : Nat :=
  sevenBlock! L 10765 23 0 3 64 8 vL03_72

private theorem pL03_64 :
    Dense.pack ((L.drop 64).take 8) 10765 23 0 3 vL03_72 = vL03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_64 : Dense.pack (L.drop 64) 10765 23 0 3 0 = vL03_64 :=
  Dense.suffix (start := 64) (count := 8) qL03_72 pL03_64

private noncomputable def vL03_56 : Nat :=
  sevenBlock! L 10765 23 0 3 56 8 vL03_64

private theorem pL03_56 :
    Dense.pack ((L.drop 56).take 8) 10765 23 0 3 vL03_64 = vL03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_56 : Dense.pack (L.drop 56) 10765 23 0 3 0 = vL03_56 :=
  Dense.suffix (start := 56) (count := 8) qL03_64 pL03_56

private noncomputable def vL03_48 : Nat :=
  sevenBlock! L 10765 23 0 3 48 8 vL03_56

private theorem pL03_48 :
    Dense.pack ((L.drop 48).take 8) 10765 23 0 3 vL03_56 = vL03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_48 : Dense.pack (L.drop 48) 10765 23 0 3 0 = vL03_48 :=
  Dense.suffix (start := 48) (count := 8) qL03_56 pL03_48

private noncomputable def vL03_40 : Nat :=
  sevenBlock! L 10765 23 0 3 40 8 vL03_48

private theorem pL03_40 :
    Dense.pack ((L.drop 40).take 8) 10765 23 0 3 vL03_48 = vL03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_40 : Dense.pack (L.drop 40) 10765 23 0 3 0 = vL03_40 :=
  Dense.suffix (start := 40) (count := 8) qL03_48 pL03_40

private noncomputable def vL03_32 : Nat :=
  sevenBlock! L 10765 23 0 3 32 8 vL03_40

private theorem pL03_32 :
    Dense.pack ((L.drop 32).take 8) 10765 23 0 3 vL03_40 = vL03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_32 : Dense.pack (L.drop 32) 10765 23 0 3 0 = vL03_32 :=
  Dense.suffix (start := 32) (count := 8) qL03_40 pL03_32

private noncomputable def vL03_24 : Nat :=
  sevenBlock! L 10765 23 0 3 24 8 vL03_32

private theorem pL03_24 :
    Dense.pack ((L.drop 24).take 8) 10765 23 0 3 vL03_32 = vL03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_24 : Dense.pack (L.drop 24) 10765 23 0 3 0 = vL03_24 :=
  Dense.suffix (start := 24) (count := 8) qL03_32 pL03_24

private noncomputable def vL03_16 : Nat :=
  sevenBlock! L 10765 23 0 3 16 8 vL03_24

private theorem pL03_16 :
    Dense.pack ((L.drop 16).take 8) 10765 23 0 3 vL03_24 = vL03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_16 : Dense.pack (L.drop 16) 10765 23 0 3 0 = vL03_16 :=
  Dense.suffix (start := 16) (count := 8) qL03_24 pL03_16

private noncomputable def vL03_8 : Nat :=
  sevenBlock! L 10765 23 0 3 8 8 vL03_16

private theorem pL03_8 :
    Dense.pack ((L.drop 8).take 8) 10765 23 0 3 vL03_16 = vL03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_8 : Dense.pack (L.drop 8) 10765 23 0 3 0 = vL03_8 :=
  Dense.suffix (start := 8) (count := 8) qL03_16 pL03_8

private noncomputable def result03 : Nat :=
  sevenBlock! L 10765 23 0 3 0 8 vL03_8

private theorem pL03_0 :
    Dense.pack (L.take 8) 10765 23 0 3 vL03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_0 : Dense.pack L 10765 23 0 3 0 = result03 :=
  Dense.first (count := 8) qL03_8 pL03_0

private noncomputable def vR03_192 : Nat :=
  sevenBlock! R 10765 23 0 3 192 3 0

private theorem qR03_192 : Dense.pack (R.drop 192) 10765 23 0 3 0 = vR03_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR03_184 : Nat :=
  sevenBlock! R 10765 23 0 3 184 8 vR03_192

private theorem pR03_184 :
    Dense.pack ((R.drop 184).take 8) 10765 23 0 3 vR03_192 = vR03_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_184 : Dense.pack (R.drop 184) 10765 23 0 3 0 = vR03_184 :=
  Dense.suffix (start := 184) (count := 8) qR03_192 pR03_184

private noncomputable def vR03_176 : Nat :=
  sevenBlock! R 10765 23 0 3 176 8 vR03_184

private theorem pR03_176 :
    Dense.pack ((R.drop 176).take 8) 10765 23 0 3 vR03_184 = vR03_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_176 : Dense.pack (R.drop 176) 10765 23 0 3 0 = vR03_176 :=
  Dense.suffix (start := 176) (count := 8) qR03_184 pR03_176

private noncomputable def vR03_168 : Nat :=
  sevenBlock! R 10765 23 0 3 168 8 vR03_176

private theorem pR03_168 :
    Dense.pack ((R.drop 168).take 8) 10765 23 0 3 vR03_176 = vR03_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_168 : Dense.pack (R.drop 168) 10765 23 0 3 0 = vR03_168 :=
  Dense.suffix (start := 168) (count := 8) qR03_176 pR03_168

private noncomputable def vR03_160 : Nat :=
  sevenBlock! R 10765 23 0 3 160 8 vR03_168

private theorem pR03_160 :
    Dense.pack ((R.drop 160).take 8) 10765 23 0 3 vR03_168 = vR03_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_160 : Dense.pack (R.drop 160) 10765 23 0 3 0 = vR03_160 :=
  Dense.suffix (start := 160) (count := 8) qR03_168 pR03_160

private noncomputable def vR03_152 : Nat :=
  sevenBlock! R 10765 23 0 3 152 8 vR03_160

private theorem pR03_152 :
    Dense.pack ((R.drop 152).take 8) 10765 23 0 3 vR03_160 = vR03_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_152 : Dense.pack (R.drop 152) 10765 23 0 3 0 = vR03_152 :=
  Dense.suffix (start := 152) (count := 8) qR03_160 pR03_152

private noncomputable def vR03_144 : Nat :=
  sevenBlock! R 10765 23 0 3 144 8 vR03_152

private theorem pR03_144 :
    Dense.pack ((R.drop 144).take 8) 10765 23 0 3 vR03_152 = vR03_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_144 : Dense.pack (R.drop 144) 10765 23 0 3 0 = vR03_144 :=
  Dense.suffix (start := 144) (count := 8) qR03_152 pR03_144

private noncomputable def vR03_136 : Nat :=
  sevenBlock! R 10765 23 0 3 136 8 vR03_144

private theorem pR03_136 :
    Dense.pack ((R.drop 136).take 8) 10765 23 0 3 vR03_144 = vR03_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_136 : Dense.pack (R.drop 136) 10765 23 0 3 0 = vR03_136 :=
  Dense.suffix (start := 136) (count := 8) qR03_144 pR03_136

private noncomputable def vR03_128 : Nat :=
  sevenBlock! R 10765 23 0 3 128 8 vR03_136

private theorem pR03_128 :
    Dense.pack ((R.drop 128).take 8) 10765 23 0 3 vR03_136 = vR03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_128 : Dense.pack (R.drop 128) 10765 23 0 3 0 = vR03_128 :=
  Dense.suffix (start := 128) (count := 8) qR03_136 pR03_128

private noncomputable def vR03_120 : Nat :=
  sevenBlock! R 10765 23 0 3 120 8 vR03_128

private theorem pR03_120 :
    Dense.pack ((R.drop 120).take 8) 10765 23 0 3 vR03_128 = vR03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_120 : Dense.pack (R.drop 120) 10765 23 0 3 0 = vR03_120 :=
  Dense.suffix (start := 120) (count := 8) qR03_128 pR03_120

private noncomputable def vR03_112 : Nat :=
  sevenBlock! R 10765 23 0 3 112 8 vR03_120

private theorem pR03_112 :
    Dense.pack ((R.drop 112).take 8) 10765 23 0 3 vR03_120 = vR03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_112 : Dense.pack (R.drop 112) 10765 23 0 3 0 = vR03_112 :=
  Dense.suffix (start := 112) (count := 8) qR03_120 pR03_112

private noncomputable def vR03_104 : Nat :=
  sevenBlock! R 10765 23 0 3 104 8 vR03_112

private theorem pR03_104 :
    Dense.pack ((R.drop 104).take 8) 10765 23 0 3 vR03_112 = vR03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_104 : Dense.pack (R.drop 104) 10765 23 0 3 0 = vR03_104 :=
  Dense.suffix (start := 104) (count := 8) qR03_112 pR03_104

private noncomputable def vR03_96 : Nat :=
  sevenBlock! R 10765 23 0 3 96 8 vR03_104

private theorem pR03_96 :
    Dense.pack ((R.drop 96).take 8) 10765 23 0 3 vR03_104 = vR03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_96 : Dense.pack (R.drop 96) 10765 23 0 3 0 = vR03_96 :=
  Dense.suffix (start := 96) (count := 8) qR03_104 pR03_96

private noncomputable def vR03_88 : Nat :=
  sevenBlock! R 10765 23 0 3 88 8 vR03_96

private theorem pR03_88 :
    Dense.pack ((R.drop 88).take 8) 10765 23 0 3 vR03_96 = vR03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_88 : Dense.pack (R.drop 88) 10765 23 0 3 0 = vR03_88 :=
  Dense.suffix (start := 88) (count := 8) qR03_96 pR03_88

private noncomputable def vR03_80 : Nat :=
  sevenBlock! R 10765 23 0 3 80 8 vR03_88

private theorem pR03_80 :
    Dense.pack ((R.drop 80).take 8) 10765 23 0 3 vR03_88 = vR03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_80 : Dense.pack (R.drop 80) 10765 23 0 3 0 = vR03_80 :=
  Dense.suffix (start := 80) (count := 8) qR03_88 pR03_80

private noncomputable def vR03_72 : Nat :=
  sevenBlock! R 10765 23 0 3 72 8 vR03_80

private theorem pR03_72 :
    Dense.pack ((R.drop 72).take 8) 10765 23 0 3 vR03_80 = vR03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_72 : Dense.pack (R.drop 72) 10765 23 0 3 0 = vR03_72 :=
  Dense.suffix (start := 72) (count := 8) qR03_80 pR03_72

private noncomputable def vR03_64 : Nat :=
  sevenBlock! R 10765 23 0 3 64 8 vR03_72

private theorem pR03_64 :
    Dense.pack ((R.drop 64).take 8) 10765 23 0 3 vR03_72 = vR03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_64 : Dense.pack (R.drop 64) 10765 23 0 3 0 = vR03_64 :=
  Dense.suffix (start := 64) (count := 8) qR03_72 pR03_64

private noncomputable def vR03_56 : Nat :=
  sevenBlock! R 10765 23 0 3 56 8 vR03_64

private theorem pR03_56 :
    Dense.pack ((R.drop 56).take 8) 10765 23 0 3 vR03_64 = vR03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_56 : Dense.pack (R.drop 56) 10765 23 0 3 0 = vR03_56 :=
  Dense.suffix (start := 56) (count := 8) qR03_64 pR03_56

private noncomputable def vR03_48 : Nat :=
  sevenBlock! R 10765 23 0 3 48 8 vR03_56

private theorem pR03_48 :
    Dense.pack ((R.drop 48).take 8) 10765 23 0 3 vR03_56 = vR03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_48 : Dense.pack (R.drop 48) 10765 23 0 3 0 = vR03_48 :=
  Dense.suffix (start := 48) (count := 8) qR03_56 pR03_48

private noncomputable def vR03_40 : Nat :=
  sevenBlock! R 10765 23 0 3 40 8 vR03_48

private theorem pR03_40 :
    Dense.pack ((R.drop 40).take 8) 10765 23 0 3 vR03_48 = vR03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_40 : Dense.pack (R.drop 40) 10765 23 0 3 0 = vR03_40 :=
  Dense.suffix (start := 40) (count := 8) qR03_48 pR03_40

private noncomputable def vR03_32 : Nat :=
  sevenBlock! R 10765 23 0 3 32 8 vR03_40

private theorem pR03_32 :
    Dense.pack ((R.drop 32).take 8) 10765 23 0 3 vR03_40 = vR03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_32 : Dense.pack (R.drop 32) 10765 23 0 3 0 = vR03_32 :=
  Dense.suffix (start := 32) (count := 8) qR03_40 pR03_32

private noncomputable def vR03_24 : Nat :=
  sevenBlock! R 10765 23 0 3 24 8 vR03_32

private theorem pR03_24 :
    Dense.pack ((R.drop 24).take 8) 10765 23 0 3 vR03_32 = vR03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_24 : Dense.pack (R.drop 24) 10765 23 0 3 0 = vR03_24 :=
  Dense.suffix (start := 24) (count := 8) qR03_32 pR03_24

private noncomputable def vR03_16 : Nat :=
  sevenBlock! R 10765 23 0 3 16 8 vR03_24

private theorem pR03_16 :
    Dense.pack ((R.drop 16).take 8) 10765 23 0 3 vR03_24 = vR03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_16 : Dense.pack (R.drop 16) 10765 23 0 3 0 = vR03_16 :=
  Dense.suffix (start := 16) (count := 8) qR03_24 pR03_16

private noncomputable def vR03_8 : Nat :=
  sevenBlock! R 10765 23 0 3 8 8 vR03_16

private theorem pR03_8 :
    Dense.pack ((R.drop 8).take 8) 10765 23 0 3 vR03_16 = vR03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_8 : Dense.pack (R.drop 8) 10765 23 0 3 0 = vR03_8 :=
  Dense.suffix (start := 8) (count := 8) qR03_16 pR03_8

private theorem pR03_0 :
    Dense.pack (R.take 8) 10765 23 0 3 vR03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_0 : Dense.pack R 10765 23 0 3 0 = result03 :=
  Dense.first (count := 8) qR03_8 pR03_0

theorem lightA03 : Dense.widePack L 10765 23 0 3 0 = Dense.widePack R 10765 23 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL03_0,qR03_0]

private noncomputable def vL04_192 : Nat :=
  sevenBlock! L 10765 9 0 4 192 3 0

private theorem qL04_192 : Dense.pack (L.drop 192) 10765 9 0 4 0 = vL04_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL04_180 : Nat :=
  sevenBlock! L 10765 9 0 4 180 12 vL04_192

private theorem pL04_180 :
    Dense.pack ((L.drop 180).take 12) 10765 9 0 4 vL04_192 = vL04_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_180 : Dense.pack (L.drop 180) 10765 9 0 4 0 = vL04_180 :=
  Dense.suffix (start := 180) (count := 12) qL04_192 pL04_180

private noncomputable def vL04_168 : Nat :=
  sevenBlock! L 10765 9 0 4 168 12 vL04_180

private theorem pL04_168 :
    Dense.pack ((L.drop 168).take 12) 10765 9 0 4 vL04_180 = vL04_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_168 : Dense.pack (L.drop 168) 10765 9 0 4 0 = vL04_168 :=
  Dense.suffix (start := 168) (count := 12) qL04_180 pL04_168

private noncomputable def vL04_156 : Nat :=
  sevenBlock! L 10765 9 0 4 156 12 vL04_168

private theorem pL04_156 :
    Dense.pack ((L.drop 156).take 12) 10765 9 0 4 vL04_168 = vL04_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_156 : Dense.pack (L.drop 156) 10765 9 0 4 0 = vL04_156 :=
  Dense.suffix (start := 156) (count := 12) qL04_168 pL04_156

private noncomputable def vL04_144 : Nat :=
  sevenBlock! L 10765 9 0 4 144 12 vL04_156

private theorem pL04_144 :
    Dense.pack ((L.drop 144).take 12) 10765 9 0 4 vL04_156 = vL04_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_144 : Dense.pack (L.drop 144) 10765 9 0 4 0 = vL04_144 :=
  Dense.suffix (start := 144) (count := 12) qL04_156 pL04_144

private noncomputable def vL04_132 : Nat :=
  sevenBlock! L 10765 9 0 4 132 12 vL04_144

private theorem pL04_132 :
    Dense.pack ((L.drop 132).take 12) 10765 9 0 4 vL04_144 = vL04_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_132 : Dense.pack (L.drop 132) 10765 9 0 4 0 = vL04_132 :=
  Dense.suffix (start := 132) (count := 12) qL04_144 pL04_132

private noncomputable def vL04_120 : Nat :=
  sevenBlock! L 10765 9 0 4 120 12 vL04_132

private theorem pL04_120 :
    Dense.pack ((L.drop 120).take 12) 10765 9 0 4 vL04_132 = vL04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_120 : Dense.pack (L.drop 120) 10765 9 0 4 0 = vL04_120 :=
  Dense.suffix (start := 120) (count := 12) qL04_132 pL04_120

private noncomputable def vL04_108 : Nat :=
  sevenBlock! L 10765 9 0 4 108 12 vL04_120

private theorem pL04_108 :
    Dense.pack ((L.drop 108).take 12) 10765 9 0 4 vL04_120 = vL04_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_108 : Dense.pack (L.drop 108) 10765 9 0 4 0 = vL04_108 :=
  Dense.suffix (start := 108) (count := 12) qL04_120 pL04_108

private noncomputable def vL04_96 : Nat :=
  sevenBlock! L 10765 9 0 4 96 12 vL04_108

private theorem pL04_96 :
    Dense.pack ((L.drop 96).take 12) 10765 9 0 4 vL04_108 = vL04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_96 : Dense.pack (L.drop 96) 10765 9 0 4 0 = vL04_96 :=
  Dense.suffix (start := 96) (count := 12) qL04_108 pL04_96

private noncomputable def vL04_84 : Nat :=
  sevenBlock! L 10765 9 0 4 84 12 vL04_96

private theorem pL04_84 :
    Dense.pack ((L.drop 84).take 12) 10765 9 0 4 vL04_96 = vL04_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_84 : Dense.pack (L.drop 84) 10765 9 0 4 0 = vL04_84 :=
  Dense.suffix (start := 84) (count := 12) qL04_96 pL04_84

private noncomputable def vL04_72 : Nat :=
  sevenBlock! L 10765 9 0 4 72 12 vL04_84

private theorem pL04_72 :
    Dense.pack ((L.drop 72).take 12) 10765 9 0 4 vL04_84 = vL04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_72 : Dense.pack (L.drop 72) 10765 9 0 4 0 = vL04_72 :=
  Dense.suffix (start := 72) (count := 12) qL04_84 pL04_72

private noncomputable def vL04_60 : Nat :=
  sevenBlock! L 10765 9 0 4 60 12 vL04_72

private theorem pL04_60 :
    Dense.pack ((L.drop 60).take 12) 10765 9 0 4 vL04_72 = vL04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_60 : Dense.pack (L.drop 60) 10765 9 0 4 0 = vL04_60 :=
  Dense.suffix (start := 60) (count := 12) qL04_72 pL04_60

private noncomputable def vL04_48 : Nat :=
  sevenBlock! L 10765 9 0 4 48 12 vL04_60

private theorem pL04_48 :
    Dense.pack ((L.drop 48).take 12) 10765 9 0 4 vL04_60 = vL04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_48 : Dense.pack (L.drop 48) 10765 9 0 4 0 = vL04_48 :=
  Dense.suffix (start := 48) (count := 12) qL04_60 pL04_48

private noncomputable def vL04_36 : Nat :=
  sevenBlock! L 10765 9 0 4 36 12 vL04_48

private theorem pL04_36 :
    Dense.pack ((L.drop 36).take 12) 10765 9 0 4 vL04_48 = vL04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_36 : Dense.pack (L.drop 36) 10765 9 0 4 0 = vL04_36 :=
  Dense.suffix (start := 36) (count := 12) qL04_48 pL04_36

private noncomputable def vL04_24 : Nat :=
  sevenBlock! L 10765 9 0 4 24 12 vL04_36

private theorem pL04_24 :
    Dense.pack ((L.drop 24).take 12) 10765 9 0 4 vL04_36 = vL04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_24 : Dense.pack (L.drop 24) 10765 9 0 4 0 = vL04_24 :=
  Dense.suffix (start := 24) (count := 12) qL04_36 pL04_24

private noncomputable def vL04_12 : Nat :=
  sevenBlock! L 10765 9 0 4 12 12 vL04_24

private theorem pL04_12 :
    Dense.pack ((L.drop 12).take 12) 10765 9 0 4 vL04_24 = vL04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_12 : Dense.pack (L.drop 12) 10765 9 0 4 0 = vL04_12 :=
  Dense.suffix (start := 12) (count := 12) qL04_24 pL04_12

private noncomputable def result04 : Nat :=
  sevenBlock! L 10765 9 0 4 0 12 vL04_12

private theorem pL04_0 :
    Dense.pack (L.take 12) 10765 9 0 4 vL04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_0 : Dense.pack L 10765 9 0 4 0 = result04 :=
  Dense.first (count := 12) qL04_12 pL04_0

private noncomputable def vR04_192 : Nat :=
  sevenBlock! R 10765 9 0 4 192 3 0

private theorem qR04_192 : Dense.pack (R.drop 192) 10765 9 0 4 0 = vR04_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR04_180 : Nat :=
  sevenBlock! R 10765 9 0 4 180 12 vR04_192

private theorem pR04_180 :
    Dense.pack ((R.drop 180).take 12) 10765 9 0 4 vR04_192 = vR04_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_180 : Dense.pack (R.drop 180) 10765 9 0 4 0 = vR04_180 :=
  Dense.suffix (start := 180) (count := 12) qR04_192 pR04_180

private noncomputable def vR04_168 : Nat :=
  sevenBlock! R 10765 9 0 4 168 12 vR04_180

private theorem pR04_168 :
    Dense.pack ((R.drop 168).take 12) 10765 9 0 4 vR04_180 = vR04_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_168 : Dense.pack (R.drop 168) 10765 9 0 4 0 = vR04_168 :=
  Dense.suffix (start := 168) (count := 12) qR04_180 pR04_168

private noncomputable def vR04_156 : Nat :=
  sevenBlock! R 10765 9 0 4 156 12 vR04_168

private theorem pR04_156 :
    Dense.pack ((R.drop 156).take 12) 10765 9 0 4 vR04_168 = vR04_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_156 : Dense.pack (R.drop 156) 10765 9 0 4 0 = vR04_156 :=
  Dense.suffix (start := 156) (count := 12) qR04_168 pR04_156

private noncomputable def vR04_144 : Nat :=
  sevenBlock! R 10765 9 0 4 144 12 vR04_156

private theorem pR04_144 :
    Dense.pack ((R.drop 144).take 12) 10765 9 0 4 vR04_156 = vR04_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_144 : Dense.pack (R.drop 144) 10765 9 0 4 0 = vR04_144 :=
  Dense.suffix (start := 144) (count := 12) qR04_156 pR04_144

private noncomputable def vR04_132 : Nat :=
  sevenBlock! R 10765 9 0 4 132 12 vR04_144

private theorem pR04_132 :
    Dense.pack ((R.drop 132).take 12) 10765 9 0 4 vR04_144 = vR04_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_132 : Dense.pack (R.drop 132) 10765 9 0 4 0 = vR04_132 :=
  Dense.suffix (start := 132) (count := 12) qR04_144 pR04_132

private noncomputable def vR04_120 : Nat :=
  sevenBlock! R 10765 9 0 4 120 12 vR04_132

private theorem pR04_120 :
    Dense.pack ((R.drop 120).take 12) 10765 9 0 4 vR04_132 = vR04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_120 : Dense.pack (R.drop 120) 10765 9 0 4 0 = vR04_120 :=
  Dense.suffix (start := 120) (count := 12) qR04_132 pR04_120

private noncomputable def vR04_108 : Nat :=
  sevenBlock! R 10765 9 0 4 108 12 vR04_120

private theorem pR04_108 :
    Dense.pack ((R.drop 108).take 12) 10765 9 0 4 vR04_120 = vR04_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_108 : Dense.pack (R.drop 108) 10765 9 0 4 0 = vR04_108 :=
  Dense.suffix (start := 108) (count := 12) qR04_120 pR04_108

private noncomputable def vR04_96 : Nat :=
  sevenBlock! R 10765 9 0 4 96 12 vR04_108

private theorem pR04_96 :
    Dense.pack ((R.drop 96).take 12) 10765 9 0 4 vR04_108 = vR04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_96 : Dense.pack (R.drop 96) 10765 9 0 4 0 = vR04_96 :=
  Dense.suffix (start := 96) (count := 12) qR04_108 pR04_96

private noncomputable def vR04_84 : Nat :=
  sevenBlock! R 10765 9 0 4 84 12 vR04_96

private theorem pR04_84 :
    Dense.pack ((R.drop 84).take 12) 10765 9 0 4 vR04_96 = vR04_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_84 : Dense.pack (R.drop 84) 10765 9 0 4 0 = vR04_84 :=
  Dense.suffix (start := 84) (count := 12) qR04_96 pR04_84

private noncomputable def vR04_72 : Nat :=
  sevenBlock! R 10765 9 0 4 72 12 vR04_84

private theorem pR04_72 :
    Dense.pack ((R.drop 72).take 12) 10765 9 0 4 vR04_84 = vR04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_72 : Dense.pack (R.drop 72) 10765 9 0 4 0 = vR04_72 :=
  Dense.suffix (start := 72) (count := 12) qR04_84 pR04_72

private noncomputable def vR04_60 : Nat :=
  sevenBlock! R 10765 9 0 4 60 12 vR04_72

private theorem pR04_60 :
    Dense.pack ((R.drop 60).take 12) 10765 9 0 4 vR04_72 = vR04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_60 : Dense.pack (R.drop 60) 10765 9 0 4 0 = vR04_60 :=
  Dense.suffix (start := 60) (count := 12) qR04_72 pR04_60

private noncomputable def vR04_48 : Nat :=
  sevenBlock! R 10765 9 0 4 48 12 vR04_60

private theorem pR04_48 :
    Dense.pack ((R.drop 48).take 12) 10765 9 0 4 vR04_60 = vR04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_48 : Dense.pack (R.drop 48) 10765 9 0 4 0 = vR04_48 :=
  Dense.suffix (start := 48) (count := 12) qR04_60 pR04_48

private noncomputable def vR04_36 : Nat :=
  sevenBlock! R 10765 9 0 4 36 12 vR04_48

private theorem pR04_36 :
    Dense.pack ((R.drop 36).take 12) 10765 9 0 4 vR04_48 = vR04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_36 : Dense.pack (R.drop 36) 10765 9 0 4 0 = vR04_36 :=
  Dense.suffix (start := 36) (count := 12) qR04_48 pR04_36

private noncomputable def vR04_24 : Nat :=
  sevenBlock! R 10765 9 0 4 24 12 vR04_36

private theorem pR04_24 :
    Dense.pack ((R.drop 24).take 12) 10765 9 0 4 vR04_36 = vR04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_24 : Dense.pack (R.drop 24) 10765 9 0 4 0 = vR04_24 :=
  Dense.suffix (start := 24) (count := 12) qR04_36 pR04_24

private noncomputable def vR04_12 : Nat :=
  sevenBlock! R 10765 9 0 4 12 12 vR04_24

private theorem pR04_12 :
    Dense.pack ((R.drop 12).take 12) 10765 9 0 4 vR04_24 = vR04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_12 : Dense.pack (R.drop 12) 10765 9 0 4 0 = vR04_12 :=
  Dense.suffix (start := 12) (count := 12) qR04_24 pR04_12

private theorem pR04_0 :
    Dense.pack (R.take 12) 10765 9 0 4 vR04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_0 : Dense.pack R 10765 9 0 4 0 = result04 :=
  Dense.first (count := 12) qR04_12 pR04_0

theorem lightA04 : Dense.widePack L 10765 9 0 4 0 = Dense.widePack R 10765 9 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL04_0,qR04_0]

private noncomputable def vL05_192 : Nat :=
  sevenBlock! L 10765 21 0 5 192 3 0

private theorem qL05_192 : Dense.pack (L.drop 192) 10765 21 0 5 0 = vL05_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL05_180 : Nat :=
  sevenBlock! L 10765 21 0 5 180 12 vL05_192

private theorem pL05_180 :
    Dense.pack ((L.drop 180).take 12) 10765 21 0 5 vL05_192 = vL05_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_180 : Dense.pack (L.drop 180) 10765 21 0 5 0 = vL05_180 :=
  Dense.suffix (start := 180) (count := 12) qL05_192 pL05_180

private noncomputable def vL05_168 : Nat :=
  sevenBlock! L 10765 21 0 5 168 12 vL05_180

private theorem pL05_168 :
    Dense.pack ((L.drop 168).take 12) 10765 21 0 5 vL05_180 = vL05_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_168 : Dense.pack (L.drop 168) 10765 21 0 5 0 = vL05_168 :=
  Dense.suffix (start := 168) (count := 12) qL05_180 pL05_168

private noncomputable def vL05_156 : Nat :=
  sevenBlock! L 10765 21 0 5 156 12 vL05_168

private theorem pL05_156 :
    Dense.pack ((L.drop 156).take 12) 10765 21 0 5 vL05_168 = vL05_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_156 : Dense.pack (L.drop 156) 10765 21 0 5 0 = vL05_156 :=
  Dense.suffix (start := 156) (count := 12) qL05_168 pL05_156

private noncomputable def vL05_144 : Nat :=
  sevenBlock! L 10765 21 0 5 144 12 vL05_156

private theorem pL05_144 :
    Dense.pack ((L.drop 144).take 12) 10765 21 0 5 vL05_156 = vL05_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_144 : Dense.pack (L.drop 144) 10765 21 0 5 0 = vL05_144 :=
  Dense.suffix (start := 144) (count := 12) qL05_156 pL05_144

private noncomputable def vL05_132 : Nat :=
  sevenBlock! L 10765 21 0 5 132 12 vL05_144

private theorem pL05_132 :
    Dense.pack ((L.drop 132).take 12) 10765 21 0 5 vL05_144 = vL05_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_132 : Dense.pack (L.drop 132) 10765 21 0 5 0 = vL05_132 :=
  Dense.suffix (start := 132) (count := 12) qL05_144 pL05_132

private noncomputable def vL05_120 : Nat :=
  sevenBlock! L 10765 21 0 5 120 12 vL05_132

private theorem pL05_120 :
    Dense.pack ((L.drop 120).take 12) 10765 21 0 5 vL05_132 = vL05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_120 : Dense.pack (L.drop 120) 10765 21 0 5 0 = vL05_120 :=
  Dense.suffix (start := 120) (count := 12) qL05_132 pL05_120

private noncomputable def vL05_108 : Nat :=
  sevenBlock! L 10765 21 0 5 108 12 vL05_120

private theorem pL05_108 :
    Dense.pack ((L.drop 108).take 12) 10765 21 0 5 vL05_120 = vL05_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_108 : Dense.pack (L.drop 108) 10765 21 0 5 0 = vL05_108 :=
  Dense.suffix (start := 108) (count := 12) qL05_120 pL05_108

private noncomputable def vL05_96 : Nat :=
  sevenBlock! L 10765 21 0 5 96 12 vL05_108

private theorem pL05_96 :
    Dense.pack ((L.drop 96).take 12) 10765 21 0 5 vL05_108 = vL05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_96 : Dense.pack (L.drop 96) 10765 21 0 5 0 = vL05_96 :=
  Dense.suffix (start := 96) (count := 12) qL05_108 pL05_96

private noncomputable def vL05_84 : Nat :=
  sevenBlock! L 10765 21 0 5 84 12 vL05_96

private theorem pL05_84 :
    Dense.pack ((L.drop 84).take 12) 10765 21 0 5 vL05_96 = vL05_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_84 : Dense.pack (L.drop 84) 10765 21 0 5 0 = vL05_84 :=
  Dense.suffix (start := 84) (count := 12) qL05_96 pL05_84

private noncomputable def vL05_72 : Nat :=
  sevenBlock! L 10765 21 0 5 72 12 vL05_84

private theorem pL05_72 :
    Dense.pack ((L.drop 72).take 12) 10765 21 0 5 vL05_84 = vL05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_72 : Dense.pack (L.drop 72) 10765 21 0 5 0 = vL05_72 :=
  Dense.suffix (start := 72) (count := 12) qL05_84 pL05_72

private noncomputable def vL05_60 : Nat :=
  sevenBlock! L 10765 21 0 5 60 12 vL05_72

private theorem pL05_60 :
    Dense.pack ((L.drop 60).take 12) 10765 21 0 5 vL05_72 = vL05_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_60 : Dense.pack (L.drop 60) 10765 21 0 5 0 = vL05_60 :=
  Dense.suffix (start := 60) (count := 12) qL05_72 pL05_60

private noncomputable def vL05_48 : Nat :=
  sevenBlock! L 10765 21 0 5 48 12 vL05_60

private theorem pL05_48 :
    Dense.pack ((L.drop 48).take 12) 10765 21 0 5 vL05_60 = vL05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_48 : Dense.pack (L.drop 48) 10765 21 0 5 0 = vL05_48 :=
  Dense.suffix (start := 48) (count := 12) qL05_60 pL05_48

private noncomputable def vL05_36 : Nat :=
  sevenBlock! L 10765 21 0 5 36 12 vL05_48

private theorem pL05_36 :
    Dense.pack ((L.drop 36).take 12) 10765 21 0 5 vL05_48 = vL05_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_36 : Dense.pack (L.drop 36) 10765 21 0 5 0 = vL05_36 :=
  Dense.suffix (start := 36) (count := 12) qL05_48 pL05_36

private noncomputable def vL05_24 : Nat :=
  sevenBlock! L 10765 21 0 5 24 12 vL05_36

private theorem pL05_24 :
    Dense.pack ((L.drop 24).take 12) 10765 21 0 5 vL05_36 = vL05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_24 : Dense.pack (L.drop 24) 10765 21 0 5 0 = vL05_24 :=
  Dense.suffix (start := 24) (count := 12) qL05_36 pL05_24

private noncomputable def vL05_12 : Nat :=
  sevenBlock! L 10765 21 0 5 12 12 vL05_24

private theorem pL05_12 :
    Dense.pack ((L.drop 12).take 12) 10765 21 0 5 vL05_24 = vL05_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_12 : Dense.pack (L.drop 12) 10765 21 0 5 0 = vL05_12 :=
  Dense.suffix (start := 12) (count := 12) qL05_24 pL05_12

private noncomputable def result05 : Nat :=
  sevenBlock! L 10765 21 0 5 0 12 vL05_12

private theorem pL05_0 :
    Dense.pack (L.take 12) 10765 21 0 5 vL05_12 = result05 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_0 : Dense.pack L 10765 21 0 5 0 = result05 :=
  Dense.first (count := 12) qL05_12 pL05_0

private noncomputable def vR05_192 : Nat :=
  sevenBlock! R 10765 21 0 5 192 3 0

private theorem qR05_192 : Dense.pack (R.drop 192) 10765 21 0 5 0 = vR05_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR05_180 : Nat :=
  sevenBlock! R 10765 21 0 5 180 12 vR05_192

private theorem pR05_180 :
    Dense.pack ((R.drop 180).take 12) 10765 21 0 5 vR05_192 = vR05_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_180 : Dense.pack (R.drop 180) 10765 21 0 5 0 = vR05_180 :=
  Dense.suffix (start := 180) (count := 12) qR05_192 pR05_180

private noncomputable def vR05_168 : Nat :=
  sevenBlock! R 10765 21 0 5 168 12 vR05_180

private theorem pR05_168 :
    Dense.pack ((R.drop 168).take 12) 10765 21 0 5 vR05_180 = vR05_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_168 : Dense.pack (R.drop 168) 10765 21 0 5 0 = vR05_168 :=
  Dense.suffix (start := 168) (count := 12) qR05_180 pR05_168

private noncomputable def vR05_156 : Nat :=
  sevenBlock! R 10765 21 0 5 156 12 vR05_168

private theorem pR05_156 :
    Dense.pack ((R.drop 156).take 12) 10765 21 0 5 vR05_168 = vR05_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_156 : Dense.pack (R.drop 156) 10765 21 0 5 0 = vR05_156 :=
  Dense.suffix (start := 156) (count := 12) qR05_168 pR05_156

private noncomputable def vR05_144 : Nat :=
  sevenBlock! R 10765 21 0 5 144 12 vR05_156

private theorem pR05_144 :
    Dense.pack ((R.drop 144).take 12) 10765 21 0 5 vR05_156 = vR05_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_144 : Dense.pack (R.drop 144) 10765 21 0 5 0 = vR05_144 :=
  Dense.suffix (start := 144) (count := 12) qR05_156 pR05_144

private noncomputable def vR05_132 : Nat :=
  sevenBlock! R 10765 21 0 5 132 12 vR05_144

private theorem pR05_132 :
    Dense.pack ((R.drop 132).take 12) 10765 21 0 5 vR05_144 = vR05_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_132 : Dense.pack (R.drop 132) 10765 21 0 5 0 = vR05_132 :=
  Dense.suffix (start := 132) (count := 12) qR05_144 pR05_132

private noncomputable def vR05_120 : Nat :=
  sevenBlock! R 10765 21 0 5 120 12 vR05_132

private theorem pR05_120 :
    Dense.pack ((R.drop 120).take 12) 10765 21 0 5 vR05_132 = vR05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_120 : Dense.pack (R.drop 120) 10765 21 0 5 0 = vR05_120 :=
  Dense.suffix (start := 120) (count := 12) qR05_132 pR05_120

private noncomputable def vR05_108 : Nat :=
  sevenBlock! R 10765 21 0 5 108 12 vR05_120

private theorem pR05_108 :
    Dense.pack ((R.drop 108).take 12) 10765 21 0 5 vR05_120 = vR05_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_108 : Dense.pack (R.drop 108) 10765 21 0 5 0 = vR05_108 :=
  Dense.suffix (start := 108) (count := 12) qR05_120 pR05_108

private noncomputable def vR05_96 : Nat :=
  sevenBlock! R 10765 21 0 5 96 12 vR05_108

private theorem pR05_96 :
    Dense.pack ((R.drop 96).take 12) 10765 21 0 5 vR05_108 = vR05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_96 : Dense.pack (R.drop 96) 10765 21 0 5 0 = vR05_96 :=
  Dense.suffix (start := 96) (count := 12) qR05_108 pR05_96

private noncomputable def vR05_84 : Nat :=
  sevenBlock! R 10765 21 0 5 84 12 vR05_96

private theorem pR05_84 :
    Dense.pack ((R.drop 84).take 12) 10765 21 0 5 vR05_96 = vR05_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_84 : Dense.pack (R.drop 84) 10765 21 0 5 0 = vR05_84 :=
  Dense.suffix (start := 84) (count := 12) qR05_96 pR05_84

private noncomputable def vR05_72 : Nat :=
  sevenBlock! R 10765 21 0 5 72 12 vR05_84

private theorem pR05_72 :
    Dense.pack ((R.drop 72).take 12) 10765 21 0 5 vR05_84 = vR05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_72 : Dense.pack (R.drop 72) 10765 21 0 5 0 = vR05_72 :=
  Dense.suffix (start := 72) (count := 12) qR05_84 pR05_72

private noncomputable def vR05_60 : Nat :=
  sevenBlock! R 10765 21 0 5 60 12 vR05_72

private theorem pR05_60 :
    Dense.pack ((R.drop 60).take 12) 10765 21 0 5 vR05_72 = vR05_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_60 : Dense.pack (R.drop 60) 10765 21 0 5 0 = vR05_60 :=
  Dense.suffix (start := 60) (count := 12) qR05_72 pR05_60

private noncomputable def vR05_48 : Nat :=
  sevenBlock! R 10765 21 0 5 48 12 vR05_60

private theorem pR05_48 :
    Dense.pack ((R.drop 48).take 12) 10765 21 0 5 vR05_60 = vR05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_48 : Dense.pack (R.drop 48) 10765 21 0 5 0 = vR05_48 :=
  Dense.suffix (start := 48) (count := 12) qR05_60 pR05_48

private noncomputable def vR05_36 : Nat :=
  sevenBlock! R 10765 21 0 5 36 12 vR05_48

private theorem pR05_36 :
    Dense.pack ((R.drop 36).take 12) 10765 21 0 5 vR05_48 = vR05_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_36 : Dense.pack (R.drop 36) 10765 21 0 5 0 = vR05_36 :=
  Dense.suffix (start := 36) (count := 12) qR05_48 pR05_36

private noncomputable def vR05_24 : Nat :=
  sevenBlock! R 10765 21 0 5 24 12 vR05_36

private theorem pR05_24 :
    Dense.pack ((R.drop 24).take 12) 10765 21 0 5 vR05_36 = vR05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_24 : Dense.pack (R.drop 24) 10765 21 0 5 0 = vR05_24 :=
  Dense.suffix (start := 24) (count := 12) qR05_36 pR05_24

private noncomputable def vR05_12 : Nat :=
  sevenBlock! R 10765 21 0 5 12 12 vR05_24

private theorem pR05_12 :
    Dense.pack ((R.drop 12).take 12) 10765 21 0 5 vR05_24 = vR05_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_12 : Dense.pack (R.drop 12) 10765 21 0 5 0 = vR05_12 :=
  Dense.suffix (start := 12) (count := 12) qR05_24 pR05_12

private theorem pR05_0 :
    Dense.pack (R.take 12) 10765 21 0 5 vR05_12 = result05 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_0 : Dense.pack R 10765 21 0 5 0 = result05 :=
  Dense.first (count := 12) qR05_12 pR05_0

theorem lightA05 : Dense.widePack L 10765 21 0 5 0 = Dense.widePack R 10765 21 0 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL05_0,qR05_0]

private noncomputable def vL06_192 : Nat :=
  sevenBlock! L 10765 12 0 6 192 3 0

private theorem qL06_192 : Dense.pack (L.drop 192) 10765 12 0 6 0 = vL06_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL06_180 : Nat :=
  sevenBlock! L 10765 12 0 6 180 12 vL06_192

private theorem pL06_180 :
    Dense.pack ((L.drop 180).take 12) 10765 12 0 6 vL06_192 = vL06_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_180 : Dense.pack (L.drop 180) 10765 12 0 6 0 = vL06_180 :=
  Dense.suffix (start := 180) (count := 12) qL06_192 pL06_180

private noncomputable def vL06_168 : Nat :=
  sevenBlock! L 10765 12 0 6 168 12 vL06_180

private theorem pL06_168 :
    Dense.pack ((L.drop 168).take 12) 10765 12 0 6 vL06_180 = vL06_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_168 : Dense.pack (L.drop 168) 10765 12 0 6 0 = vL06_168 :=
  Dense.suffix (start := 168) (count := 12) qL06_180 pL06_168

private noncomputable def vL06_156 : Nat :=
  sevenBlock! L 10765 12 0 6 156 12 vL06_168

private theorem pL06_156 :
    Dense.pack ((L.drop 156).take 12) 10765 12 0 6 vL06_168 = vL06_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_156 : Dense.pack (L.drop 156) 10765 12 0 6 0 = vL06_156 :=
  Dense.suffix (start := 156) (count := 12) qL06_168 pL06_156

private noncomputable def vL06_144 : Nat :=
  sevenBlock! L 10765 12 0 6 144 12 vL06_156

private theorem pL06_144 :
    Dense.pack ((L.drop 144).take 12) 10765 12 0 6 vL06_156 = vL06_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_144 : Dense.pack (L.drop 144) 10765 12 0 6 0 = vL06_144 :=
  Dense.suffix (start := 144) (count := 12) qL06_156 pL06_144

private noncomputable def vL06_132 : Nat :=
  sevenBlock! L 10765 12 0 6 132 12 vL06_144

private theorem pL06_132 :
    Dense.pack ((L.drop 132).take 12) 10765 12 0 6 vL06_144 = vL06_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_132 : Dense.pack (L.drop 132) 10765 12 0 6 0 = vL06_132 :=
  Dense.suffix (start := 132) (count := 12) qL06_144 pL06_132

private noncomputable def vL06_120 : Nat :=
  sevenBlock! L 10765 12 0 6 120 12 vL06_132

private theorem pL06_120 :
    Dense.pack ((L.drop 120).take 12) 10765 12 0 6 vL06_132 = vL06_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_120 : Dense.pack (L.drop 120) 10765 12 0 6 0 = vL06_120 :=
  Dense.suffix (start := 120) (count := 12) qL06_132 pL06_120

private noncomputable def vL06_108 : Nat :=
  sevenBlock! L 10765 12 0 6 108 12 vL06_120

private theorem pL06_108 :
    Dense.pack ((L.drop 108).take 12) 10765 12 0 6 vL06_120 = vL06_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_108 : Dense.pack (L.drop 108) 10765 12 0 6 0 = vL06_108 :=
  Dense.suffix (start := 108) (count := 12) qL06_120 pL06_108

private noncomputable def vL06_96 : Nat :=
  sevenBlock! L 10765 12 0 6 96 12 vL06_108

private theorem pL06_96 :
    Dense.pack ((L.drop 96).take 12) 10765 12 0 6 vL06_108 = vL06_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_96 : Dense.pack (L.drop 96) 10765 12 0 6 0 = vL06_96 :=
  Dense.suffix (start := 96) (count := 12) qL06_108 pL06_96

private noncomputable def vL06_84 : Nat :=
  sevenBlock! L 10765 12 0 6 84 12 vL06_96

private theorem pL06_84 :
    Dense.pack ((L.drop 84).take 12) 10765 12 0 6 vL06_96 = vL06_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_84 : Dense.pack (L.drop 84) 10765 12 0 6 0 = vL06_84 :=
  Dense.suffix (start := 84) (count := 12) qL06_96 pL06_84

private noncomputable def vL06_72 : Nat :=
  sevenBlock! L 10765 12 0 6 72 12 vL06_84

private theorem pL06_72 :
    Dense.pack ((L.drop 72).take 12) 10765 12 0 6 vL06_84 = vL06_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_72 : Dense.pack (L.drop 72) 10765 12 0 6 0 = vL06_72 :=
  Dense.suffix (start := 72) (count := 12) qL06_84 pL06_72

private noncomputable def vL06_60 : Nat :=
  sevenBlock! L 10765 12 0 6 60 12 vL06_72

private theorem pL06_60 :
    Dense.pack ((L.drop 60).take 12) 10765 12 0 6 vL06_72 = vL06_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_60 : Dense.pack (L.drop 60) 10765 12 0 6 0 = vL06_60 :=
  Dense.suffix (start := 60) (count := 12) qL06_72 pL06_60

private noncomputable def vL06_48 : Nat :=
  sevenBlock! L 10765 12 0 6 48 12 vL06_60

private theorem pL06_48 :
    Dense.pack ((L.drop 48).take 12) 10765 12 0 6 vL06_60 = vL06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_48 : Dense.pack (L.drop 48) 10765 12 0 6 0 = vL06_48 :=
  Dense.suffix (start := 48) (count := 12) qL06_60 pL06_48

private noncomputable def vL06_36 : Nat :=
  sevenBlock! L 10765 12 0 6 36 12 vL06_48

private theorem pL06_36 :
    Dense.pack ((L.drop 36).take 12) 10765 12 0 6 vL06_48 = vL06_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_36 : Dense.pack (L.drop 36) 10765 12 0 6 0 = vL06_36 :=
  Dense.suffix (start := 36) (count := 12) qL06_48 pL06_36

private noncomputable def vL06_24 : Nat :=
  sevenBlock! L 10765 12 0 6 24 12 vL06_36

private theorem pL06_24 :
    Dense.pack ((L.drop 24).take 12) 10765 12 0 6 vL06_36 = vL06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_24 : Dense.pack (L.drop 24) 10765 12 0 6 0 = vL06_24 :=
  Dense.suffix (start := 24) (count := 12) qL06_36 pL06_24

private noncomputable def vL06_12 : Nat :=
  sevenBlock! L 10765 12 0 6 12 12 vL06_24

private theorem pL06_12 :
    Dense.pack ((L.drop 12).take 12) 10765 12 0 6 vL06_24 = vL06_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_12 : Dense.pack (L.drop 12) 10765 12 0 6 0 = vL06_12 :=
  Dense.suffix (start := 12) (count := 12) qL06_24 pL06_12

private noncomputable def result06 : Nat :=
  sevenBlock! L 10765 12 0 6 0 12 vL06_12

private theorem pL06_0 :
    Dense.pack (L.take 12) 10765 12 0 6 vL06_12 = result06 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_0 : Dense.pack L 10765 12 0 6 0 = result06 :=
  Dense.first (count := 12) qL06_12 pL06_0

private noncomputable def vR06_192 : Nat :=
  sevenBlock! R 10765 12 0 6 192 3 0

private theorem qR06_192 : Dense.pack (R.drop 192) 10765 12 0 6 0 = vR06_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR06_180 : Nat :=
  sevenBlock! R 10765 12 0 6 180 12 vR06_192

private theorem pR06_180 :
    Dense.pack ((R.drop 180).take 12) 10765 12 0 6 vR06_192 = vR06_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_180 : Dense.pack (R.drop 180) 10765 12 0 6 0 = vR06_180 :=
  Dense.suffix (start := 180) (count := 12) qR06_192 pR06_180

private noncomputable def vR06_168 : Nat :=
  sevenBlock! R 10765 12 0 6 168 12 vR06_180

private theorem pR06_168 :
    Dense.pack ((R.drop 168).take 12) 10765 12 0 6 vR06_180 = vR06_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_168 : Dense.pack (R.drop 168) 10765 12 0 6 0 = vR06_168 :=
  Dense.suffix (start := 168) (count := 12) qR06_180 pR06_168

private noncomputable def vR06_156 : Nat :=
  sevenBlock! R 10765 12 0 6 156 12 vR06_168

private theorem pR06_156 :
    Dense.pack ((R.drop 156).take 12) 10765 12 0 6 vR06_168 = vR06_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_156 : Dense.pack (R.drop 156) 10765 12 0 6 0 = vR06_156 :=
  Dense.suffix (start := 156) (count := 12) qR06_168 pR06_156

private noncomputable def vR06_144 : Nat :=
  sevenBlock! R 10765 12 0 6 144 12 vR06_156

private theorem pR06_144 :
    Dense.pack ((R.drop 144).take 12) 10765 12 0 6 vR06_156 = vR06_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_144 : Dense.pack (R.drop 144) 10765 12 0 6 0 = vR06_144 :=
  Dense.suffix (start := 144) (count := 12) qR06_156 pR06_144

private noncomputable def vR06_132 : Nat :=
  sevenBlock! R 10765 12 0 6 132 12 vR06_144

private theorem pR06_132 :
    Dense.pack ((R.drop 132).take 12) 10765 12 0 6 vR06_144 = vR06_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_132 : Dense.pack (R.drop 132) 10765 12 0 6 0 = vR06_132 :=
  Dense.suffix (start := 132) (count := 12) qR06_144 pR06_132

private noncomputable def vR06_120 : Nat :=
  sevenBlock! R 10765 12 0 6 120 12 vR06_132

private theorem pR06_120 :
    Dense.pack ((R.drop 120).take 12) 10765 12 0 6 vR06_132 = vR06_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_120 : Dense.pack (R.drop 120) 10765 12 0 6 0 = vR06_120 :=
  Dense.suffix (start := 120) (count := 12) qR06_132 pR06_120

private noncomputable def vR06_108 : Nat :=
  sevenBlock! R 10765 12 0 6 108 12 vR06_120

private theorem pR06_108 :
    Dense.pack ((R.drop 108).take 12) 10765 12 0 6 vR06_120 = vR06_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_108 : Dense.pack (R.drop 108) 10765 12 0 6 0 = vR06_108 :=
  Dense.suffix (start := 108) (count := 12) qR06_120 pR06_108

private noncomputable def vR06_96 : Nat :=
  sevenBlock! R 10765 12 0 6 96 12 vR06_108

private theorem pR06_96 :
    Dense.pack ((R.drop 96).take 12) 10765 12 0 6 vR06_108 = vR06_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_96 : Dense.pack (R.drop 96) 10765 12 0 6 0 = vR06_96 :=
  Dense.suffix (start := 96) (count := 12) qR06_108 pR06_96

private noncomputable def vR06_84 : Nat :=
  sevenBlock! R 10765 12 0 6 84 12 vR06_96

private theorem pR06_84 :
    Dense.pack ((R.drop 84).take 12) 10765 12 0 6 vR06_96 = vR06_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_84 : Dense.pack (R.drop 84) 10765 12 0 6 0 = vR06_84 :=
  Dense.suffix (start := 84) (count := 12) qR06_96 pR06_84

private noncomputable def vR06_72 : Nat :=
  sevenBlock! R 10765 12 0 6 72 12 vR06_84

private theorem pR06_72 :
    Dense.pack ((R.drop 72).take 12) 10765 12 0 6 vR06_84 = vR06_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_72 : Dense.pack (R.drop 72) 10765 12 0 6 0 = vR06_72 :=
  Dense.suffix (start := 72) (count := 12) qR06_84 pR06_72

private noncomputable def vR06_60 : Nat :=
  sevenBlock! R 10765 12 0 6 60 12 vR06_72

private theorem pR06_60 :
    Dense.pack ((R.drop 60).take 12) 10765 12 0 6 vR06_72 = vR06_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_60 : Dense.pack (R.drop 60) 10765 12 0 6 0 = vR06_60 :=
  Dense.suffix (start := 60) (count := 12) qR06_72 pR06_60

private noncomputable def vR06_48 : Nat :=
  sevenBlock! R 10765 12 0 6 48 12 vR06_60

private theorem pR06_48 :
    Dense.pack ((R.drop 48).take 12) 10765 12 0 6 vR06_60 = vR06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_48 : Dense.pack (R.drop 48) 10765 12 0 6 0 = vR06_48 :=
  Dense.suffix (start := 48) (count := 12) qR06_60 pR06_48

private noncomputable def vR06_36 : Nat :=
  sevenBlock! R 10765 12 0 6 36 12 vR06_48

private theorem pR06_36 :
    Dense.pack ((R.drop 36).take 12) 10765 12 0 6 vR06_48 = vR06_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_36 : Dense.pack (R.drop 36) 10765 12 0 6 0 = vR06_36 :=
  Dense.suffix (start := 36) (count := 12) qR06_48 pR06_36

private noncomputable def vR06_24 : Nat :=
  sevenBlock! R 10765 12 0 6 24 12 vR06_36

private theorem pR06_24 :
    Dense.pack ((R.drop 24).take 12) 10765 12 0 6 vR06_36 = vR06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_24 : Dense.pack (R.drop 24) 10765 12 0 6 0 = vR06_24 :=
  Dense.suffix (start := 24) (count := 12) qR06_36 pR06_24

private noncomputable def vR06_12 : Nat :=
  sevenBlock! R 10765 12 0 6 12 12 vR06_24

private theorem pR06_12 :
    Dense.pack ((R.drop 12).take 12) 10765 12 0 6 vR06_24 = vR06_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_12 : Dense.pack (R.drop 12) 10765 12 0 6 0 = vR06_12 :=
  Dense.suffix (start := 12) (count := 12) qR06_24 pR06_12

private theorem pR06_0 :
    Dense.pack (R.take 12) 10765 12 0 6 vR06_12 = result06 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_0 : Dense.pack R 10765 12 0 6 0 = result06 :=
  Dense.first (count := 12) qR06_12 pR06_0

theorem lightA06 : Dense.widePack L 10765 12 0 6 0 = Dense.widePack R 10765 12 0 6 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL06_0,qR06_0]

private noncomputable def vL07_192 : Nat :=
  sevenBlock! L 10765 5 0 7 192 3 0

private theorem qL07_192 : Dense.pack (L.drop 192) 10765 5 0 7 0 = vL07_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL07_180 : Nat :=
  sevenBlock! L 10765 5 0 7 180 12 vL07_192

private theorem pL07_180 :
    Dense.pack ((L.drop 180).take 12) 10765 5 0 7 vL07_192 = vL07_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_180 : Dense.pack (L.drop 180) 10765 5 0 7 0 = vL07_180 :=
  Dense.suffix (start := 180) (count := 12) qL07_192 pL07_180

private noncomputable def vL07_168 : Nat :=
  sevenBlock! L 10765 5 0 7 168 12 vL07_180

private theorem pL07_168 :
    Dense.pack ((L.drop 168).take 12) 10765 5 0 7 vL07_180 = vL07_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_168 : Dense.pack (L.drop 168) 10765 5 0 7 0 = vL07_168 :=
  Dense.suffix (start := 168) (count := 12) qL07_180 pL07_168

private noncomputable def vL07_156 : Nat :=
  sevenBlock! L 10765 5 0 7 156 12 vL07_168

private theorem pL07_156 :
    Dense.pack ((L.drop 156).take 12) 10765 5 0 7 vL07_168 = vL07_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_156 : Dense.pack (L.drop 156) 10765 5 0 7 0 = vL07_156 :=
  Dense.suffix (start := 156) (count := 12) qL07_168 pL07_156

private noncomputable def vL07_144 : Nat :=
  sevenBlock! L 10765 5 0 7 144 12 vL07_156

private theorem pL07_144 :
    Dense.pack ((L.drop 144).take 12) 10765 5 0 7 vL07_156 = vL07_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_144 : Dense.pack (L.drop 144) 10765 5 0 7 0 = vL07_144 :=
  Dense.suffix (start := 144) (count := 12) qL07_156 pL07_144

private noncomputable def vL07_132 : Nat :=
  sevenBlock! L 10765 5 0 7 132 12 vL07_144

private theorem pL07_132 :
    Dense.pack ((L.drop 132).take 12) 10765 5 0 7 vL07_144 = vL07_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_132 : Dense.pack (L.drop 132) 10765 5 0 7 0 = vL07_132 :=
  Dense.suffix (start := 132) (count := 12) qL07_144 pL07_132

private noncomputable def vL07_120 : Nat :=
  sevenBlock! L 10765 5 0 7 120 12 vL07_132

private theorem pL07_120 :
    Dense.pack ((L.drop 120).take 12) 10765 5 0 7 vL07_132 = vL07_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_120 : Dense.pack (L.drop 120) 10765 5 0 7 0 = vL07_120 :=
  Dense.suffix (start := 120) (count := 12) qL07_132 pL07_120

private noncomputable def vL07_108 : Nat :=
  sevenBlock! L 10765 5 0 7 108 12 vL07_120

private theorem pL07_108 :
    Dense.pack ((L.drop 108).take 12) 10765 5 0 7 vL07_120 = vL07_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_108 : Dense.pack (L.drop 108) 10765 5 0 7 0 = vL07_108 :=
  Dense.suffix (start := 108) (count := 12) qL07_120 pL07_108

private noncomputable def vL07_96 : Nat :=
  sevenBlock! L 10765 5 0 7 96 12 vL07_108

private theorem pL07_96 :
    Dense.pack ((L.drop 96).take 12) 10765 5 0 7 vL07_108 = vL07_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_96 : Dense.pack (L.drop 96) 10765 5 0 7 0 = vL07_96 :=
  Dense.suffix (start := 96) (count := 12) qL07_108 pL07_96

private noncomputable def vL07_84 : Nat :=
  sevenBlock! L 10765 5 0 7 84 12 vL07_96

private theorem pL07_84 :
    Dense.pack ((L.drop 84).take 12) 10765 5 0 7 vL07_96 = vL07_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_84 : Dense.pack (L.drop 84) 10765 5 0 7 0 = vL07_84 :=
  Dense.suffix (start := 84) (count := 12) qL07_96 pL07_84

private noncomputable def vL07_72 : Nat :=
  sevenBlock! L 10765 5 0 7 72 12 vL07_84

private theorem pL07_72 :
    Dense.pack ((L.drop 72).take 12) 10765 5 0 7 vL07_84 = vL07_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_72 : Dense.pack (L.drop 72) 10765 5 0 7 0 = vL07_72 :=
  Dense.suffix (start := 72) (count := 12) qL07_84 pL07_72

private noncomputable def vL07_60 : Nat :=
  sevenBlock! L 10765 5 0 7 60 12 vL07_72

private theorem pL07_60 :
    Dense.pack ((L.drop 60).take 12) 10765 5 0 7 vL07_72 = vL07_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_60 : Dense.pack (L.drop 60) 10765 5 0 7 0 = vL07_60 :=
  Dense.suffix (start := 60) (count := 12) qL07_72 pL07_60

private noncomputable def vL07_48 : Nat :=
  sevenBlock! L 10765 5 0 7 48 12 vL07_60

private theorem pL07_48 :
    Dense.pack ((L.drop 48).take 12) 10765 5 0 7 vL07_60 = vL07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_48 : Dense.pack (L.drop 48) 10765 5 0 7 0 = vL07_48 :=
  Dense.suffix (start := 48) (count := 12) qL07_60 pL07_48

private noncomputable def vL07_36 : Nat :=
  sevenBlock! L 10765 5 0 7 36 12 vL07_48

private theorem pL07_36 :
    Dense.pack ((L.drop 36).take 12) 10765 5 0 7 vL07_48 = vL07_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_36 : Dense.pack (L.drop 36) 10765 5 0 7 0 = vL07_36 :=
  Dense.suffix (start := 36) (count := 12) qL07_48 pL07_36

private noncomputable def vL07_24 : Nat :=
  sevenBlock! L 10765 5 0 7 24 12 vL07_36

private theorem pL07_24 :
    Dense.pack ((L.drop 24).take 12) 10765 5 0 7 vL07_36 = vL07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_24 : Dense.pack (L.drop 24) 10765 5 0 7 0 = vL07_24 :=
  Dense.suffix (start := 24) (count := 12) qL07_36 pL07_24

private noncomputable def vL07_12 : Nat :=
  sevenBlock! L 10765 5 0 7 12 12 vL07_24

private theorem pL07_12 :
    Dense.pack ((L.drop 12).take 12) 10765 5 0 7 vL07_24 = vL07_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_12 : Dense.pack (L.drop 12) 10765 5 0 7 0 = vL07_12 :=
  Dense.suffix (start := 12) (count := 12) qL07_24 pL07_12

private noncomputable def result07 : Nat :=
  sevenBlock! L 10765 5 0 7 0 12 vL07_12

private theorem pL07_0 :
    Dense.pack (L.take 12) 10765 5 0 7 vL07_12 = result07 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_0 : Dense.pack L 10765 5 0 7 0 = result07 :=
  Dense.first (count := 12) qL07_12 pL07_0

private noncomputable def vR07_192 : Nat :=
  sevenBlock! R 10765 5 0 7 192 3 0

private theorem qR07_192 : Dense.pack (R.drop 192) 10765 5 0 7 0 = vR07_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR07_180 : Nat :=
  sevenBlock! R 10765 5 0 7 180 12 vR07_192

private theorem pR07_180 :
    Dense.pack ((R.drop 180).take 12) 10765 5 0 7 vR07_192 = vR07_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_180 : Dense.pack (R.drop 180) 10765 5 0 7 0 = vR07_180 :=
  Dense.suffix (start := 180) (count := 12) qR07_192 pR07_180

private noncomputable def vR07_168 : Nat :=
  sevenBlock! R 10765 5 0 7 168 12 vR07_180

private theorem pR07_168 :
    Dense.pack ((R.drop 168).take 12) 10765 5 0 7 vR07_180 = vR07_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_168 : Dense.pack (R.drop 168) 10765 5 0 7 0 = vR07_168 :=
  Dense.suffix (start := 168) (count := 12) qR07_180 pR07_168

private noncomputable def vR07_156 : Nat :=
  sevenBlock! R 10765 5 0 7 156 12 vR07_168

private theorem pR07_156 :
    Dense.pack ((R.drop 156).take 12) 10765 5 0 7 vR07_168 = vR07_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_156 : Dense.pack (R.drop 156) 10765 5 0 7 0 = vR07_156 :=
  Dense.suffix (start := 156) (count := 12) qR07_168 pR07_156

private noncomputable def vR07_144 : Nat :=
  sevenBlock! R 10765 5 0 7 144 12 vR07_156

private theorem pR07_144 :
    Dense.pack ((R.drop 144).take 12) 10765 5 0 7 vR07_156 = vR07_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_144 : Dense.pack (R.drop 144) 10765 5 0 7 0 = vR07_144 :=
  Dense.suffix (start := 144) (count := 12) qR07_156 pR07_144

private noncomputable def vR07_132 : Nat :=
  sevenBlock! R 10765 5 0 7 132 12 vR07_144

private theorem pR07_132 :
    Dense.pack ((R.drop 132).take 12) 10765 5 0 7 vR07_144 = vR07_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_132 : Dense.pack (R.drop 132) 10765 5 0 7 0 = vR07_132 :=
  Dense.suffix (start := 132) (count := 12) qR07_144 pR07_132

private noncomputable def vR07_120 : Nat :=
  sevenBlock! R 10765 5 0 7 120 12 vR07_132

private theorem pR07_120 :
    Dense.pack ((R.drop 120).take 12) 10765 5 0 7 vR07_132 = vR07_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_120 : Dense.pack (R.drop 120) 10765 5 0 7 0 = vR07_120 :=
  Dense.suffix (start := 120) (count := 12) qR07_132 pR07_120

private noncomputable def vR07_108 : Nat :=
  sevenBlock! R 10765 5 0 7 108 12 vR07_120

private theorem pR07_108 :
    Dense.pack ((R.drop 108).take 12) 10765 5 0 7 vR07_120 = vR07_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_108 : Dense.pack (R.drop 108) 10765 5 0 7 0 = vR07_108 :=
  Dense.suffix (start := 108) (count := 12) qR07_120 pR07_108

private noncomputable def vR07_96 : Nat :=
  sevenBlock! R 10765 5 0 7 96 12 vR07_108

private theorem pR07_96 :
    Dense.pack ((R.drop 96).take 12) 10765 5 0 7 vR07_108 = vR07_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_96 : Dense.pack (R.drop 96) 10765 5 0 7 0 = vR07_96 :=
  Dense.suffix (start := 96) (count := 12) qR07_108 pR07_96

private noncomputable def vR07_84 : Nat :=
  sevenBlock! R 10765 5 0 7 84 12 vR07_96

private theorem pR07_84 :
    Dense.pack ((R.drop 84).take 12) 10765 5 0 7 vR07_96 = vR07_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_84 : Dense.pack (R.drop 84) 10765 5 0 7 0 = vR07_84 :=
  Dense.suffix (start := 84) (count := 12) qR07_96 pR07_84

private noncomputable def vR07_72 : Nat :=
  sevenBlock! R 10765 5 0 7 72 12 vR07_84

private theorem pR07_72 :
    Dense.pack ((R.drop 72).take 12) 10765 5 0 7 vR07_84 = vR07_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_72 : Dense.pack (R.drop 72) 10765 5 0 7 0 = vR07_72 :=
  Dense.suffix (start := 72) (count := 12) qR07_84 pR07_72

private noncomputable def vR07_60 : Nat :=
  sevenBlock! R 10765 5 0 7 60 12 vR07_72

private theorem pR07_60 :
    Dense.pack ((R.drop 60).take 12) 10765 5 0 7 vR07_72 = vR07_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_60 : Dense.pack (R.drop 60) 10765 5 0 7 0 = vR07_60 :=
  Dense.suffix (start := 60) (count := 12) qR07_72 pR07_60

private noncomputable def vR07_48 : Nat :=
  sevenBlock! R 10765 5 0 7 48 12 vR07_60

private theorem pR07_48 :
    Dense.pack ((R.drop 48).take 12) 10765 5 0 7 vR07_60 = vR07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_48 : Dense.pack (R.drop 48) 10765 5 0 7 0 = vR07_48 :=
  Dense.suffix (start := 48) (count := 12) qR07_60 pR07_48

private noncomputable def vR07_36 : Nat :=
  sevenBlock! R 10765 5 0 7 36 12 vR07_48

private theorem pR07_36 :
    Dense.pack ((R.drop 36).take 12) 10765 5 0 7 vR07_48 = vR07_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_36 : Dense.pack (R.drop 36) 10765 5 0 7 0 = vR07_36 :=
  Dense.suffix (start := 36) (count := 12) qR07_48 pR07_36

private noncomputable def vR07_24 : Nat :=
  sevenBlock! R 10765 5 0 7 24 12 vR07_36

private theorem pR07_24 :
    Dense.pack ((R.drop 24).take 12) 10765 5 0 7 vR07_36 = vR07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_24 : Dense.pack (R.drop 24) 10765 5 0 7 0 = vR07_24 :=
  Dense.suffix (start := 24) (count := 12) qR07_36 pR07_24

private noncomputable def vR07_12 : Nat :=
  sevenBlock! R 10765 5 0 7 12 12 vR07_24

private theorem pR07_12 :
    Dense.pack ((R.drop 12).take 12) 10765 5 0 7 vR07_24 = vR07_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_12 : Dense.pack (R.drop 12) 10765 5 0 7 0 = vR07_12 :=
  Dense.suffix (start := 12) (count := 12) qR07_24 pR07_12

private theorem pR07_0 :
    Dense.pack (R.take 12) 10765 5 0 7 vR07_12 = result07 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_0 : Dense.pack R 10765 5 0 7 0 = result07 :=
  Dense.first (count := 12) qR07_12 pR07_0

theorem lightA07 : Dense.widePack L 10765 5 0 7 0 = Dense.widePack R 10765 5 0 7 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL07_0,qR07_0]

end Erdos699.Peaks.Eight.Ord0341.P194
