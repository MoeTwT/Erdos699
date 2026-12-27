module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for the smaller multiplicities of form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL40_192 : Nat :=
  sevenBlock! L 10765 9 4 0 192 3 0

private theorem qL40_192 : Dense.pack (L.drop 192) 10765 9 4 0 0 = vL40_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL40_180 : Nat :=
  sevenBlock! L 10765 9 4 0 180 12 vL40_192

private theorem pL40_180 :
    Dense.pack ((L.drop 180).take 12) 10765 9 4 0 vL40_192 = vL40_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_180 : Dense.pack (L.drop 180) 10765 9 4 0 0 = vL40_180 :=
  Dense.suffix (start := 180) (count := 12) qL40_192 pL40_180

private noncomputable def vL40_168 : Nat :=
  sevenBlock! L 10765 9 4 0 168 12 vL40_180

private theorem pL40_168 :
    Dense.pack ((L.drop 168).take 12) 10765 9 4 0 vL40_180 = vL40_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_168 : Dense.pack (L.drop 168) 10765 9 4 0 0 = vL40_168 :=
  Dense.suffix (start := 168) (count := 12) qL40_180 pL40_168

private noncomputable def vL40_156 : Nat :=
  sevenBlock! L 10765 9 4 0 156 12 vL40_168

private theorem pL40_156 :
    Dense.pack ((L.drop 156).take 12) 10765 9 4 0 vL40_168 = vL40_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_156 : Dense.pack (L.drop 156) 10765 9 4 0 0 = vL40_156 :=
  Dense.suffix (start := 156) (count := 12) qL40_168 pL40_156

private noncomputable def vL40_144 : Nat :=
  sevenBlock! L 10765 9 4 0 144 12 vL40_156

private theorem pL40_144 :
    Dense.pack ((L.drop 144).take 12) 10765 9 4 0 vL40_156 = vL40_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_144 : Dense.pack (L.drop 144) 10765 9 4 0 0 = vL40_144 :=
  Dense.suffix (start := 144) (count := 12) qL40_156 pL40_144

private noncomputable def vL40_132 : Nat :=
  sevenBlock! L 10765 9 4 0 132 12 vL40_144

private theorem pL40_132 :
    Dense.pack ((L.drop 132).take 12) 10765 9 4 0 vL40_144 = vL40_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_132 : Dense.pack (L.drop 132) 10765 9 4 0 0 = vL40_132 :=
  Dense.suffix (start := 132) (count := 12) qL40_144 pL40_132

private noncomputable def vL40_120 : Nat :=
  sevenBlock! L 10765 9 4 0 120 12 vL40_132

private theorem pL40_120 :
    Dense.pack ((L.drop 120).take 12) 10765 9 4 0 vL40_132 = vL40_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_120 : Dense.pack (L.drop 120) 10765 9 4 0 0 = vL40_120 :=
  Dense.suffix (start := 120) (count := 12) qL40_132 pL40_120

private noncomputable def vL40_108 : Nat :=
  sevenBlock! L 10765 9 4 0 108 12 vL40_120

private theorem pL40_108 :
    Dense.pack ((L.drop 108).take 12) 10765 9 4 0 vL40_120 = vL40_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_108 : Dense.pack (L.drop 108) 10765 9 4 0 0 = vL40_108 :=
  Dense.suffix (start := 108) (count := 12) qL40_120 pL40_108

private noncomputable def vL40_96 : Nat :=
  sevenBlock! L 10765 9 4 0 96 12 vL40_108

private theorem pL40_96 :
    Dense.pack ((L.drop 96).take 12) 10765 9 4 0 vL40_108 = vL40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_96 : Dense.pack (L.drop 96) 10765 9 4 0 0 = vL40_96 :=
  Dense.suffix (start := 96) (count := 12) qL40_108 pL40_96

private noncomputable def vL40_84 : Nat :=
  sevenBlock! L 10765 9 4 0 84 12 vL40_96

private theorem pL40_84 :
    Dense.pack ((L.drop 84).take 12) 10765 9 4 0 vL40_96 = vL40_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_84 : Dense.pack (L.drop 84) 10765 9 4 0 0 = vL40_84 :=
  Dense.suffix (start := 84) (count := 12) qL40_96 pL40_84

private noncomputable def vL40_72 : Nat :=
  sevenBlock! L 10765 9 4 0 72 12 vL40_84

private theorem pL40_72 :
    Dense.pack ((L.drop 72).take 12) 10765 9 4 0 vL40_84 = vL40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_72 : Dense.pack (L.drop 72) 10765 9 4 0 0 = vL40_72 :=
  Dense.suffix (start := 72) (count := 12) qL40_84 pL40_72

private noncomputable def vL40_60 : Nat :=
  sevenBlock! L 10765 9 4 0 60 12 vL40_72

private theorem pL40_60 :
    Dense.pack ((L.drop 60).take 12) 10765 9 4 0 vL40_72 = vL40_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_60 : Dense.pack (L.drop 60) 10765 9 4 0 0 = vL40_60 :=
  Dense.suffix (start := 60) (count := 12) qL40_72 pL40_60

private noncomputable def vL40_48 : Nat :=
  sevenBlock! L 10765 9 4 0 48 12 vL40_60

private theorem pL40_48 :
    Dense.pack ((L.drop 48).take 12) 10765 9 4 0 vL40_60 = vL40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_48 : Dense.pack (L.drop 48) 10765 9 4 0 0 = vL40_48 :=
  Dense.suffix (start := 48) (count := 12) qL40_60 pL40_48

private noncomputable def vL40_36 : Nat :=
  sevenBlock! L 10765 9 4 0 36 12 vL40_48

private theorem pL40_36 :
    Dense.pack ((L.drop 36).take 12) 10765 9 4 0 vL40_48 = vL40_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_36 : Dense.pack (L.drop 36) 10765 9 4 0 0 = vL40_36 :=
  Dense.suffix (start := 36) (count := 12) qL40_48 pL40_36

private noncomputable def vL40_24 : Nat :=
  sevenBlock! L 10765 9 4 0 24 12 vL40_36

private theorem pL40_24 :
    Dense.pack ((L.drop 24).take 12) 10765 9 4 0 vL40_36 = vL40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_24 : Dense.pack (L.drop 24) 10765 9 4 0 0 = vL40_24 :=
  Dense.suffix (start := 24) (count := 12) qL40_36 pL40_24

private noncomputable def vL40_12 : Nat :=
  sevenBlock! L 10765 9 4 0 12 12 vL40_24

private theorem pL40_12 :
    Dense.pack ((L.drop 12).take 12) 10765 9 4 0 vL40_24 = vL40_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_12 : Dense.pack (L.drop 12) 10765 9 4 0 0 = vL40_12 :=
  Dense.suffix (start := 12) (count := 12) qL40_24 pL40_12

private noncomputable def result40 : Nat :=
  sevenBlock! L 10765 9 4 0 0 12 vL40_12

private theorem pL40_0 :
    Dense.pack (L.take 12) 10765 9 4 0 vL40_12 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_0 : Dense.pack L 10765 9 4 0 0 = result40 :=
  Dense.first (count := 12) qL40_12 pL40_0

private noncomputable def vR40_192 : Nat :=
  sevenBlock! R 10765 9 4 0 192 3 0

private theorem qR40_192 : Dense.pack (R.drop 192) 10765 9 4 0 0 = vR40_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR40_180 : Nat :=
  sevenBlock! R 10765 9 4 0 180 12 vR40_192

private theorem pR40_180 :
    Dense.pack ((R.drop 180).take 12) 10765 9 4 0 vR40_192 = vR40_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_180 : Dense.pack (R.drop 180) 10765 9 4 0 0 = vR40_180 :=
  Dense.suffix (start := 180) (count := 12) qR40_192 pR40_180

private noncomputable def vR40_168 : Nat :=
  sevenBlock! R 10765 9 4 0 168 12 vR40_180

private theorem pR40_168 :
    Dense.pack ((R.drop 168).take 12) 10765 9 4 0 vR40_180 = vR40_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_168 : Dense.pack (R.drop 168) 10765 9 4 0 0 = vR40_168 :=
  Dense.suffix (start := 168) (count := 12) qR40_180 pR40_168

private noncomputable def vR40_156 : Nat :=
  sevenBlock! R 10765 9 4 0 156 12 vR40_168

private theorem pR40_156 :
    Dense.pack ((R.drop 156).take 12) 10765 9 4 0 vR40_168 = vR40_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_156 : Dense.pack (R.drop 156) 10765 9 4 0 0 = vR40_156 :=
  Dense.suffix (start := 156) (count := 12) qR40_168 pR40_156

private noncomputable def vR40_144 : Nat :=
  sevenBlock! R 10765 9 4 0 144 12 vR40_156

private theorem pR40_144 :
    Dense.pack ((R.drop 144).take 12) 10765 9 4 0 vR40_156 = vR40_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_144 : Dense.pack (R.drop 144) 10765 9 4 0 0 = vR40_144 :=
  Dense.suffix (start := 144) (count := 12) qR40_156 pR40_144

private noncomputable def vR40_132 : Nat :=
  sevenBlock! R 10765 9 4 0 132 12 vR40_144

private theorem pR40_132 :
    Dense.pack ((R.drop 132).take 12) 10765 9 4 0 vR40_144 = vR40_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_132 : Dense.pack (R.drop 132) 10765 9 4 0 0 = vR40_132 :=
  Dense.suffix (start := 132) (count := 12) qR40_144 pR40_132

private noncomputable def vR40_120 : Nat :=
  sevenBlock! R 10765 9 4 0 120 12 vR40_132

private theorem pR40_120 :
    Dense.pack ((R.drop 120).take 12) 10765 9 4 0 vR40_132 = vR40_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_120 : Dense.pack (R.drop 120) 10765 9 4 0 0 = vR40_120 :=
  Dense.suffix (start := 120) (count := 12) qR40_132 pR40_120

private noncomputable def vR40_108 : Nat :=
  sevenBlock! R 10765 9 4 0 108 12 vR40_120

private theorem pR40_108 :
    Dense.pack ((R.drop 108).take 12) 10765 9 4 0 vR40_120 = vR40_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_108 : Dense.pack (R.drop 108) 10765 9 4 0 0 = vR40_108 :=
  Dense.suffix (start := 108) (count := 12) qR40_120 pR40_108

private noncomputable def vR40_96 : Nat :=
  sevenBlock! R 10765 9 4 0 96 12 vR40_108

private theorem pR40_96 :
    Dense.pack ((R.drop 96).take 12) 10765 9 4 0 vR40_108 = vR40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_96 : Dense.pack (R.drop 96) 10765 9 4 0 0 = vR40_96 :=
  Dense.suffix (start := 96) (count := 12) qR40_108 pR40_96

private noncomputable def vR40_84 : Nat :=
  sevenBlock! R 10765 9 4 0 84 12 vR40_96

private theorem pR40_84 :
    Dense.pack ((R.drop 84).take 12) 10765 9 4 0 vR40_96 = vR40_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_84 : Dense.pack (R.drop 84) 10765 9 4 0 0 = vR40_84 :=
  Dense.suffix (start := 84) (count := 12) qR40_96 pR40_84

private noncomputable def vR40_72 : Nat :=
  sevenBlock! R 10765 9 4 0 72 12 vR40_84

private theorem pR40_72 :
    Dense.pack ((R.drop 72).take 12) 10765 9 4 0 vR40_84 = vR40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_72 : Dense.pack (R.drop 72) 10765 9 4 0 0 = vR40_72 :=
  Dense.suffix (start := 72) (count := 12) qR40_84 pR40_72

private noncomputable def vR40_60 : Nat :=
  sevenBlock! R 10765 9 4 0 60 12 vR40_72

private theorem pR40_60 :
    Dense.pack ((R.drop 60).take 12) 10765 9 4 0 vR40_72 = vR40_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_60 : Dense.pack (R.drop 60) 10765 9 4 0 0 = vR40_60 :=
  Dense.suffix (start := 60) (count := 12) qR40_72 pR40_60

private noncomputable def vR40_48 : Nat :=
  sevenBlock! R 10765 9 4 0 48 12 vR40_60

private theorem pR40_48 :
    Dense.pack ((R.drop 48).take 12) 10765 9 4 0 vR40_60 = vR40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_48 : Dense.pack (R.drop 48) 10765 9 4 0 0 = vR40_48 :=
  Dense.suffix (start := 48) (count := 12) qR40_60 pR40_48

private noncomputable def vR40_36 : Nat :=
  sevenBlock! R 10765 9 4 0 36 12 vR40_48

private theorem pR40_36 :
    Dense.pack ((R.drop 36).take 12) 10765 9 4 0 vR40_48 = vR40_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_36 : Dense.pack (R.drop 36) 10765 9 4 0 0 = vR40_36 :=
  Dense.suffix (start := 36) (count := 12) qR40_48 pR40_36

private noncomputable def vR40_24 : Nat :=
  sevenBlock! R 10765 9 4 0 24 12 vR40_36

private theorem pR40_24 :
    Dense.pack ((R.drop 24).take 12) 10765 9 4 0 vR40_36 = vR40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_24 : Dense.pack (R.drop 24) 10765 9 4 0 0 = vR40_24 :=
  Dense.suffix (start := 24) (count := 12) qR40_36 pR40_24

private noncomputable def vR40_12 : Nat :=
  sevenBlock! R 10765 9 4 0 12 12 vR40_24

private theorem pR40_12 :
    Dense.pack ((R.drop 12).take 12) 10765 9 4 0 vR40_24 = vR40_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_12 : Dense.pack (R.drop 12) 10765 9 4 0 0 = vR40_12 :=
  Dense.suffix (start := 12) (count := 12) qR40_24 pR40_12

private theorem pR40_0 :
    Dense.pack (R.take 12) 10765 9 4 0 vR40_12 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_0 : Dense.pack R 10765 9 4 0 0 = result40 :=
  Dense.first (count := 12) qR40_12 pR40_0

theorem lightA40 : Dense.widePack L 10765 9 4 0 0 = Dense.widePack R 10765 9 4 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL40_0,qR40_0]

private noncomputable def vL41_192 : Nat :=
  sevenBlock! L 10765 31 4 1 192 3 0

private theorem qL41_192 : Dense.pack (L.drop 192) 10765 31 4 1 0 = vL41_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL41_184 : Nat :=
  sevenBlock! L 10765 31 4 1 184 8 vL41_192

private theorem pL41_184 :
    Dense.pack ((L.drop 184).take 8) 10765 31 4 1 vL41_192 = vL41_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_184 : Dense.pack (L.drop 184) 10765 31 4 1 0 = vL41_184 :=
  Dense.suffix (start := 184) (count := 8) qL41_192 pL41_184

private noncomputable def vL41_176 : Nat :=
  sevenBlock! L 10765 31 4 1 176 8 vL41_184

private theorem pL41_176 :
    Dense.pack ((L.drop 176).take 8) 10765 31 4 1 vL41_184 = vL41_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_176 : Dense.pack (L.drop 176) 10765 31 4 1 0 = vL41_176 :=
  Dense.suffix (start := 176) (count := 8) qL41_184 pL41_176

private noncomputable def vL41_168 : Nat :=
  sevenBlock! L 10765 31 4 1 168 8 vL41_176

private theorem pL41_168 :
    Dense.pack ((L.drop 168).take 8) 10765 31 4 1 vL41_176 = vL41_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_168 : Dense.pack (L.drop 168) 10765 31 4 1 0 = vL41_168 :=
  Dense.suffix (start := 168) (count := 8) qL41_176 pL41_168

private noncomputable def vL41_160 : Nat :=
  sevenBlock! L 10765 31 4 1 160 8 vL41_168

private theorem pL41_160 :
    Dense.pack ((L.drop 160).take 8) 10765 31 4 1 vL41_168 = vL41_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_160 : Dense.pack (L.drop 160) 10765 31 4 1 0 = vL41_160 :=
  Dense.suffix (start := 160) (count := 8) qL41_168 pL41_160

private noncomputable def vL41_152 : Nat :=
  sevenBlock! L 10765 31 4 1 152 8 vL41_160

private theorem pL41_152 :
    Dense.pack ((L.drop 152).take 8) 10765 31 4 1 vL41_160 = vL41_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_152 : Dense.pack (L.drop 152) 10765 31 4 1 0 = vL41_152 :=
  Dense.suffix (start := 152) (count := 8) qL41_160 pL41_152

private noncomputable def vL41_144 : Nat :=
  sevenBlock! L 10765 31 4 1 144 8 vL41_152

private theorem pL41_144 :
    Dense.pack ((L.drop 144).take 8) 10765 31 4 1 vL41_152 = vL41_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_144 : Dense.pack (L.drop 144) 10765 31 4 1 0 = vL41_144 :=
  Dense.suffix (start := 144) (count := 8) qL41_152 pL41_144

private noncomputable def vL41_136 : Nat :=
  sevenBlock! L 10765 31 4 1 136 8 vL41_144

private theorem pL41_136 :
    Dense.pack ((L.drop 136).take 8) 10765 31 4 1 vL41_144 = vL41_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_136 : Dense.pack (L.drop 136) 10765 31 4 1 0 = vL41_136 :=
  Dense.suffix (start := 136) (count := 8) qL41_144 pL41_136

private noncomputable def vL41_128 : Nat :=
  sevenBlock! L 10765 31 4 1 128 8 vL41_136

private theorem pL41_128 :
    Dense.pack ((L.drop 128).take 8) 10765 31 4 1 vL41_136 = vL41_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_128 : Dense.pack (L.drop 128) 10765 31 4 1 0 = vL41_128 :=
  Dense.suffix (start := 128) (count := 8) qL41_136 pL41_128

private noncomputable def vL41_120 : Nat :=
  sevenBlock! L 10765 31 4 1 120 8 vL41_128

private theorem pL41_120 :
    Dense.pack ((L.drop 120).take 8) 10765 31 4 1 vL41_128 = vL41_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_120 : Dense.pack (L.drop 120) 10765 31 4 1 0 = vL41_120 :=
  Dense.suffix (start := 120) (count := 8) qL41_128 pL41_120

private noncomputable def vL41_112 : Nat :=
  sevenBlock! L 10765 31 4 1 112 8 vL41_120

private theorem pL41_112 :
    Dense.pack ((L.drop 112).take 8) 10765 31 4 1 vL41_120 = vL41_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_112 : Dense.pack (L.drop 112) 10765 31 4 1 0 = vL41_112 :=
  Dense.suffix (start := 112) (count := 8) qL41_120 pL41_112

private noncomputable def vL41_104 : Nat :=
  sevenBlock! L 10765 31 4 1 104 8 vL41_112

private theorem pL41_104 :
    Dense.pack ((L.drop 104).take 8) 10765 31 4 1 vL41_112 = vL41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_104 : Dense.pack (L.drop 104) 10765 31 4 1 0 = vL41_104 :=
  Dense.suffix (start := 104) (count := 8) qL41_112 pL41_104

private noncomputable def vL41_96 : Nat :=
  sevenBlock! L 10765 31 4 1 96 8 vL41_104

private theorem pL41_96 :
    Dense.pack ((L.drop 96).take 8) 10765 31 4 1 vL41_104 = vL41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_96 : Dense.pack (L.drop 96) 10765 31 4 1 0 = vL41_96 :=
  Dense.suffix (start := 96) (count := 8) qL41_104 pL41_96

private noncomputable def vL41_88 : Nat :=
  sevenBlock! L 10765 31 4 1 88 8 vL41_96

private theorem pL41_88 :
    Dense.pack ((L.drop 88).take 8) 10765 31 4 1 vL41_96 = vL41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_88 : Dense.pack (L.drop 88) 10765 31 4 1 0 = vL41_88 :=
  Dense.suffix (start := 88) (count := 8) qL41_96 pL41_88

private noncomputable def vL41_80 : Nat :=
  sevenBlock! L 10765 31 4 1 80 8 vL41_88

private theorem pL41_80 :
    Dense.pack ((L.drop 80).take 8) 10765 31 4 1 vL41_88 = vL41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_80 : Dense.pack (L.drop 80) 10765 31 4 1 0 = vL41_80 :=
  Dense.suffix (start := 80) (count := 8) qL41_88 pL41_80

private noncomputable def vL41_72 : Nat :=
  sevenBlock! L 10765 31 4 1 72 8 vL41_80

private theorem pL41_72 :
    Dense.pack ((L.drop 72).take 8) 10765 31 4 1 vL41_80 = vL41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_72 : Dense.pack (L.drop 72) 10765 31 4 1 0 = vL41_72 :=
  Dense.suffix (start := 72) (count := 8) qL41_80 pL41_72

private noncomputable def vL41_64 : Nat :=
  sevenBlock! L 10765 31 4 1 64 8 vL41_72

private theorem pL41_64 :
    Dense.pack ((L.drop 64).take 8) 10765 31 4 1 vL41_72 = vL41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_64 : Dense.pack (L.drop 64) 10765 31 4 1 0 = vL41_64 :=
  Dense.suffix (start := 64) (count := 8) qL41_72 pL41_64

private noncomputable def vL41_56 : Nat :=
  sevenBlock! L 10765 31 4 1 56 8 vL41_64

private theorem pL41_56 :
    Dense.pack ((L.drop 56).take 8) 10765 31 4 1 vL41_64 = vL41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_56 : Dense.pack (L.drop 56) 10765 31 4 1 0 = vL41_56 :=
  Dense.suffix (start := 56) (count := 8) qL41_64 pL41_56

private noncomputable def vL41_48 : Nat :=
  sevenBlock! L 10765 31 4 1 48 8 vL41_56

private theorem pL41_48 :
    Dense.pack ((L.drop 48).take 8) 10765 31 4 1 vL41_56 = vL41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_48 : Dense.pack (L.drop 48) 10765 31 4 1 0 = vL41_48 :=
  Dense.suffix (start := 48) (count := 8) qL41_56 pL41_48

private noncomputable def vL41_40 : Nat :=
  sevenBlock! L 10765 31 4 1 40 8 vL41_48

private theorem pL41_40 :
    Dense.pack ((L.drop 40).take 8) 10765 31 4 1 vL41_48 = vL41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_40 : Dense.pack (L.drop 40) 10765 31 4 1 0 = vL41_40 :=
  Dense.suffix (start := 40) (count := 8) qL41_48 pL41_40

private noncomputable def vL41_32 : Nat :=
  sevenBlock! L 10765 31 4 1 32 8 vL41_40

private theorem pL41_32 :
    Dense.pack ((L.drop 32).take 8) 10765 31 4 1 vL41_40 = vL41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_32 : Dense.pack (L.drop 32) 10765 31 4 1 0 = vL41_32 :=
  Dense.suffix (start := 32) (count := 8) qL41_40 pL41_32

private noncomputable def vL41_24 : Nat :=
  sevenBlock! L 10765 31 4 1 24 8 vL41_32

private theorem pL41_24 :
    Dense.pack ((L.drop 24).take 8) 10765 31 4 1 vL41_32 = vL41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_24 : Dense.pack (L.drop 24) 10765 31 4 1 0 = vL41_24 :=
  Dense.suffix (start := 24) (count := 8) qL41_32 pL41_24

private noncomputable def vL41_16 : Nat :=
  sevenBlock! L 10765 31 4 1 16 8 vL41_24

private theorem pL41_16 :
    Dense.pack ((L.drop 16).take 8) 10765 31 4 1 vL41_24 = vL41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_16 : Dense.pack (L.drop 16) 10765 31 4 1 0 = vL41_16 :=
  Dense.suffix (start := 16) (count := 8) qL41_24 pL41_16

private noncomputable def vL41_8 : Nat :=
  sevenBlock! L 10765 31 4 1 8 8 vL41_16

private theorem pL41_8 :
    Dense.pack ((L.drop 8).take 8) 10765 31 4 1 vL41_16 = vL41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_8 : Dense.pack (L.drop 8) 10765 31 4 1 0 = vL41_8 :=
  Dense.suffix (start := 8) (count := 8) qL41_16 pL41_8

private noncomputable def result41 : Nat :=
  sevenBlock! L 10765 31 4 1 0 8 vL41_8

private theorem pL41_0 :
    Dense.pack (L.take 8) 10765 31 4 1 vL41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_0 : Dense.pack L 10765 31 4 1 0 = result41 :=
  Dense.first (count := 8) qL41_8 pL41_0

private noncomputable def vR41_192 : Nat :=
  sevenBlock! R 10765 31 4 1 192 3 0

private theorem qR41_192 : Dense.pack (R.drop 192) 10765 31 4 1 0 = vR41_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR41_184 : Nat :=
  sevenBlock! R 10765 31 4 1 184 8 vR41_192

private theorem pR41_184 :
    Dense.pack ((R.drop 184).take 8) 10765 31 4 1 vR41_192 = vR41_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_184 : Dense.pack (R.drop 184) 10765 31 4 1 0 = vR41_184 :=
  Dense.suffix (start := 184) (count := 8) qR41_192 pR41_184

private noncomputable def vR41_176 : Nat :=
  sevenBlock! R 10765 31 4 1 176 8 vR41_184

private theorem pR41_176 :
    Dense.pack ((R.drop 176).take 8) 10765 31 4 1 vR41_184 = vR41_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_176 : Dense.pack (R.drop 176) 10765 31 4 1 0 = vR41_176 :=
  Dense.suffix (start := 176) (count := 8) qR41_184 pR41_176

private noncomputable def vR41_168 : Nat :=
  sevenBlock! R 10765 31 4 1 168 8 vR41_176

private theorem pR41_168 :
    Dense.pack ((R.drop 168).take 8) 10765 31 4 1 vR41_176 = vR41_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_168 : Dense.pack (R.drop 168) 10765 31 4 1 0 = vR41_168 :=
  Dense.suffix (start := 168) (count := 8) qR41_176 pR41_168

private noncomputable def vR41_160 : Nat :=
  sevenBlock! R 10765 31 4 1 160 8 vR41_168

private theorem pR41_160 :
    Dense.pack ((R.drop 160).take 8) 10765 31 4 1 vR41_168 = vR41_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_160 : Dense.pack (R.drop 160) 10765 31 4 1 0 = vR41_160 :=
  Dense.suffix (start := 160) (count := 8) qR41_168 pR41_160

private noncomputable def vR41_152 : Nat :=
  sevenBlock! R 10765 31 4 1 152 8 vR41_160

private theorem pR41_152 :
    Dense.pack ((R.drop 152).take 8) 10765 31 4 1 vR41_160 = vR41_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_152 : Dense.pack (R.drop 152) 10765 31 4 1 0 = vR41_152 :=
  Dense.suffix (start := 152) (count := 8) qR41_160 pR41_152

private noncomputable def vR41_144 : Nat :=
  sevenBlock! R 10765 31 4 1 144 8 vR41_152

private theorem pR41_144 :
    Dense.pack ((R.drop 144).take 8) 10765 31 4 1 vR41_152 = vR41_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_144 : Dense.pack (R.drop 144) 10765 31 4 1 0 = vR41_144 :=
  Dense.suffix (start := 144) (count := 8) qR41_152 pR41_144

private noncomputable def vR41_136 : Nat :=
  sevenBlock! R 10765 31 4 1 136 8 vR41_144

private theorem pR41_136 :
    Dense.pack ((R.drop 136).take 8) 10765 31 4 1 vR41_144 = vR41_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_136 : Dense.pack (R.drop 136) 10765 31 4 1 0 = vR41_136 :=
  Dense.suffix (start := 136) (count := 8) qR41_144 pR41_136

private noncomputable def vR41_128 : Nat :=
  sevenBlock! R 10765 31 4 1 128 8 vR41_136

private theorem pR41_128 :
    Dense.pack ((R.drop 128).take 8) 10765 31 4 1 vR41_136 = vR41_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_128 : Dense.pack (R.drop 128) 10765 31 4 1 0 = vR41_128 :=
  Dense.suffix (start := 128) (count := 8) qR41_136 pR41_128

private noncomputable def vR41_120 : Nat :=
  sevenBlock! R 10765 31 4 1 120 8 vR41_128

private theorem pR41_120 :
    Dense.pack ((R.drop 120).take 8) 10765 31 4 1 vR41_128 = vR41_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_120 : Dense.pack (R.drop 120) 10765 31 4 1 0 = vR41_120 :=
  Dense.suffix (start := 120) (count := 8) qR41_128 pR41_120

private noncomputable def vR41_112 : Nat :=
  sevenBlock! R 10765 31 4 1 112 8 vR41_120

private theorem pR41_112 :
    Dense.pack ((R.drop 112).take 8) 10765 31 4 1 vR41_120 = vR41_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_112 : Dense.pack (R.drop 112) 10765 31 4 1 0 = vR41_112 :=
  Dense.suffix (start := 112) (count := 8) qR41_120 pR41_112

private noncomputable def vR41_104 : Nat :=
  sevenBlock! R 10765 31 4 1 104 8 vR41_112

private theorem pR41_104 :
    Dense.pack ((R.drop 104).take 8) 10765 31 4 1 vR41_112 = vR41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_104 : Dense.pack (R.drop 104) 10765 31 4 1 0 = vR41_104 :=
  Dense.suffix (start := 104) (count := 8) qR41_112 pR41_104

private noncomputable def vR41_96 : Nat :=
  sevenBlock! R 10765 31 4 1 96 8 vR41_104

private theorem pR41_96 :
    Dense.pack ((R.drop 96).take 8) 10765 31 4 1 vR41_104 = vR41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_96 : Dense.pack (R.drop 96) 10765 31 4 1 0 = vR41_96 :=
  Dense.suffix (start := 96) (count := 8) qR41_104 pR41_96

private noncomputable def vR41_88 : Nat :=
  sevenBlock! R 10765 31 4 1 88 8 vR41_96

private theorem pR41_88 :
    Dense.pack ((R.drop 88).take 8) 10765 31 4 1 vR41_96 = vR41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_88 : Dense.pack (R.drop 88) 10765 31 4 1 0 = vR41_88 :=
  Dense.suffix (start := 88) (count := 8) qR41_96 pR41_88

private noncomputable def vR41_80 : Nat :=
  sevenBlock! R 10765 31 4 1 80 8 vR41_88

private theorem pR41_80 :
    Dense.pack ((R.drop 80).take 8) 10765 31 4 1 vR41_88 = vR41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_80 : Dense.pack (R.drop 80) 10765 31 4 1 0 = vR41_80 :=
  Dense.suffix (start := 80) (count := 8) qR41_88 pR41_80

private noncomputable def vR41_72 : Nat :=
  sevenBlock! R 10765 31 4 1 72 8 vR41_80

private theorem pR41_72 :
    Dense.pack ((R.drop 72).take 8) 10765 31 4 1 vR41_80 = vR41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_72 : Dense.pack (R.drop 72) 10765 31 4 1 0 = vR41_72 :=
  Dense.suffix (start := 72) (count := 8) qR41_80 pR41_72

private noncomputable def vR41_64 : Nat :=
  sevenBlock! R 10765 31 4 1 64 8 vR41_72

private theorem pR41_64 :
    Dense.pack ((R.drop 64).take 8) 10765 31 4 1 vR41_72 = vR41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_64 : Dense.pack (R.drop 64) 10765 31 4 1 0 = vR41_64 :=
  Dense.suffix (start := 64) (count := 8) qR41_72 pR41_64

private noncomputable def vR41_56 : Nat :=
  sevenBlock! R 10765 31 4 1 56 8 vR41_64

private theorem pR41_56 :
    Dense.pack ((R.drop 56).take 8) 10765 31 4 1 vR41_64 = vR41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_56 : Dense.pack (R.drop 56) 10765 31 4 1 0 = vR41_56 :=
  Dense.suffix (start := 56) (count := 8) qR41_64 pR41_56

private noncomputable def vR41_48 : Nat :=
  sevenBlock! R 10765 31 4 1 48 8 vR41_56

private theorem pR41_48 :
    Dense.pack ((R.drop 48).take 8) 10765 31 4 1 vR41_56 = vR41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_48 : Dense.pack (R.drop 48) 10765 31 4 1 0 = vR41_48 :=
  Dense.suffix (start := 48) (count := 8) qR41_56 pR41_48

private noncomputable def vR41_40 : Nat :=
  sevenBlock! R 10765 31 4 1 40 8 vR41_48

private theorem pR41_40 :
    Dense.pack ((R.drop 40).take 8) 10765 31 4 1 vR41_48 = vR41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_40 : Dense.pack (R.drop 40) 10765 31 4 1 0 = vR41_40 :=
  Dense.suffix (start := 40) (count := 8) qR41_48 pR41_40

private noncomputable def vR41_32 : Nat :=
  sevenBlock! R 10765 31 4 1 32 8 vR41_40

private theorem pR41_32 :
    Dense.pack ((R.drop 32).take 8) 10765 31 4 1 vR41_40 = vR41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_32 : Dense.pack (R.drop 32) 10765 31 4 1 0 = vR41_32 :=
  Dense.suffix (start := 32) (count := 8) qR41_40 pR41_32

private noncomputable def vR41_24 : Nat :=
  sevenBlock! R 10765 31 4 1 24 8 vR41_32

private theorem pR41_24 :
    Dense.pack ((R.drop 24).take 8) 10765 31 4 1 vR41_32 = vR41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_24 : Dense.pack (R.drop 24) 10765 31 4 1 0 = vR41_24 :=
  Dense.suffix (start := 24) (count := 8) qR41_32 pR41_24

private noncomputable def vR41_16 : Nat :=
  sevenBlock! R 10765 31 4 1 16 8 vR41_24

private theorem pR41_16 :
    Dense.pack ((R.drop 16).take 8) 10765 31 4 1 vR41_24 = vR41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_16 : Dense.pack (R.drop 16) 10765 31 4 1 0 = vR41_16 :=
  Dense.suffix (start := 16) (count := 8) qR41_24 pR41_16

private noncomputable def vR41_8 : Nat :=
  sevenBlock! R 10765 31 4 1 8 8 vR41_16

private theorem pR41_8 :
    Dense.pack ((R.drop 8).take 8) 10765 31 4 1 vR41_16 = vR41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_8 : Dense.pack (R.drop 8) 10765 31 4 1 0 = vR41_8 :=
  Dense.suffix (start := 8) (count := 8) qR41_16 pR41_8

private theorem pR41_0 :
    Dense.pack (R.take 8) 10765 31 4 1 vR41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_0 : Dense.pack R 10765 31 4 1 0 = result41 :=
  Dense.first (count := 8) qR41_8 pR41_0

theorem lightA41 : Dense.widePack L 10765 31 4 1 0 = Dense.widePack R 10765 31 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL41_0,qR41_0]

private noncomputable def vL42_192 : Nat :=
  sevenBlock! L 10765 34 4 2 192 3 0

private theorem qL42_192 : Dense.pack (L.drop 192) 10765 34 4 2 0 = vL42_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL42_184 : Nat :=
  sevenBlock! L 10765 34 4 2 184 8 vL42_192

private theorem pL42_184 :
    Dense.pack ((L.drop 184).take 8) 10765 34 4 2 vL42_192 = vL42_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_184 : Dense.pack (L.drop 184) 10765 34 4 2 0 = vL42_184 :=
  Dense.suffix (start := 184) (count := 8) qL42_192 pL42_184

private noncomputable def vL42_176 : Nat :=
  sevenBlock! L 10765 34 4 2 176 8 vL42_184

private theorem pL42_176 :
    Dense.pack ((L.drop 176).take 8) 10765 34 4 2 vL42_184 = vL42_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_176 : Dense.pack (L.drop 176) 10765 34 4 2 0 = vL42_176 :=
  Dense.suffix (start := 176) (count := 8) qL42_184 pL42_176

private noncomputable def vL42_168 : Nat :=
  sevenBlock! L 10765 34 4 2 168 8 vL42_176

private theorem pL42_168 :
    Dense.pack ((L.drop 168).take 8) 10765 34 4 2 vL42_176 = vL42_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_168 : Dense.pack (L.drop 168) 10765 34 4 2 0 = vL42_168 :=
  Dense.suffix (start := 168) (count := 8) qL42_176 pL42_168

private noncomputable def vL42_160 : Nat :=
  sevenBlock! L 10765 34 4 2 160 8 vL42_168

private theorem pL42_160 :
    Dense.pack ((L.drop 160).take 8) 10765 34 4 2 vL42_168 = vL42_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_160 : Dense.pack (L.drop 160) 10765 34 4 2 0 = vL42_160 :=
  Dense.suffix (start := 160) (count := 8) qL42_168 pL42_160

private noncomputable def vL42_152 : Nat :=
  sevenBlock! L 10765 34 4 2 152 8 vL42_160

private theorem pL42_152 :
    Dense.pack ((L.drop 152).take 8) 10765 34 4 2 vL42_160 = vL42_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_152 : Dense.pack (L.drop 152) 10765 34 4 2 0 = vL42_152 :=
  Dense.suffix (start := 152) (count := 8) qL42_160 pL42_152

private noncomputable def vL42_144 : Nat :=
  sevenBlock! L 10765 34 4 2 144 8 vL42_152

private theorem pL42_144 :
    Dense.pack ((L.drop 144).take 8) 10765 34 4 2 vL42_152 = vL42_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_144 : Dense.pack (L.drop 144) 10765 34 4 2 0 = vL42_144 :=
  Dense.suffix (start := 144) (count := 8) qL42_152 pL42_144

private noncomputable def vL42_136 : Nat :=
  sevenBlock! L 10765 34 4 2 136 8 vL42_144

private theorem pL42_136 :
    Dense.pack ((L.drop 136).take 8) 10765 34 4 2 vL42_144 = vL42_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_136 : Dense.pack (L.drop 136) 10765 34 4 2 0 = vL42_136 :=
  Dense.suffix (start := 136) (count := 8) qL42_144 pL42_136

private noncomputable def vL42_128 : Nat :=
  sevenBlock! L 10765 34 4 2 128 8 vL42_136

private theorem pL42_128 :
    Dense.pack ((L.drop 128).take 8) 10765 34 4 2 vL42_136 = vL42_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_128 : Dense.pack (L.drop 128) 10765 34 4 2 0 = vL42_128 :=
  Dense.suffix (start := 128) (count := 8) qL42_136 pL42_128

private noncomputable def vL42_120 : Nat :=
  sevenBlock! L 10765 34 4 2 120 8 vL42_128

private theorem pL42_120 :
    Dense.pack ((L.drop 120).take 8) 10765 34 4 2 vL42_128 = vL42_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_120 : Dense.pack (L.drop 120) 10765 34 4 2 0 = vL42_120 :=
  Dense.suffix (start := 120) (count := 8) qL42_128 pL42_120

private noncomputable def vL42_112 : Nat :=
  sevenBlock! L 10765 34 4 2 112 8 vL42_120

private theorem pL42_112 :
    Dense.pack ((L.drop 112).take 8) 10765 34 4 2 vL42_120 = vL42_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_112 : Dense.pack (L.drop 112) 10765 34 4 2 0 = vL42_112 :=
  Dense.suffix (start := 112) (count := 8) qL42_120 pL42_112

private noncomputable def vL42_104 : Nat :=
  sevenBlock! L 10765 34 4 2 104 8 vL42_112

private theorem pL42_104 :
    Dense.pack ((L.drop 104).take 8) 10765 34 4 2 vL42_112 = vL42_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_104 : Dense.pack (L.drop 104) 10765 34 4 2 0 = vL42_104 :=
  Dense.suffix (start := 104) (count := 8) qL42_112 pL42_104

private noncomputable def vL42_96 : Nat :=
  sevenBlock! L 10765 34 4 2 96 8 vL42_104

private theorem pL42_96 :
    Dense.pack ((L.drop 96).take 8) 10765 34 4 2 vL42_104 = vL42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_96 : Dense.pack (L.drop 96) 10765 34 4 2 0 = vL42_96 :=
  Dense.suffix (start := 96) (count := 8) qL42_104 pL42_96

private noncomputable def vL42_88 : Nat :=
  sevenBlock! L 10765 34 4 2 88 8 vL42_96

private theorem pL42_88 :
    Dense.pack ((L.drop 88).take 8) 10765 34 4 2 vL42_96 = vL42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_88 : Dense.pack (L.drop 88) 10765 34 4 2 0 = vL42_88 :=
  Dense.suffix (start := 88) (count := 8) qL42_96 pL42_88

private noncomputable def vL42_80 : Nat :=
  sevenBlock! L 10765 34 4 2 80 8 vL42_88

private theorem pL42_80 :
    Dense.pack ((L.drop 80).take 8) 10765 34 4 2 vL42_88 = vL42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_80 : Dense.pack (L.drop 80) 10765 34 4 2 0 = vL42_80 :=
  Dense.suffix (start := 80) (count := 8) qL42_88 pL42_80

private noncomputable def vL42_72 : Nat :=
  sevenBlock! L 10765 34 4 2 72 8 vL42_80

private theorem pL42_72 :
    Dense.pack ((L.drop 72).take 8) 10765 34 4 2 vL42_80 = vL42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_72 : Dense.pack (L.drop 72) 10765 34 4 2 0 = vL42_72 :=
  Dense.suffix (start := 72) (count := 8) qL42_80 pL42_72

private noncomputable def vL42_64 : Nat :=
  sevenBlock! L 10765 34 4 2 64 8 vL42_72

private theorem pL42_64 :
    Dense.pack ((L.drop 64).take 8) 10765 34 4 2 vL42_72 = vL42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_64 : Dense.pack (L.drop 64) 10765 34 4 2 0 = vL42_64 :=
  Dense.suffix (start := 64) (count := 8) qL42_72 pL42_64

private noncomputable def vL42_56 : Nat :=
  sevenBlock! L 10765 34 4 2 56 8 vL42_64

private theorem pL42_56 :
    Dense.pack ((L.drop 56).take 8) 10765 34 4 2 vL42_64 = vL42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_56 : Dense.pack (L.drop 56) 10765 34 4 2 0 = vL42_56 :=
  Dense.suffix (start := 56) (count := 8) qL42_64 pL42_56

private noncomputable def vL42_48 : Nat :=
  sevenBlock! L 10765 34 4 2 48 8 vL42_56

private theorem pL42_48 :
    Dense.pack ((L.drop 48).take 8) 10765 34 4 2 vL42_56 = vL42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_48 : Dense.pack (L.drop 48) 10765 34 4 2 0 = vL42_48 :=
  Dense.suffix (start := 48) (count := 8) qL42_56 pL42_48

private noncomputable def vL42_40 : Nat :=
  sevenBlock! L 10765 34 4 2 40 8 vL42_48

private theorem pL42_40 :
    Dense.pack ((L.drop 40).take 8) 10765 34 4 2 vL42_48 = vL42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_40 : Dense.pack (L.drop 40) 10765 34 4 2 0 = vL42_40 :=
  Dense.suffix (start := 40) (count := 8) qL42_48 pL42_40

private noncomputable def vL42_32 : Nat :=
  sevenBlock! L 10765 34 4 2 32 8 vL42_40

private theorem pL42_32 :
    Dense.pack ((L.drop 32).take 8) 10765 34 4 2 vL42_40 = vL42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_32 : Dense.pack (L.drop 32) 10765 34 4 2 0 = vL42_32 :=
  Dense.suffix (start := 32) (count := 8) qL42_40 pL42_32

private noncomputable def vL42_24 : Nat :=
  sevenBlock! L 10765 34 4 2 24 8 vL42_32

private theorem pL42_24 :
    Dense.pack ((L.drop 24).take 8) 10765 34 4 2 vL42_32 = vL42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_24 : Dense.pack (L.drop 24) 10765 34 4 2 0 = vL42_24 :=
  Dense.suffix (start := 24) (count := 8) qL42_32 pL42_24

private noncomputable def vL42_16 : Nat :=
  sevenBlock! L 10765 34 4 2 16 8 vL42_24

private theorem pL42_16 :
    Dense.pack ((L.drop 16).take 8) 10765 34 4 2 vL42_24 = vL42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_16 : Dense.pack (L.drop 16) 10765 34 4 2 0 = vL42_16 :=
  Dense.suffix (start := 16) (count := 8) qL42_24 pL42_16

private noncomputable def vL42_8 : Nat :=
  sevenBlock! L 10765 34 4 2 8 8 vL42_16

private theorem pL42_8 :
    Dense.pack ((L.drop 8).take 8) 10765 34 4 2 vL42_16 = vL42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_8 : Dense.pack (L.drop 8) 10765 34 4 2 0 = vL42_8 :=
  Dense.suffix (start := 8) (count := 8) qL42_16 pL42_8

private noncomputable def result42 : Nat :=
  sevenBlock! L 10765 34 4 2 0 8 vL42_8

private theorem pL42_0 :
    Dense.pack (L.take 8) 10765 34 4 2 vL42_8 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_0 : Dense.pack L 10765 34 4 2 0 = result42 :=
  Dense.first (count := 8) qL42_8 pL42_0

private noncomputable def vR42_192 : Nat :=
  sevenBlock! R 10765 34 4 2 192 3 0

private theorem qR42_192 : Dense.pack (R.drop 192) 10765 34 4 2 0 = vR42_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR42_184 : Nat :=
  sevenBlock! R 10765 34 4 2 184 8 vR42_192

private theorem pR42_184 :
    Dense.pack ((R.drop 184).take 8) 10765 34 4 2 vR42_192 = vR42_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_184 : Dense.pack (R.drop 184) 10765 34 4 2 0 = vR42_184 :=
  Dense.suffix (start := 184) (count := 8) qR42_192 pR42_184

private noncomputable def vR42_176 : Nat :=
  sevenBlock! R 10765 34 4 2 176 8 vR42_184

private theorem pR42_176 :
    Dense.pack ((R.drop 176).take 8) 10765 34 4 2 vR42_184 = vR42_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_176 : Dense.pack (R.drop 176) 10765 34 4 2 0 = vR42_176 :=
  Dense.suffix (start := 176) (count := 8) qR42_184 pR42_176

private noncomputable def vR42_168 : Nat :=
  sevenBlock! R 10765 34 4 2 168 8 vR42_176

private theorem pR42_168 :
    Dense.pack ((R.drop 168).take 8) 10765 34 4 2 vR42_176 = vR42_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_168 : Dense.pack (R.drop 168) 10765 34 4 2 0 = vR42_168 :=
  Dense.suffix (start := 168) (count := 8) qR42_176 pR42_168

private noncomputable def vR42_160 : Nat :=
  sevenBlock! R 10765 34 4 2 160 8 vR42_168

private theorem pR42_160 :
    Dense.pack ((R.drop 160).take 8) 10765 34 4 2 vR42_168 = vR42_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_160 : Dense.pack (R.drop 160) 10765 34 4 2 0 = vR42_160 :=
  Dense.suffix (start := 160) (count := 8) qR42_168 pR42_160

private noncomputable def vR42_152 : Nat :=
  sevenBlock! R 10765 34 4 2 152 8 vR42_160

private theorem pR42_152 :
    Dense.pack ((R.drop 152).take 8) 10765 34 4 2 vR42_160 = vR42_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_152 : Dense.pack (R.drop 152) 10765 34 4 2 0 = vR42_152 :=
  Dense.suffix (start := 152) (count := 8) qR42_160 pR42_152

private noncomputable def vR42_144 : Nat :=
  sevenBlock! R 10765 34 4 2 144 8 vR42_152

private theorem pR42_144 :
    Dense.pack ((R.drop 144).take 8) 10765 34 4 2 vR42_152 = vR42_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_144 : Dense.pack (R.drop 144) 10765 34 4 2 0 = vR42_144 :=
  Dense.suffix (start := 144) (count := 8) qR42_152 pR42_144

private noncomputable def vR42_136 : Nat :=
  sevenBlock! R 10765 34 4 2 136 8 vR42_144

private theorem pR42_136 :
    Dense.pack ((R.drop 136).take 8) 10765 34 4 2 vR42_144 = vR42_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_136 : Dense.pack (R.drop 136) 10765 34 4 2 0 = vR42_136 :=
  Dense.suffix (start := 136) (count := 8) qR42_144 pR42_136

private noncomputable def vR42_128 : Nat :=
  sevenBlock! R 10765 34 4 2 128 8 vR42_136

private theorem pR42_128 :
    Dense.pack ((R.drop 128).take 8) 10765 34 4 2 vR42_136 = vR42_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_128 : Dense.pack (R.drop 128) 10765 34 4 2 0 = vR42_128 :=
  Dense.suffix (start := 128) (count := 8) qR42_136 pR42_128

private noncomputable def vR42_120 : Nat :=
  sevenBlock! R 10765 34 4 2 120 8 vR42_128

private theorem pR42_120 :
    Dense.pack ((R.drop 120).take 8) 10765 34 4 2 vR42_128 = vR42_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_120 : Dense.pack (R.drop 120) 10765 34 4 2 0 = vR42_120 :=
  Dense.suffix (start := 120) (count := 8) qR42_128 pR42_120

private noncomputable def vR42_112 : Nat :=
  sevenBlock! R 10765 34 4 2 112 8 vR42_120

private theorem pR42_112 :
    Dense.pack ((R.drop 112).take 8) 10765 34 4 2 vR42_120 = vR42_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_112 : Dense.pack (R.drop 112) 10765 34 4 2 0 = vR42_112 :=
  Dense.suffix (start := 112) (count := 8) qR42_120 pR42_112

private noncomputable def vR42_104 : Nat :=
  sevenBlock! R 10765 34 4 2 104 8 vR42_112

private theorem pR42_104 :
    Dense.pack ((R.drop 104).take 8) 10765 34 4 2 vR42_112 = vR42_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_104 : Dense.pack (R.drop 104) 10765 34 4 2 0 = vR42_104 :=
  Dense.suffix (start := 104) (count := 8) qR42_112 pR42_104

private noncomputable def vR42_96 : Nat :=
  sevenBlock! R 10765 34 4 2 96 8 vR42_104

private theorem pR42_96 :
    Dense.pack ((R.drop 96).take 8) 10765 34 4 2 vR42_104 = vR42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_96 : Dense.pack (R.drop 96) 10765 34 4 2 0 = vR42_96 :=
  Dense.suffix (start := 96) (count := 8) qR42_104 pR42_96

private noncomputable def vR42_88 : Nat :=
  sevenBlock! R 10765 34 4 2 88 8 vR42_96

private theorem pR42_88 :
    Dense.pack ((R.drop 88).take 8) 10765 34 4 2 vR42_96 = vR42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_88 : Dense.pack (R.drop 88) 10765 34 4 2 0 = vR42_88 :=
  Dense.suffix (start := 88) (count := 8) qR42_96 pR42_88

private noncomputable def vR42_80 : Nat :=
  sevenBlock! R 10765 34 4 2 80 8 vR42_88

private theorem pR42_80 :
    Dense.pack ((R.drop 80).take 8) 10765 34 4 2 vR42_88 = vR42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_80 : Dense.pack (R.drop 80) 10765 34 4 2 0 = vR42_80 :=
  Dense.suffix (start := 80) (count := 8) qR42_88 pR42_80

private noncomputable def vR42_72 : Nat :=
  sevenBlock! R 10765 34 4 2 72 8 vR42_80

private theorem pR42_72 :
    Dense.pack ((R.drop 72).take 8) 10765 34 4 2 vR42_80 = vR42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_72 : Dense.pack (R.drop 72) 10765 34 4 2 0 = vR42_72 :=
  Dense.suffix (start := 72) (count := 8) qR42_80 pR42_72

private noncomputable def vR42_64 : Nat :=
  sevenBlock! R 10765 34 4 2 64 8 vR42_72

private theorem pR42_64 :
    Dense.pack ((R.drop 64).take 8) 10765 34 4 2 vR42_72 = vR42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_64 : Dense.pack (R.drop 64) 10765 34 4 2 0 = vR42_64 :=
  Dense.suffix (start := 64) (count := 8) qR42_72 pR42_64

private noncomputable def vR42_56 : Nat :=
  sevenBlock! R 10765 34 4 2 56 8 vR42_64

private theorem pR42_56 :
    Dense.pack ((R.drop 56).take 8) 10765 34 4 2 vR42_64 = vR42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_56 : Dense.pack (R.drop 56) 10765 34 4 2 0 = vR42_56 :=
  Dense.suffix (start := 56) (count := 8) qR42_64 pR42_56

private noncomputable def vR42_48 : Nat :=
  sevenBlock! R 10765 34 4 2 48 8 vR42_56

private theorem pR42_48 :
    Dense.pack ((R.drop 48).take 8) 10765 34 4 2 vR42_56 = vR42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_48 : Dense.pack (R.drop 48) 10765 34 4 2 0 = vR42_48 :=
  Dense.suffix (start := 48) (count := 8) qR42_56 pR42_48

private noncomputable def vR42_40 : Nat :=
  sevenBlock! R 10765 34 4 2 40 8 vR42_48

private theorem pR42_40 :
    Dense.pack ((R.drop 40).take 8) 10765 34 4 2 vR42_48 = vR42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_40 : Dense.pack (R.drop 40) 10765 34 4 2 0 = vR42_40 :=
  Dense.suffix (start := 40) (count := 8) qR42_48 pR42_40

private noncomputable def vR42_32 : Nat :=
  sevenBlock! R 10765 34 4 2 32 8 vR42_40

private theorem pR42_32 :
    Dense.pack ((R.drop 32).take 8) 10765 34 4 2 vR42_40 = vR42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_32 : Dense.pack (R.drop 32) 10765 34 4 2 0 = vR42_32 :=
  Dense.suffix (start := 32) (count := 8) qR42_40 pR42_32

private noncomputable def vR42_24 : Nat :=
  sevenBlock! R 10765 34 4 2 24 8 vR42_32

private theorem pR42_24 :
    Dense.pack ((R.drop 24).take 8) 10765 34 4 2 vR42_32 = vR42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_24 : Dense.pack (R.drop 24) 10765 34 4 2 0 = vR42_24 :=
  Dense.suffix (start := 24) (count := 8) qR42_32 pR42_24

private noncomputable def vR42_16 : Nat :=
  sevenBlock! R 10765 34 4 2 16 8 vR42_24

private theorem pR42_16 :
    Dense.pack ((R.drop 16).take 8) 10765 34 4 2 vR42_24 = vR42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_16 : Dense.pack (R.drop 16) 10765 34 4 2 0 = vR42_16 :=
  Dense.suffix (start := 16) (count := 8) qR42_24 pR42_16

private noncomputable def vR42_8 : Nat :=
  sevenBlock! R 10765 34 4 2 8 8 vR42_16

private theorem pR42_8 :
    Dense.pack ((R.drop 8).take 8) 10765 34 4 2 vR42_16 = vR42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_8 : Dense.pack (R.drop 8) 10765 34 4 2 0 = vR42_8 :=
  Dense.suffix (start := 8) (count := 8) qR42_16 pR42_8

private theorem pR42_0 :
    Dense.pack (R.take 8) 10765 34 4 2 vR42_8 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_0 : Dense.pack R 10765 34 4 2 0 = result42 :=
  Dense.first (count := 8) qR42_8 pR42_0

theorem lightA42 : Dense.widePack L 10765 34 4 2 0 = Dense.widePack R 10765 34 4 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL42_0,qR42_0]

end Erdos699.Peaks.Eight.Ord0341.P194
