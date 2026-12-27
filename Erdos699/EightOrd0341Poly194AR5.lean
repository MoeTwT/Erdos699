module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinates 5 through 7 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL50_192 : Nat :=
  sevenBlock! L 10765 21 5 0 192 3 0

private theorem qL50_192 : Dense.pack (L.drop 192) 10765 21 5 0 0 = vL50_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL50_180 : Nat :=
  sevenBlock! L 10765 21 5 0 180 12 vL50_192

private theorem pL50_180 :
    Dense.pack ((L.drop 180).take 12) 10765 21 5 0 vL50_192 = vL50_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_180 : Dense.pack (L.drop 180) 10765 21 5 0 0 = vL50_180 :=
  Dense.suffix (start := 180) (count := 12) qL50_192 pL50_180

private noncomputable def vL50_168 : Nat :=
  sevenBlock! L 10765 21 5 0 168 12 vL50_180

private theorem pL50_168 :
    Dense.pack ((L.drop 168).take 12) 10765 21 5 0 vL50_180 = vL50_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_168 : Dense.pack (L.drop 168) 10765 21 5 0 0 = vL50_168 :=
  Dense.suffix (start := 168) (count := 12) qL50_180 pL50_168

private noncomputable def vL50_156 : Nat :=
  sevenBlock! L 10765 21 5 0 156 12 vL50_168

private theorem pL50_156 :
    Dense.pack ((L.drop 156).take 12) 10765 21 5 0 vL50_168 = vL50_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_156 : Dense.pack (L.drop 156) 10765 21 5 0 0 = vL50_156 :=
  Dense.suffix (start := 156) (count := 12) qL50_168 pL50_156

private noncomputable def vL50_144 : Nat :=
  sevenBlock! L 10765 21 5 0 144 12 vL50_156

private theorem pL50_144 :
    Dense.pack ((L.drop 144).take 12) 10765 21 5 0 vL50_156 = vL50_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_144 : Dense.pack (L.drop 144) 10765 21 5 0 0 = vL50_144 :=
  Dense.suffix (start := 144) (count := 12) qL50_156 pL50_144

private noncomputable def vL50_132 : Nat :=
  sevenBlock! L 10765 21 5 0 132 12 vL50_144

private theorem pL50_132 :
    Dense.pack ((L.drop 132).take 12) 10765 21 5 0 vL50_144 = vL50_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_132 : Dense.pack (L.drop 132) 10765 21 5 0 0 = vL50_132 :=
  Dense.suffix (start := 132) (count := 12) qL50_144 pL50_132

private noncomputable def vL50_120 : Nat :=
  sevenBlock! L 10765 21 5 0 120 12 vL50_132

private theorem pL50_120 :
    Dense.pack ((L.drop 120).take 12) 10765 21 5 0 vL50_132 = vL50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_120 : Dense.pack (L.drop 120) 10765 21 5 0 0 = vL50_120 :=
  Dense.suffix (start := 120) (count := 12) qL50_132 pL50_120

private noncomputable def vL50_108 : Nat :=
  sevenBlock! L 10765 21 5 0 108 12 vL50_120

private theorem pL50_108 :
    Dense.pack ((L.drop 108).take 12) 10765 21 5 0 vL50_120 = vL50_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_108 : Dense.pack (L.drop 108) 10765 21 5 0 0 = vL50_108 :=
  Dense.suffix (start := 108) (count := 12) qL50_120 pL50_108

private noncomputable def vL50_96 : Nat :=
  sevenBlock! L 10765 21 5 0 96 12 vL50_108

private theorem pL50_96 :
    Dense.pack ((L.drop 96).take 12) 10765 21 5 0 vL50_108 = vL50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_96 : Dense.pack (L.drop 96) 10765 21 5 0 0 = vL50_96 :=
  Dense.suffix (start := 96) (count := 12) qL50_108 pL50_96

private noncomputable def vL50_84 : Nat :=
  sevenBlock! L 10765 21 5 0 84 12 vL50_96

private theorem pL50_84 :
    Dense.pack ((L.drop 84).take 12) 10765 21 5 0 vL50_96 = vL50_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_84 : Dense.pack (L.drop 84) 10765 21 5 0 0 = vL50_84 :=
  Dense.suffix (start := 84) (count := 12) qL50_96 pL50_84

private noncomputable def vL50_72 : Nat :=
  sevenBlock! L 10765 21 5 0 72 12 vL50_84

private theorem pL50_72 :
    Dense.pack ((L.drop 72).take 12) 10765 21 5 0 vL50_84 = vL50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_72 : Dense.pack (L.drop 72) 10765 21 5 0 0 = vL50_72 :=
  Dense.suffix (start := 72) (count := 12) qL50_84 pL50_72

private noncomputable def vL50_60 : Nat :=
  sevenBlock! L 10765 21 5 0 60 12 vL50_72

private theorem pL50_60 :
    Dense.pack ((L.drop 60).take 12) 10765 21 5 0 vL50_72 = vL50_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_60 : Dense.pack (L.drop 60) 10765 21 5 0 0 = vL50_60 :=
  Dense.suffix (start := 60) (count := 12) qL50_72 pL50_60

private noncomputable def vL50_48 : Nat :=
  sevenBlock! L 10765 21 5 0 48 12 vL50_60

private theorem pL50_48 :
    Dense.pack ((L.drop 48).take 12) 10765 21 5 0 vL50_60 = vL50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_48 : Dense.pack (L.drop 48) 10765 21 5 0 0 = vL50_48 :=
  Dense.suffix (start := 48) (count := 12) qL50_60 pL50_48

private noncomputable def vL50_36 : Nat :=
  sevenBlock! L 10765 21 5 0 36 12 vL50_48

private theorem pL50_36 :
    Dense.pack ((L.drop 36).take 12) 10765 21 5 0 vL50_48 = vL50_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_36 : Dense.pack (L.drop 36) 10765 21 5 0 0 = vL50_36 :=
  Dense.suffix (start := 36) (count := 12) qL50_48 pL50_36

private noncomputable def vL50_24 : Nat :=
  sevenBlock! L 10765 21 5 0 24 12 vL50_36

private theorem pL50_24 :
    Dense.pack ((L.drop 24).take 12) 10765 21 5 0 vL50_36 = vL50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_24 : Dense.pack (L.drop 24) 10765 21 5 0 0 = vL50_24 :=
  Dense.suffix (start := 24) (count := 12) qL50_36 pL50_24

private noncomputable def vL50_12 : Nat :=
  sevenBlock! L 10765 21 5 0 12 12 vL50_24

private theorem pL50_12 :
    Dense.pack ((L.drop 12).take 12) 10765 21 5 0 vL50_24 = vL50_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_12 : Dense.pack (L.drop 12) 10765 21 5 0 0 = vL50_12 :=
  Dense.suffix (start := 12) (count := 12) qL50_24 pL50_12

private noncomputable def result50 : Nat :=
  sevenBlock! L 10765 21 5 0 0 12 vL50_12

private theorem pL50_0 :
    Dense.pack (L.take 12) 10765 21 5 0 vL50_12 = result50 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_0 : Dense.pack L 10765 21 5 0 0 = result50 :=
  Dense.first (count := 12) qL50_12 pL50_0

private noncomputable def vR50_192 : Nat :=
  sevenBlock! R 10765 21 5 0 192 3 0

private theorem qR50_192 : Dense.pack (R.drop 192) 10765 21 5 0 0 = vR50_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR50_180 : Nat :=
  sevenBlock! R 10765 21 5 0 180 12 vR50_192

private theorem pR50_180 :
    Dense.pack ((R.drop 180).take 12) 10765 21 5 0 vR50_192 = vR50_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_180 : Dense.pack (R.drop 180) 10765 21 5 0 0 = vR50_180 :=
  Dense.suffix (start := 180) (count := 12) qR50_192 pR50_180

private noncomputable def vR50_168 : Nat :=
  sevenBlock! R 10765 21 5 0 168 12 vR50_180

private theorem pR50_168 :
    Dense.pack ((R.drop 168).take 12) 10765 21 5 0 vR50_180 = vR50_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_168 : Dense.pack (R.drop 168) 10765 21 5 0 0 = vR50_168 :=
  Dense.suffix (start := 168) (count := 12) qR50_180 pR50_168

private noncomputable def vR50_156 : Nat :=
  sevenBlock! R 10765 21 5 0 156 12 vR50_168

private theorem pR50_156 :
    Dense.pack ((R.drop 156).take 12) 10765 21 5 0 vR50_168 = vR50_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_156 : Dense.pack (R.drop 156) 10765 21 5 0 0 = vR50_156 :=
  Dense.suffix (start := 156) (count := 12) qR50_168 pR50_156

private noncomputable def vR50_144 : Nat :=
  sevenBlock! R 10765 21 5 0 144 12 vR50_156

private theorem pR50_144 :
    Dense.pack ((R.drop 144).take 12) 10765 21 5 0 vR50_156 = vR50_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_144 : Dense.pack (R.drop 144) 10765 21 5 0 0 = vR50_144 :=
  Dense.suffix (start := 144) (count := 12) qR50_156 pR50_144

private noncomputable def vR50_132 : Nat :=
  sevenBlock! R 10765 21 5 0 132 12 vR50_144

private theorem pR50_132 :
    Dense.pack ((R.drop 132).take 12) 10765 21 5 0 vR50_144 = vR50_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_132 : Dense.pack (R.drop 132) 10765 21 5 0 0 = vR50_132 :=
  Dense.suffix (start := 132) (count := 12) qR50_144 pR50_132

private noncomputable def vR50_120 : Nat :=
  sevenBlock! R 10765 21 5 0 120 12 vR50_132

private theorem pR50_120 :
    Dense.pack ((R.drop 120).take 12) 10765 21 5 0 vR50_132 = vR50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_120 : Dense.pack (R.drop 120) 10765 21 5 0 0 = vR50_120 :=
  Dense.suffix (start := 120) (count := 12) qR50_132 pR50_120

private noncomputable def vR50_108 : Nat :=
  sevenBlock! R 10765 21 5 0 108 12 vR50_120

private theorem pR50_108 :
    Dense.pack ((R.drop 108).take 12) 10765 21 5 0 vR50_120 = vR50_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_108 : Dense.pack (R.drop 108) 10765 21 5 0 0 = vR50_108 :=
  Dense.suffix (start := 108) (count := 12) qR50_120 pR50_108

private noncomputable def vR50_96 : Nat :=
  sevenBlock! R 10765 21 5 0 96 12 vR50_108

private theorem pR50_96 :
    Dense.pack ((R.drop 96).take 12) 10765 21 5 0 vR50_108 = vR50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_96 : Dense.pack (R.drop 96) 10765 21 5 0 0 = vR50_96 :=
  Dense.suffix (start := 96) (count := 12) qR50_108 pR50_96

private noncomputable def vR50_84 : Nat :=
  sevenBlock! R 10765 21 5 0 84 12 vR50_96

private theorem pR50_84 :
    Dense.pack ((R.drop 84).take 12) 10765 21 5 0 vR50_96 = vR50_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_84 : Dense.pack (R.drop 84) 10765 21 5 0 0 = vR50_84 :=
  Dense.suffix (start := 84) (count := 12) qR50_96 pR50_84

private noncomputable def vR50_72 : Nat :=
  sevenBlock! R 10765 21 5 0 72 12 vR50_84

private theorem pR50_72 :
    Dense.pack ((R.drop 72).take 12) 10765 21 5 0 vR50_84 = vR50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_72 : Dense.pack (R.drop 72) 10765 21 5 0 0 = vR50_72 :=
  Dense.suffix (start := 72) (count := 12) qR50_84 pR50_72

private noncomputable def vR50_60 : Nat :=
  sevenBlock! R 10765 21 5 0 60 12 vR50_72

private theorem pR50_60 :
    Dense.pack ((R.drop 60).take 12) 10765 21 5 0 vR50_72 = vR50_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_60 : Dense.pack (R.drop 60) 10765 21 5 0 0 = vR50_60 :=
  Dense.suffix (start := 60) (count := 12) qR50_72 pR50_60

private noncomputable def vR50_48 : Nat :=
  sevenBlock! R 10765 21 5 0 48 12 vR50_60

private theorem pR50_48 :
    Dense.pack ((R.drop 48).take 12) 10765 21 5 0 vR50_60 = vR50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_48 : Dense.pack (R.drop 48) 10765 21 5 0 0 = vR50_48 :=
  Dense.suffix (start := 48) (count := 12) qR50_60 pR50_48

private noncomputable def vR50_36 : Nat :=
  sevenBlock! R 10765 21 5 0 36 12 vR50_48

private theorem pR50_36 :
    Dense.pack ((R.drop 36).take 12) 10765 21 5 0 vR50_48 = vR50_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_36 : Dense.pack (R.drop 36) 10765 21 5 0 0 = vR50_36 :=
  Dense.suffix (start := 36) (count := 12) qR50_48 pR50_36

private noncomputable def vR50_24 : Nat :=
  sevenBlock! R 10765 21 5 0 24 12 vR50_36

private theorem pR50_24 :
    Dense.pack ((R.drop 24).take 12) 10765 21 5 0 vR50_36 = vR50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_24 : Dense.pack (R.drop 24) 10765 21 5 0 0 = vR50_24 :=
  Dense.suffix (start := 24) (count := 12) qR50_36 pR50_24

private noncomputable def vR50_12 : Nat :=
  sevenBlock! R 10765 21 5 0 12 12 vR50_24

private theorem pR50_12 :
    Dense.pack ((R.drop 12).take 12) 10765 21 5 0 vR50_24 = vR50_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_12 : Dense.pack (R.drop 12) 10765 21 5 0 0 = vR50_12 :=
  Dense.suffix (start := 12) (count := 12) qR50_24 pR50_12

private theorem pR50_0 :
    Dense.pack (R.take 12) 10765 21 5 0 vR50_12 = result50 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_0 : Dense.pack R 10765 21 5 0 0 = result50 :=
  Dense.first (count := 12) qR50_12 pR50_0

private theorem check50 : Dense.widePack L 10765 21 5 0 0 = Dense.widePack R 10765 21 5 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL50_0,qR50_0]

private noncomputable def vL51_192 : Nat :=
  sevenBlock! L 10765 22 5 1 192 3 0

private theorem qL51_192 : Dense.pack (L.drop 192) 10765 22 5 1 0 = vL51_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL51_184 : Nat :=
  sevenBlock! L 10765 22 5 1 184 8 vL51_192

private theorem pL51_184 :
    Dense.pack ((L.drop 184).take 8) 10765 22 5 1 vL51_192 = vL51_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_184 : Dense.pack (L.drop 184) 10765 22 5 1 0 = vL51_184 :=
  Dense.suffix (start := 184) (count := 8) qL51_192 pL51_184

private noncomputable def vL51_176 : Nat :=
  sevenBlock! L 10765 22 5 1 176 8 vL51_184

private theorem pL51_176 :
    Dense.pack ((L.drop 176).take 8) 10765 22 5 1 vL51_184 = vL51_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_176 : Dense.pack (L.drop 176) 10765 22 5 1 0 = vL51_176 :=
  Dense.suffix (start := 176) (count := 8) qL51_184 pL51_176

private noncomputable def vL51_168 : Nat :=
  sevenBlock! L 10765 22 5 1 168 8 vL51_176

private theorem pL51_168 :
    Dense.pack ((L.drop 168).take 8) 10765 22 5 1 vL51_176 = vL51_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_168 : Dense.pack (L.drop 168) 10765 22 5 1 0 = vL51_168 :=
  Dense.suffix (start := 168) (count := 8) qL51_176 pL51_168

private noncomputable def vL51_160 : Nat :=
  sevenBlock! L 10765 22 5 1 160 8 vL51_168

private theorem pL51_160 :
    Dense.pack ((L.drop 160).take 8) 10765 22 5 1 vL51_168 = vL51_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_160 : Dense.pack (L.drop 160) 10765 22 5 1 0 = vL51_160 :=
  Dense.suffix (start := 160) (count := 8) qL51_168 pL51_160

private noncomputable def vL51_152 : Nat :=
  sevenBlock! L 10765 22 5 1 152 8 vL51_160

private theorem pL51_152 :
    Dense.pack ((L.drop 152).take 8) 10765 22 5 1 vL51_160 = vL51_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_152 : Dense.pack (L.drop 152) 10765 22 5 1 0 = vL51_152 :=
  Dense.suffix (start := 152) (count := 8) qL51_160 pL51_152

private noncomputable def vL51_144 : Nat :=
  sevenBlock! L 10765 22 5 1 144 8 vL51_152

private theorem pL51_144 :
    Dense.pack ((L.drop 144).take 8) 10765 22 5 1 vL51_152 = vL51_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_144 : Dense.pack (L.drop 144) 10765 22 5 1 0 = vL51_144 :=
  Dense.suffix (start := 144) (count := 8) qL51_152 pL51_144

private noncomputable def vL51_136 : Nat :=
  sevenBlock! L 10765 22 5 1 136 8 vL51_144

private theorem pL51_136 :
    Dense.pack ((L.drop 136).take 8) 10765 22 5 1 vL51_144 = vL51_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_136 : Dense.pack (L.drop 136) 10765 22 5 1 0 = vL51_136 :=
  Dense.suffix (start := 136) (count := 8) qL51_144 pL51_136

private noncomputable def vL51_128 : Nat :=
  sevenBlock! L 10765 22 5 1 128 8 vL51_136

private theorem pL51_128 :
    Dense.pack ((L.drop 128).take 8) 10765 22 5 1 vL51_136 = vL51_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_128 : Dense.pack (L.drop 128) 10765 22 5 1 0 = vL51_128 :=
  Dense.suffix (start := 128) (count := 8) qL51_136 pL51_128

private noncomputable def vL51_120 : Nat :=
  sevenBlock! L 10765 22 5 1 120 8 vL51_128

private theorem pL51_120 :
    Dense.pack ((L.drop 120).take 8) 10765 22 5 1 vL51_128 = vL51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_120 : Dense.pack (L.drop 120) 10765 22 5 1 0 = vL51_120 :=
  Dense.suffix (start := 120) (count := 8) qL51_128 pL51_120

private noncomputable def vL51_112 : Nat :=
  sevenBlock! L 10765 22 5 1 112 8 vL51_120

private theorem pL51_112 :
    Dense.pack ((L.drop 112).take 8) 10765 22 5 1 vL51_120 = vL51_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_112 : Dense.pack (L.drop 112) 10765 22 5 1 0 = vL51_112 :=
  Dense.suffix (start := 112) (count := 8) qL51_120 pL51_112

private noncomputable def vL51_104 : Nat :=
  sevenBlock! L 10765 22 5 1 104 8 vL51_112

private theorem pL51_104 :
    Dense.pack ((L.drop 104).take 8) 10765 22 5 1 vL51_112 = vL51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_104 : Dense.pack (L.drop 104) 10765 22 5 1 0 = vL51_104 :=
  Dense.suffix (start := 104) (count := 8) qL51_112 pL51_104

private noncomputable def vL51_96 : Nat :=
  sevenBlock! L 10765 22 5 1 96 8 vL51_104

private theorem pL51_96 :
    Dense.pack ((L.drop 96).take 8) 10765 22 5 1 vL51_104 = vL51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_96 : Dense.pack (L.drop 96) 10765 22 5 1 0 = vL51_96 :=
  Dense.suffix (start := 96) (count := 8) qL51_104 pL51_96

private noncomputable def vL51_88 : Nat :=
  sevenBlock! L 10765 22 5 1 88 8 vL51_96

private theorem pL51_88 :
    Dense.pack ((L.drop 88).take 8) 10765 22 5 1 vL51_96 = vL51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_88 : Dense.pack (L.drop 88) 10765 22 5 1 0 = vL51_88 :=
  Dense.suffix (start := 88) (count := 8) qL51_96 pL51_88

private noncomputable def vL51_80 : Nat :=
  sevenBlock! L 10765 22 5 1 80 8 vL51_88

private theorem pL51_80 :
    Dense.pack ((L.drop 80).take 8) 10765 22 5 1 vL51_88 = vL51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_80 : Dense.pack (L.drop 80) 10765 22 5 1 0 = vL51_80 :=
  Dense.suffix (start := 80) (count := 8) qL51_88 pL51_80

private noncomputable def vL51_72 : Nat :=
  sevenBlock! L 10765 22 5 1 72 8 vL51_80

private theorem pL51_72 :
    Dense.pack ((L.drop 72).take 8) 10765 22 5 1 vL51_80 = vL51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_72 : Dense.pack (L.drop 72) 10765 22 5 1 0 = vL51_72 :=
  Dense.suffix (start := 72) (count := 8) qL51_80 pL51_72

private noncomputable def vL51_64 : Nat :=
  sevenBlock! L 10765 22 5 1 64 8 vL51_72

private theorem pL51_64 :
    Dense.pack ((L.drop 64).take 8) 10765 22 5 1 vL51_72 = vL51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_64 : Dense.pack (L.drop 64) 10765 22 5 1 0 = vL51_64 :=
  Dense.suffix (start := 64) (count := 8) qL51_72 pL51_64

private noncomputable def vL51_56 : Nat :=
  sevenBlock! L 10765 22 5 1 56 8 vL51_64

private theorem pL51_56 :
    Dense.pack ((L.drop 56).take 8) 10765 22 5 1 vL51_64 = vL51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_56 : Dense.pack (L.drop 56) 10765 22 5 1 0 = vL51_56 :=
  Dense.suffix (start := 56) (count := 8) qL51_64 pL51_56

private noncomputable def vL51_48 : Nat :=
  sevenBlock! L 10765 22 5 1 48 8 vL51_56

private theorem pL51_48 :
    Dense.pack ((L.drop 48).take 8) 10765 22 5 1 vL51_56 = vL51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_48 : Dense.pack (L.drop 48) 10765 22 5 1 0 = vL51_48 :=
  Dense.suffix (start := 48) (count := 8) qL51_56 pL51_48

private noncomputable def vL51_40 : Nat :=
  sevenBlock! L 10765 22 5 1 40 8 vL51_48

private theorem pL51_40 :
    Dense.pack ((L.drop 40).take 8) 10765 22 5 1 vL51_48 = vL51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_40 : Dense.pack (L.drop 40) 10765 22 5 1 0 = vL51_40 :=
  Dense.suffix (start := 40) (count := 8) qL51_48 pL51_40

private noncomputable def vL51_32 : Nat :=
  sevenBlock! L 10765 22 5 1 32 8 vL51_40

private theorem pL51_32 :
    Dense.pack ((L.drop 32).take 8) 10765 22 5 1 vL51_40 = vL51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_32 : Dense.pack (L.drop 32) 10765 22 5 1 0 = vL51_32 :=
  Dense.suffix (start := 32) (count := 8) qL51_40 pL51_32

private noncomputable def vL51_24 : Nat :=
  sevenBlock! L 10765 22 5 1 24 8 vL51_32

private theorem pL51_24 :
    Dense.pack ((L.drop 24).take 8) 10765 22 5 1 vL51_32 = vL51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_24 : Dense.pack (L.drop 24) 10765 22 5 1 0 = vL51_24 :=
  Dense.suffix (start := 24) (count := 8) qL51_32 pL51_24

private noncomputable def vL51_16 : Nat :=
  sevenBlock! L 10765 22 5 1 16 8 vL51_24

private theorem pL51_16 :
    Dense.pack ((L.drop 16).take 8) 10765 22 5 1 vL51_24 = vL51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_16 : Dense.pack (L.drop 16) 10765 22 5 1 0 = vL51_16 :=
  Dense.suffix (start := 16) (count := 8) qL51_24 pL51_16

private noncomputable def vL51_8 : Nat :=
  sevenBlock! L 10765 22 5 1 8 8 vL51_16

private theorem pL51_8 :
    Dense.pack ((L.drop 8).take 8) 10765 22 5 1 vL51_16 = vL51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_8 : Dense.pack (L.drop 8) 10765 22 5 1 0 = vL51_8 :=
  Dense.suffix (start := 8) (count := 8) qL51_16 pL51_8

private noncomputable def result51 : Nat :=
  sevenBlock! L 10765 22 5 1 0 8 vL51_8

private theorem pL51_0 :
    Dense.pack (L.take 8) 10765 22 5 1 vL51_8 = result51 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_0 : Dense.pack L 10765 22 5 1 0 = result51 :=
  Dense.first (count := 8) qL51_8 pL51_0

private noncomputable def vR51_192 : Nat :=
  sevenBlock! R 10765 22 5 1 192 3 0

private theorem qR51_192 : Dense.pack (R.drop 192) 10765 22 5 1 0 = vR51_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR51_184 : Nat :=
  sevenBlock! R 10765 22 5 1 184 8 vR51_192

private theorem pR51_184 :
    Dense.pack ((R.drop 184).take 8) 10765 22 5 1 vR51_192 = vR51_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_184 : Dense.pack (R.drop 184) 10765 22 5 1 0 = vR51_184 :=
  Dense.suffix (start := 184) (count := 8) qR51_192 pR51_184

private noncomputable def vR51_176 : Nat :=
  sevenBlock! R 10765 22 5 1 176 8 vR51_184

private theorem pR51_176 :
    Dense.pack ((R.drop 176).take 8) 10765 22 5 1 vR51_184 = vR51_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_176 : Dense.pack (R.drop 176) 10765 22 5 1 0 = vR51_176 :=
  Dense.suffix (start := 176) (count := 8) qR51_184 pR51_176

private noncomputable def vR51_168 : Nat :=
  sevenBlock! R 10765 22 5 1 168 8 vR51_176

private theorem pR51_168 :
    Dense.pack ((R.drop 168).take 8) 10765 22 5 1 vR51_176 = vR51_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_168 : Dense.pack (R.drop 168) 10765 22 5 1 0 = vR51_168 :=
  Dense.suffix (start := 168) (count := 8) qR51_176 pR51_168

private noncomputable def vR51_160 : Nat :=
  sevenBlock! R 10765 22 5 1 160 8 vR51_168

private theorem pR51_160 :
    Dense.pack ((R.drop 160).take 8) 10765 22 5 1 vR51_168 = vR51_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_160 : Dense.pack (R.drop 160) 10765 22 5 1 0 = vR51_160 :=
  Dense.suffix (start := 160) (count := 8) qR51_168 pR51_160

private noncomputable def vR51_152 : Nat :=
  sevenBlock! R 10765 22 5 1 152 8 vR51_160

private theorem pR51_152 :
    Dense.pack ((R.drop 152).take 8) 10765 22 5 1 vR51_160 = vR51_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_152 : Dense.pack (R.drop 152) 10765 22 5 1 0 = vR51_152 :=
  Dense.suffix (start := 152) (count := 8) qR51_160 pR51_152

private noncomputable def vR51_144 : Nat :=
  sevenBlock! R 10765 22 5 1 144 8 vR51_152

private theorem pR51_144 :
    Dense.pack ((R.drop 144).take 8) 10765 22 5 1 vR51_152 = vR51_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_144 : Dense.pack (R.drop 144) 10765 22 5 1 0 = vR51_144 :=
  Dense.suffix (start := 144) (count := 8) qR51_152 pR51_144

private noncomputable def vR51_136 : Nat :=
  sevenBlock! R 10765 22 5 1 136 8 vR51_144

private theorem pR51_136 :
    Dense.pack ((R.drop 136).take 8) 10765 22 5 1 vR51_144 = vR51_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_136 : Dense.pack (R.drop 136) 10765 22 5 1 0 = vR51_136 :=
  Dense.suffix (start := 136) (count := 8) qR51_144 pR51_136

private noncomputable def vR51_128 : Nat :=
  sevenBlock! R 10765 22 5 1 128 8 vR51_136

private theorem pR51_128 :
    Dense.pack ((R.drop 128).take 8) 10765 22 5 1 vR51_136 = vR51_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_128 : Dense.pack (R.drop 128) 10765 22 5 1 0 = vR51_128 :=
  Dense.suffix (start := 128) (count := 8) qR51_136 pR51_128

private noncomputable def vR51_120 : Nat :=
  sevenBlock! R 10765 22 5 1 120 8 vR51_128

private theorem pR51_120 :
    Dense.pack ((R.drop 120).take 8) 10765 22 5 1 vR51_128 = vR51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_120 : Dense.pack (R.drop 120) 10765 22 5 1 0 = vR51_120 :=
  Dense.suffix (start := 120) (count := 8) qR51_128 pR51_120

private noncomputable def vR51_112 : Nat :=
  sevenBlock! R 10765 22 5 1 112 8 vR51_120

private theorem pR51_112 :
    Dense.pack ((R.drop 112).take 8) 10765 22 5 1 vR51_120 = vR51_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_112 : Dense.pack (R.drop 112) 10765 22 5 1 0 = vR51_112 :=
  Dense.suffix (start := 112) (count := 8) qR51_120 pR51_112

private noncomputable def vR51_104 : Nat :=
  sevenBlock! R 10765 22 5 1 104 8 vR51_112

private theorem pR51_104 :
    Dense.pack ((R.drop 104).take 8) 10765 22 5 1 vR51_112 = vR51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_104 : Dense.pack (R.drop 104) 10765 22 5 1 0 = vR51_104 :=
  Dense.suffix (start := 104) (count := 8) qR51_112 pR51_104

private noncomputable def vR51_96 : Nat :=
  sevenBlock! R 10765 22 5 1 96 8 vR51_104

private theorem pR51_96 :
    Dense.pack ((R.drop 96).take 8) 10765 22 5 1 vR51_104 = vR51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_96 : Dense.pack (R.drop 96) 10765 22 5 1 0 = vR51_96 :=
  Dense.suffix (start := 96) (count := 8) qR51_104 pR51_96

private noncomputable def vR51_88 : Nat :=
  sevenBlock! R 10765 22 5 1 88 8 vR51_96

private theorem pR51_88 :
    Dense.pack ((R.drop 88).take 8) 10765 22 5 1 vR51_96 = vR51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_88 : Dense.pack (R.drop 88) 10765 22 5 1 0 = vR51_88 :=
  Dense.suffix (start := 88) (count := 8) qR51_96 pR51_88

private noncomputable def vR51_80 : Nat :=
  sevenBlock! R 10765 22 5 1 80 8 vR51_88

private theorem pR51_80 :
    Dense.pack ((R.drop 80).take 8) 10765 22 5 1 vR51_88 = vR51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_80 : Dense.pack (R.drop 80) 10765 22 5 1 0 = vR51_80 :=
  Dense.suffix (start := 80) (count := 8) qR51_88 pR51_80

private noncomputable def vR51_72 : Nat :=
  sevenBlock! R 10765 22 5 1 72 8 vR51_80

private theorem pR51_72 :
    Dense.pack ((R.drop 72).take 8) 10765 22 5 1 vR51_80 = vR51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_72 : Dense.pack (R.drop 72) 10765 22 5 1 0 = vR51_72 :=
  Dense.suffix (start := 72) (count := 8) qR51_80 pR51_72

private noncomputable def vR51_64 : Nat :=
  sevenBlock! R 10765 22 5 1 64 8 vR51_72

private theorem pR51_64 :
    Dense.pack ((R.drop 64).take 8) 10765 22 5 1 vR51_72 = vR51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_64 : Dense.pack (R.drop 64) 10765 22 5 1 0 = vR51_64 :=
  Dense.suffix (start := 64) (count := 8) qR51_72 pR51_64

private noncomputable def vR51_56 : Nat :=
  sevenBlock! R 10765 22 5 1 56 8 vR51_64

private theorem pR51_56 :
    Dense.pack ((R.drop 56).take 8) 10765 22 5 1 vR51_64 = vR51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_56 : Dense.pack (R.drop 56) 10765 22 5 1 0 = vR51_56 :=
  Dense.suffix (start := 56) (count := 8) qR51_64 pR51_56

private noncomputable def vR51_48 : Nat :=
  sevenBlock! R 10765 22 5 1 48 8 vR51_56

private theorem pR51_48 :
    Dense.pack ((R.drop 48).take 8) 10765 22 5 1 vR51_56 = vR51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_48 : Dense.pack (R.drop 48) 10765 22 5 1 0 = vR51_48 :=
  Dense.suffix (start := 48) (count := 8) qR51_56 pR51_48

private noncomputable def vR51_40 : Nat :=
  sevenBlock! R 10765 22 5 1 40 8 vR51_48

private theorem pR51_40 :
    Dense.pack ((R.drop 40).take 8) 10765 22 5 1 vR51_48 = vR51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_40 : Dense.pack (R.drop 40) 10765 22 5 1 0 = vR51_40 :=
  Dense.suffix (start := 40) (count := 8) qR51_48 pR51_40

private noncomputable def vR51_32 : Nat :=
  sevenBlock! R 10765 22 5 1 32 8 vR51_40

private theorem pR51_32 :
    Dense.pack ((R.drop 32).take 8) 10765 22 5 1 vR51_40 = vR51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_32 : Dense.pack (R.drop 32) 10765 22 5 1 0 = vR51_32 :=
  Dense.suffix (start := 32) (count := 8) qR51_40 pR51_32

private noncomputable def vR51_24 : Nat :=
  sevenBlock! R 10765 22 5 1 24 8 vR51_32

private theorem pR51_24 :
    Dense.pack ((R.drop 24).take 8) 10765 22 5 1 vR51_32 = vR51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_24 : Dense.pack (R.drop 24) 10765 22 5 1 0 = vR51_24 :=
  Dense.suffix (start := 24) (count := 8) qR51_32 pR51_24

private noncomputable def vR51_16 : Nat :=
  sevenBlock! R 10765 22 5 1 16 8 vR51_24

private theorem pR51_16 :
    Dense.pack ((R.drop 16).take 8) 10765 22 5 1 vR51_24 = vR51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_16 : Dense.pack (R.drop 16) 10765 22 5 1 0 = vR51_16 :=
  Dense.suffix (start := 16) (count := 8) qR51_24 pR51_16

private noncomputable def vR51_8 : Nat :=
  sevenBlock! R 10765 22 5 1 8 8 vR51_16

private theorem pR51_8 :
    Dense.pack ((R.drop 8).take 8) 10765 22 5 1 vR51_16 = vR51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_8 : Dense.pack (R.drop 8) 10765 22 5 1 0 = vR51_8 :=
  Dense.suffix (start := 8) (count := 8) qR51_16 pR51_8

private theorem pR51_0 :
    Dense.pack (R.take 8) 10765 22 5 1 vR51_8 = result51 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_0 : Dense.pack R 10765 22 5 1 0 = result51 :=
  Dense.first (count := 8) qR51_8 pR51_0

private theorem check51 : Dense.widePack L 10765 22 5 1 0 = Dense.widePack R 10765 22 5 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL51_0,qR51_0]

private noncomputable def vL52_192 : Nat :=
  sevenBlock! L 10765 27 5 2 192 3 0

private theorem qL52_192 : Dense.pack (L.drop 192) 10765 27 5 2 0 = vL52_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL52_184 : Nat :=
  sevenBlock! L 10765 27 5 2 184 8 vL52_192

private theorem pL52_184 :
    Dense.pack ((L.drop 184).take 8) 10765 27 5 2 vL52_192 = vL52_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_184 : Dense.pack (L.drop 184) 10765 27 5 2 0 = vL52_184 :=
  Dense.suffix (start := 184) (count := 8) qL52_192 pL52_184

private noncomputable def vL52_176 : Nat :=
  sevenBlock! L 10765 27 5 2 176 8 vL52_184

private theorem pL52_176 :
    Dense.pack ((L.drop 176).take 8) 10765 27 5 2 vL52_184 = vL52_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_176 : Dense.pack (L.drop 176) 10765 27 5 2 0 = vL52_176 :=
  Dense.suffix (start := 176) (count := 8) qL52_184 pL52_176

private noncomputable def vL52_168 : Nat :=
  sevenBlock! L 10765 27 5 2 168 8 vL52_176

private theorem pL52_168 :
    Dense.pack ((L.drop 168).take 8) 10765 27 5 2 vL52_176 = vL52_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_168 : Dense.pack (L.drop 168) 10765 27 5 2 0 = vL52_168 :=
  Dense.suffix (start := 168) (count := 8) qL52_176 pL52_168

private noncomputable def vL52_160 : Nat :=
  sevenBlock! L 10765 27 5 2 160 8 vL52_168

private theorem pL52_160 :
    Dense.pack ((L.drop 160).take 8) 10765 27 5 2 vL52_168 = vL52_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_160 : Dense.pack (L.drop 160) 10765 27 5 2 0 = vL52_160 :=
  Dense.suffix (start := 160) (count := 8) qL52_168 pL52_160

private noncomputable def vL52_152 : Nat :=
  sevenBlock! L 10765 27 5 2 152 8 vL52_160

private theorem pL52_152 :
    Dense.pack ((L.drop 152).take 8) 10765 27 5 2 vL52_160 = vL52_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_152 : Dense.pack (L.drop 152) 10765 27 5 2 0 = vL52_152 :=
  Dense.suffix (start := 152) (count := 8) qL52_160 pL52_152

private noncomputable def vL52_144 : Nat :=
  sevenBlock! L 10765 27 5 2 144 8 vL52_152

private theorem pL52_144 :
    Dense.pack ((L.drop 144).take 8) 10765 27 5 2 vL52_152 = vL52_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_144 : Dense.pack (L.drop 144) 10765 27 5 2 0 = vL52_144 :=
  Dense.suffix (start := 144) (count := 8) qL52_152 pL52_144

private noncomputable def vL52_136 : Nat :=
  sevenBlock! L 10765 27 5 2 136 8 vL52_144

private theorem pL52_136 :
    Dense.pack ((L.drop 136).take 8) 10765 27 5 2 vL52_144 = vL52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_136 : Dense.pack (L.drop 136) 10765 27 5 2 0 = vL52_136 :=
  Dense.suffix (start := 136) (count := 8) qL52_144 pL52_136

private noncomputable def vL52_128 : Nat :=
  sevenBlock! L 10765 27 5 2 128 8 vL52_136

private theorem pL52_128 :
    Dense.pack ((L.drop 128).take 8) 10765 27 5 2 vL52_136 = vL52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_128 : Dense.pack (L.drop 128) 10765 27 5 2 0 = vL52_128 :=
  Dense.suffix (start := 128) (count := 8) qL52_136 pL52_128

private noncomputable def vL52_120 : Nat :=
  sevenBlock! L 10765 27 5 2 120 8 vL52_128

private theorem pL52_120 :
    Dense.pack ((L.drop 120).take 8) 10765 27 5 2 vL52_128 = vL52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_120 : Dense.pack (L.drop 120) 10765 27 5 2 0 = vL52_120 :=
  Dense.suffix (start := 120) (count := 8) qL52_128 pL52_120

private noncomputable def vL52_112 : Nat :=
  sevenBlock! L 10765 27 5 2 112 8 vL52_120

private theorem pL52_112 :
    Dense.pack ((L.drop 112).take 8) 10765 27 5 2 vL52_120 = vL52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_112 : Dense.pack (L.drop 112) 10765 27 5 2 0 = vL52_112 :=
  Dense.suffix (start := 112) (count := 8) qL52_120 pL52_112

private noncomputable def vL52_104 : Nat :=
  sevenBlock! L 10765 27 5 2 104 8 vL52_112

private theorem pL52_104 :
    Dense.pack ((L.drop 104).take 8) 10765 27 5 2 vL52_112 = vL52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_104 : Dense.pack (L.drop 104) 10765 27 5 2 0 = vL52_104 :=
  Dense.suffix (start := 104) (count := 8) qL52_112 pL52_104

private noncomputable def vL52_96 : Nat :=
  sevenBlock! L 10765 27 5 2 96 8 vL52_104

private theorem pL52_96 :
    Dense.pack ((L.drop 96).take 8) 10765 27 5 2 vL52_104 = vL52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_96 : Dense.pack (L.drop 96) 10765 27 5 2 0 = vL52_96 :=
  Dense.suffix (start := 96) (count := 8) qL52_104 pL52_96

private noncomputable def vL52_88 : Nat :=
  sevenBlock! L 10765 27 5 2 88 8 vL52_96

private theorem pL52_88 :
    Dense.pack ((L.drop 88).take 8) 10765 27 5 2 vL52_96 = vL52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_88 : Dense.pack (L.drop 88) 10765 27 5 2 0 = vL52_88 :=
  Dense.suffix (start := 88) (count := 8) qL52_96 pL52_88

private noncomputable def vL52_80 : Nat :=
  sevenBlock! L 10765 27 5 2 80 8 vL52_88

private theorem pL52_80 :
    Dense.pack ((L.drop 80).take 8) 10765 27 5 2 vL52_88 = vL52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_80 : Dense.pack (L.drop 80) 10765 27 5 2 0 = vL52_80 :=
  Dense.suffix (start := 80) (count := 8) qL52_88 pL52_80

private noncomputable def vL52_72 : Nat :=
  sevenBlock! L 10765 27 5 2 72 8 vL52_80

private theorem pL52_72 :
    Dense.pack ((L.drop 72).take 8) 10765 27 5 2 vL52_80 = vL52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_72 : Dense.pack (L.drop 72) 10765 27 5 2 0 = vL52_72 :=
  Dense.suffix (start := 72) (count := 8) qL52_80 pL52_72

private noncomputable def vL52_64 : Nat :=
  sevenBlock! L 10765 27 5 2 64 8 vL52_72

private theorem pL52_64 :
    Dense.pack ((L.drop 64).take 8) 10765 27 5 2 vL52_72 = vL52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_64 : Dense.pack (L.drop 64) 10765 27 5 2 0 = vL52_64 :=
  Dense.suffix (start := 64) (count := 8) qL52_72 pL52_64

private noncomputable def vL52_56 : Nat :=
  sevenBlock! L 10765 27 5 2 56 8 vL52_64

private theorem pL52_56 :
    Dense.pack ((L.drop 56).take 8) 10765 27 5 2 vL52_64 = vL52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_56 : Dense.pack (L.drop 56) 10765 27 5 2 0 = vL52_56 :=
  Dense.suffix (start := 56) (count := 8) qL52_64 pL52_56

private noncomputable def vL52_48 : Nat :=
  sevenBlock! L 10765 27 5 2 48 8 vL52_56

private theorem pL52_48 :
    Dense.pack ((L.drop 48).take 8) 10765 27 5 2 vL52_56 = vL52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_48 : Dense.pack (L.drop 48) 10765 27 5 2 0 = vL52_48 :=
  Dense.suffix (start := 48) (count := 8) qL52_56 pL52_48

private noncomputable def vL52_40 : Nat :=
  sevenBlock! L 10765 27 5 2 40 8 vL52_48

private theorem pL52_40 :
    Dense.pack ((L.drop 40).take 8) 10765 27 5 2 vL52_48 = vL52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_40 : Dense.pack (L.drop 40) 10765 27 5 2 0 = vL52_40 :=
  Dense.suffix (start := 40) (count := 8) qL52_48 pL52_40

private noncomputable def vL52_32 : Nat :=
  sevenBlock! L 10765 27 5 2 32 8 vL52_40

private theorem pL52_32 :
    Dense.pack ((L.drop 32).take 8) 10765 27 5 2 vL52_40 = vL52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_32 : Dense.pack (L.drop 32) 10765 27 5 2 0 = vL52_32 :=
  Dense.suffix (start := 32) (count := 8) qL52_40 pL52_32

private noncomputable def vL52_24 : Nat :=
  sevenBlock! L 10765 27 5 2 24 8 vL52_32

private theorem pL52_24 :
    Dense.pack ((L.drop 24).take 8) 10765 27 5 2 vL52_32 = vL52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_24 : Dense.pack (L.drop 24) 10765 27 5 2 0 = vL52_24 :=
  Dense.suffix (start := 24) (count := 8) qL52_32 pL52_24

private noncomputable def vL52_16 : Nat :=
  sevenBlock! L 10765 27 5 2 16 8 vL52_24

private theorem pL52_16 :
    Dense.pack ((L.drop 16).take 8) 10765 27 5 2 vL52_24 = vL52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_16 : Dense.pack (L.drop 16) 10765 27 5 2 0 = vL52_16 :=
  Dense.suffix (start := 16) (count := 8) qL52_24 pL52_16

private noncomputable def vL52_8 : Nat :=
  sevenBlock! L 10765 27 5 2 8 8 vL52_16

private theorem pL52_8 :
    Dense.pack ((L.drop 8).take 8) 10765 27 5 2 vL52_16 = vL52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_8 : Dense.pack (L.drop 8) 10765 27 5 2 0 = vL52_8 :=
  Dense.suffix (start := 8) (count := 8) qL52_16 pL52_8

private noncomputable def result52 : Nat :=
  sevenBlock! L 10765 27 5 2 0 8 vL52_8

private theorem pL52_0 :
    Dense.pack (L.take 8) 10765 27 5 2 vL52_8 = result52 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_0 : Dense.pack L 10765 27 5 2 0 = result52 :=
  Dense.first (count := 8) qL52_8 pL52_0

private noncomputable def vR52_192 : Nat :=
  sevenBlock! R 10765 27 5 2 192 3 0

private theorem qR52_192 : Dense.pack (R.drop 192) 10765 27 5 2 0 = vR52_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR52_184 : Nat :=
  sevenBlock! R 10765 27 5 2 184 8 vR52_192

private theorem pR52_184 :
    Dense.pack ((R.drop 184).take 8) 10765 27 5 2 vR52_192 = vR52_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_184 : Dense.pack (R.drop 184) 10765 27 5 2 0 = vR52_184 :=
  Dense.suffix (start := 184) (count := 8) qR52_192 pR52_184

private noncomputable def vR52_176 : Nat :=
  sevenBlock! R 10765 27 5 2 176 8 vR52_184

private theorem pR52_176 :
    Dense.pack ((R.drop 176).take 8) 10765 27 5 2 vR52_184 = vR52_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_176 : Dense.pack (R.drop 176) 10765 27 5 2 0 = vR52_176 :=
  Dense.suffix (start := 176) (count := 8) qR52_184 pR52_176

private noncomputable def vR52_168 : Nat :=
  sevenBlock! R 10765 27 5 2 168 8 vR52_176

private theorem pR52_168 :
    Dense.pack ((R.drop 168).take 8) 10765 27 5 2 vR52_176 = vR52_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_168 : Dense.pack (R.drop 168) 10765 27 5 2 0 = vR52_168 :=
  Dense.suffix (start := 168) (count := 8) qR52_176 pR52_168

private noncomputable def vR52_160 : Nat :=
  sevenBlock! R 10765 27 5 2 160 8 vR52_168

private theorem pR52_160 :
    Dense.pack ((R.drop 160).take 8) 10765 27 5 2 vR52_168 = vR52_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_160 : Dense.pack (R.drop 160) 10765 27 5 2 0 = vR52_160 :=
  Dense.suffix (start := 160) (count := 8) qR52_168 pR52_160

private noncomputable def vR52_152 : Nat :=
  sevenBlock! R 10765 27 5 2 152 8 vR52_160

private theorem pR52_152 :
    Dense.pack ((R.drop 152).take 8) 10765 27 5 2 vR52_160 = vR52_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_152 : Dense.pack (R.drop 152) 10765 27 5 2 0 = vR52_152 :=
  Dense.suffix (start := 152) (count := 8) qR52_160 pR52_152

private noncomputable def vR52_144 : Nat :=
  sevenBlock! R 10765 27 5 2 144 8 vR52_152

private theorem pR52_144 :
    Dense.pack ((R.drop 144).take 8) 10765 27 5 2 vR52_152 = vR52_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_144 : Dense.pack (R.drop 144) 10765 27 5 2 0 = vR52_144 :=
  Dense.suffix (start := 144) (count := 8) qR52_152 pR52_144

private noncomputable def vR52_136 : Nat :=
  sevenBlock! R 10765 27 5 2 136 8 vR52_144

private theorem pR52_136 :
    Dense.pack ((R.drop 136).take 8) 10765 27 5 2 vR52_144 = vR52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_136 : Dense.pack (R.drop 136) 10765 27 5 2 0 = vR52_136 :=
  Dense.suffix (start := 136) (count := 8) qR52_144 pR52_136

private noncomputable def vR52_128 : Nat :=
  sevenBlock! R 10765 27 5 2 128 8 vR52_136

private theorem pR52_128 :
    Dense.pack ((R.drop 128).take 8) 10765 27 5 2 vR52_136 = vR52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_128 : Dense.pack (R.drop 128) 10765 27 5 2 0 = vR52_128 :=
  Dense.suffix (start := 128) (count := 8) qR52_136 pR52_128

private noncomputable def vR52_120 : Nat :=
  sevenBlock! R 10765 27 5 2 120 8 vR52_128

private theorem pR52_120 :
    Dense.pack ((R.drop 120).take 8) 10765 27 5 2 vR52_128 = vR52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_120 : Dense.pack (R.drop 120) 10765 27 5 2 0 = vR52_120 :=
  Dense.suffix (start := 120) (count := 8) qR52_128 pR52_120

private noncomputable def vR52_112 : Nat :=
  sevenBlock! R 10765 27 5 2 112 8 vR52_120

private theorem pR52_112 :
    Dense.pack ((R.drop 112).take 8) 10765 27 5 2 vR52_120 = vR52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_112 : Dense.pack (R.drop 112) 10765 27 5 2 0 = vR52_112 :=
  Dense.suffix (start := 112) (count := 8) qR52_120 pR52_112

private noncomputable def vR52_104 : Nat :=
  sevenBlock! R 10765 27 5 2 104 8 vR52_112

private theorem pR52_104 :
    Dense.pack ((R.drop 104).take 8) 10765 27 5 2 vR52_112 = vR52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_104 : Dense.pack (R.drop 104) 10765 27 5 2 0 = vR52_104 :=
  Dense.suffix (start := 104) (count := 8) qR52_112 pR52_104

private noncomputable def vR52_96 : Nat :=
  sevenBlock! R 10765 27 5 2 96 8 vR52_104

private theorem pR52_96 :
    Dense.pack ((R.drop 96).take 8) 10765 27 5 2 vR52_104 = vR52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_96 : Dense.pack (R.drop 96) 10765 27 5 2 0 = vR52_96 :=
  Dense.suffix (start := 96) (count := 8) qR52_104 pR52_96

private noncomputable def vR52_88 : Nat :=
  sevenBlock! R 10765 27 5 2 88 8 vR52_96

private theorem pR52_88 :
    Dense.pack ((R.drop 88).take 8) 10765 27 5 2 vR52_96 = vR52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_88 : Dense.pack (R.drop 88) 10765 27 5 2 0 = vR52_88 :=
  Dense.suffix (start := 88) (count := 8) qR52_96 pR52_88

private noncomputable def vR52_80 : Nat :=
  sevenBlock! R 10765 27 5 2 80 8 vR52_88

private theorem pR52_80 :
    Dense.pack ((R.drop 80).take 8) 10765 27 5 2 vR52_88 = vR52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_80 : Dense.pack (R.drop 80) 10765 27 5 2 0 = vR52_80 :=
  Dense.suffix (start := 80) (count := 8) qR52_88 pR52_80

private noncomputable def vR52_72 : Nat :=
  sevenBlock! R 10765 27 5 2 72 8 vR52_80

private theorem pR52_72 :
    Dense.pack ((R.drop 72).take 8) 10765 27 5 2 vR52_80 = vR52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_72 : Dense.pack (R.drop 72) 10765 27 5 2 0 = vR52_72 :=
  Dense.suffix (start := 72) (count := 8) qR52_80 pR52_72

private noncomputable def vR52_64 : Nat :=
  sevenBlock! R 10765 27 5 2 64 8 vR52_72

private theorem pR52_64 :
    Dense.pack ((R.drop 64).take 8) 10765 27 5 2 vR52_72 = vR52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_64 : Dense.pack (R.drop 64) 10765 27 5 2 0 = vR52_64 :=
  Dense.suffix (start := 64) (count := 8) qR52_72 pR52_64

private noncomputable def vR52_56 : Nat :=
  sevenBlock! R 10765 27 5 2 56 8 vR52_64

private theorem pR52_56 :
    Dense.pack ((R.drop 56).take 8) 10765 27 5 2 vR52_64 = vR52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_56 : Dense.pack (R.drop 56) 10765 27 5 2 0 = vR52_56 :=
  Dense.suffix (start := 56) (count := 8) qR52_64 pR52_56

private noncomputable def vR52_48 : Nat :=
  sevenBlock! R 10765 27 5 2 48 8 vR52_56

private theorem pR52_48 :
    Dense.pack ((R.drop 48).take 8) 10765 27 5 2 vR52_56 = vR52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_48 : Dense.pack (R.drop 48) 10765 27 5 2 0 = vR52_48 :=
  Dense.suffix (start := 48) (count := 8) qR52_56 pR52_48

private noncomputable def vR52_40 : Nat :=
  sevenBlock! R 10765 27 5 2 40 8 vR52_48

private theorem pR52_40 :
    Dense.pack ((R.drop 40).take 8) 10765 27 5 2 vR52_48 = vR52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_40 : Dense.pack (R.drop 40) 10765 27 5 2 0 = vR52_40 :=
  Dense.suffix (start := 40) (count := 8) qR52_48 pR52_40

private noncomputable def vR52_32 : Nat :=
  sevenBlock! R 10765 27 5 2 32 8 vR52_40

private theorem pR52_32 :
    Dense.pack ((R.drop 32).take 8) 10765 27 5 2 vR52_40 = vR52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_32 : Dense.pack (R.drop 32) 10765 27 5 2 0 = vR52_32 :=
  Dense.suffix (start := 32) (count := 8) qR52_40 pR52_32

private noncomputable def vR52_24 : Nat :=
  sevenBlock! R 10765 27 5 2 24 8 vR52_32

private theorem pR52_24 :
    Dense.pack ((R.drop 24).take 8) 10765 27 5 2 vR52_32 = vR52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_24 : Dense.pack (R.drop 24) 10765 27 5 2 0 = vR52_24 :=
  Dense.suffix (start := 24) (count := 8) qR52_32 pR52_24

private noncomputable def vR52_16 : Nat :=
  sevenBlock! R 10765 27 5 2 16 8 vR52_24

private theorem pR52_16 :
    Dense.pack ((R.drop 16).take 8) 10765 27 5 2 vR52_24 = vR52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_16 : Dense.pack (R.drop 16) 10765 27 5 2 0 = vR52_16 :=
  Dense.suffix (start := 16) (count := 8) qR52_24 pR52_16

private noncomputable def vR52_8 : Nat :=
  sevenBlock! R 10765 27 5 2 8 8 vR52_16

private theorem pR52_8 :
    Dense.pack ((R.drop 8).take 8) 10765 27 5 2 vR52_16 = vR52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_8 : Dense.pack (R.drop 8) 10765 27 5 2 0 = vR52_8 :=
  Dense.suffix (start := 8) (count := 8) qR52_16 pR52_8

private theorem pR52_0 :
    Dense.pack (R.take 8) 10765 27 5 2 vR52_8 = result52 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_0 : Dense.pack R 10765 27 5 2 0 = result52 :=
  Dense.first (count := 8) qR52_8 pR52_0

private theorem check52 : Dense.widePack L 10765 27 5 2 0 = Dense.widePack R 10765 27 5 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL52_0,qR52_0]

theorem rowA5 : Signed.testRow L R 10765 m axis 5 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 3 := ht
  interval_cases t
  · exact Or.inr check50
  · exact Or.inr check51
  · exact Or.inr check52

private noncomputable def vL60_192 : Nat :=
  sevenBlock! L 10765 12 6 0 192 3 0

private theorem qL60_192 : Dense.pack (L.drop 192) 10765 12 6 0 0 = vL60_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL60_180 : Nat :=
  sevenBlock! L 10765 12 6 0 180 12 vL60_192

private theorem pL60_180 :
    Dense.pack ((L.drop 180).take 12) 10765 12 6 0 vL60_192 = vL60_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_180 : Dense.pack (L.drop 180) 10765 12 6 0 0 = vL60_180 :=
  Dense.suffix (start := 180) (count := 12) qL60_192 pL60_180

private noncomputable def vL60_168 : Nat :=
  sevenBlock! L 10765 12 6 0 168 12 vL60_180

private theorem pL60_168 :
    Dense.pack ((L.drop 168).take 12) 10765 12 6 0 vL60_180 = vL60_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_168 : Dense.pack (L.drop 168) 10765 12 6 0 0 = vL60_168 :=
  Dense.suffix (start := 168) (count := 12) qL60_180 pL60_168

private noncomputable def vL60_156 : Nat :=
  sevenBlock! L 10765 12 6 0 156 12 vL60_168

private theorem pL60_156 :
    Dense.pack ((L.drop 156).take 12) 10765 12 6 0 vL60_168 = vL60_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_156 : Dense.pack (L.drop 156) 10765 12 6 0 0 = vL60_156 :=
  Dense.suffix (start := 156) (count := 12) qL60_168 pL60_156

private noncomputable def vL60_144 : Nat :=
  sevenBlock! L 10765 12 6 0 144 12 vL60_156

private theorem pL60_144 :
    Dense.pack ((L.drop 144).take 12) 10765 12 6 0 vL60_156 = vL60_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_144 : Dense.pack (L.drop 144) 10765 12 6 0 0 = vL60_144 :=
  Dense.suffix (start := 144) (count := 12) qL60_156 pL60_144

private noncomputable def vL60_132 : Nat :=
  sevenBlock! L 10765 12 6 0 132 12 vL60_144

private theorem pL60_132 :
    Dense.pack ((L.drop 132).take 12) 10765 12 6 0 vL60_144 = vL60_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_132 : Dense.pack (L.drop 132) 10765 12 6 0 0 = vL60_132 :=
  Dense.suffix (start := 132) (count := 12) qL60_144 pL60_132

private noncomputable def vL60_120 : Nat :=
  sevenBlock! L 10765 12 6 0 120 12 vL60_132

private theorem pL60_120 :
    Dense.pack ((L.drop 120).take 12) 10765 12 6 0 vL60_132 = vL60_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_120 : Dense.pack (L.drop 120) 10765 12 6 0 0 = vL60_120 :=
  Dense.suffix (start := 120) (count := 12) qL60_132 pL60_120

private noncomputable def vL60_108 : Nat :=
  sevenBlock! L 10765 12 6 0 108 12 vL60_120

private theorem pL60_108 :
    Dense.pack ((L.drop 108).take 12) 10765 12 6 0 vL60_120 = vL60_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_108 : Dense.pack (L.drop 108) 10765 12 6 0 0 = vL60_108 :=
  Dense.suffix (start := 108) (count := 12) qL60_120 pL60_108

private noncomputable def vL60_96 : Nat :=
  sevenBlock! L 10765 12 6 0 96 12 vL60_108

private theorem pL60_96 :
    Dense.pack ((L.drop 96).take 12) 10765 12 6 0 vL60_108 = vL60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_96 : Dense.pack (L.drop 96) 10765 12 6 0 0 = vL60_96 :=
  Dense.suffix (start := 96) (count := 12) qL60_108 pL60_96

private noncomputable def vL60_84 : Nat :=
  sevenBlock! L 10765 12 6 0 84 12 vL60_96

private theorem pL60_84 :
    Dense.pack ((L.drop 84).take 12) 10765 12 6 0 vL60_96 = vL60_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_84 : Dense.pack (L.drop 84) 10765 12 6 0 0 = vL60_84 :=
  Dense.suffix (start := 84) (count := 12) qL60_96 pL60_84

private noncomputable def vL60_72 : Nat :=
  sevenBlock! L 10765 12 6 0 72 12 vL60_84

private theorem pL60_72 :
    Dense.pack ((L.drop 72).take 12) 10765 12 6 0 vL60_84 = vL60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_72 : Dense.pack (L.drop 72) 10765 12 6 0 0 = vL60_72 :=
  Dense.suffix (start := 72) (count := 12) qL60_84 pL60_72

private noncomputable def vL60_60 : Nat :=
  sevenBlock! L 10765 12 6 0 60 12 vL60_72

private theorem pL60_60 :
    Dense.pack ((L.drop 60).take 12) 10765 12 6 0 vL60_72 = vL60_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_60 : Dense.pack (L.drop 60) 10765 12 6 0 0 = vL60_60 :=
  Dense.suffix (start := 60) (count := 12) qL60_72 pL60_60

private noncomputable def vL60_48 : Nat :=
  sevenBlock! L 10765 12 6 0 48 12 vL60_60

private theorem pL60_48 :
    Dense.pack ((L.drop 48).take 12) 10765 12 6 0 vL60_60 = vL60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_48 : Dense.pack (L.drop 48) 10765 12 6 0 0 = vL60_48 :=
  Dense.suffix (start := 48) (count := 12) qL60_60 pL60_48

private noncomputable def vL60_36 : Nat :=
  sevenBlock! L 10765 12 6 0 36 12 vL60_48

private theorem pL60_36 :
    Dense.pack ((L.drop 36).take 12) 10765 12 6 0 vL60_48 = vL60_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_36 : Dense.pack (L.drop 36) 10765 12 6 0 0 = vL60_36 :=
  Dense.suffix (start := 36) (count := 12) qL60_48 pL60_36

private noncomputable def vL60_24 : Nat :=
  sevenBlock! L 10765 12 6 0 24 12 vL60_36

private theorem pL60_24 :
    Dense.pack ((L.drop 24).take 12) 10765 12 6 0 vL60_36 = vL60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_24 : Dense.pack (L.drop 24) 10765 12 6 0 0 = vL60_24 :=
  Dense.suffix (start := 24) (count := 12) qL60_36 pL60_24

private noncomputable def vL60_12 : Nat :=
  sevenBlock! L 10765 12 6 0 12 12 vL60_24

private theorem pL60_12 :
    Dense.pack ((L.drop 12).take 12) 10765 12 6 0 vL60_24 = vL60_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_12 : Dense.pack (L.drop 12) 10765 12 6 0 0 = vL60_12 :=
  Dense.suffix (start := 12) (count := 12) qL60_24 pL60_12

private noncomputable def result60 : Nat :=
  sevenBlock! L 10765 12 6 0 0 12 vL60_12

private theorem pL60_0 :
    Dense.pack (L.take 12) 10765 12 6 0 vL60_12 = result60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_0 : Dense.pack L 10765 12 6 0 0 = result60 :=
  Dense.first (count := 12) qL60_12 pL60_0

private noncomputable def vR60_192 : Nat :=
  sevenBlock! R 10765 12 6 0 192 3 0

private theorem qR60_192 : Dense.pack (R.drop 192) 10765 12 6 0 0 = vR60_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR60_180 : Nat :=
  sevenBlock! R 10765 12 6 0 180 12 vR60_192

private theorem pR60_180 :
    Dense.pack ((R.drop 180).take 12) 10765 12 6 0 vR60_192 = vR60_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_180 : Dense.pack (R.drop 180) 10765 12 6 0 0 = vR60_180 :=
  Dense.suffix (start := 180) (count := 12) qR60_192 pR60_180

private noncomputable def vR60_168 : Nat :=
  sevenBlock! R 10765 12 6 0 168 12 vR60_180

private theorem pR60_168 :
    Dense.pack ((R.drop 168).take 12) 10765 12 6 0 vR60_180 = vR60_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_168 : Dense.pack (R.drop 168) 10765 12 6 0 0 = vR60_168 :=
  Dense.suffix (start := 168) (count := 12) qR60_180 pR60_168

private noncomputable def vR60_156 : Nat :=
  sevenBlock! R 10765 12 6 0 156 12 vR60_168

private theorem pR60_156 :
    Dense.pack ((R.drop 156).take 12) 10765 12 6 0 vR60_168 = vR60_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_156 : Dense.pack (R.drop 156) 10765 12 6 0 0 = vR60_156 :=
  Dense.suffix (start := 156) (count := 12) qR60_168 pR60_156

private noncomputable def vR60_144 : Nat :=
  sevenBlock! R 10765 12 6 0 144 12 vR60_156

private theorem pR60_144 :
    Dense.pack ((R.drop 144).take 12) 10765 12 6 0 vR60_156 = vR60_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_144 : Dense.pack (R.drop 144) 10765 12 6 0 0 = vR60_144 :=
  Dense.suffix (start := 144) (count := 12) qR60_156 pR60_144

private noncomputable def vR60_132 : Nat :=
  sevenBlock! R 10765 12 6 0 132 12 vR60_144

private theorem pR60_132 :
    Dense.pack ((R.drop 132).take 12) 10765 12 6 0 vR60_144 = vR60_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_132 : Dense.pack (R.drop 132) 10765 12 6 0 0 = vR60_132 :=
  Dense.suffix (start := 132) (count := 12) qR60_144 pR60_132

private noncomputable def vR60_120 : Nat :=
  sevenBlock! R 10765 12 6 0 120 12 vR60_132

private theorem pR60_120 :
    Dense.pack ((R.drop 120).take 12) 10765 12 6 0 vR60_132 = vR60_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_120 : Dense.pack (R.drop 120) 10765 12 6 0 0 = vR60_120 :=
  Dense.suffix (start := 120) (count := 12) qR60_132 pR60_120

private noncomputable def vR60_108 : Nat :=
  sevenBlock! R 10765 12 6 0 108 12 vR60_120

private theorem pR60_108 :
    Dense.pack ((R.drop 108).take 12) 10765 12 6 0 vR60_120 = vR60_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_108 : Dense.pack (R.drop 108) 10765 12 6 0 0 = vR60_108 :=
  Dense.suffix (start := 108) (count := 12) qR60_120 pR60_108

private noncomputable def vR60_96 : Nat :=
  sevenBlock! R 10765 12 6 0 96 12 vR60_108

private theorem pR60_96 :
    Dense.pack ((R.drop 96).take 12) 10765 12 6 0 vR60_108 = vR60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_96 : Dense.pack (R.drop 96) 10765 12 6 0 0 = vR60_96 :=
  Dense.suffix (start := 96) (count := 12) qR60_108 pR60_96

private noncomputable def vR60_84 : Nat :=
  sevenBlock! R 10765 12 6 0 84 12 vR60_96

private theorem pR60_84 :
    Dense.pack ((R.drop 84).take 12) 10765 12 6 0 vR60_96 = vR60_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_84 : Dense.pack (R.drop 84) 10765 12 6 0 0 = vR60_84 :=
  Dense.suffix (start := 84) (count := 12) qR60_96 pR60_84

private noncomputable def vR60_72 : Nat :=
  sevenBlock! R 10765 12 6 0 72 12 vR60_84

private theorem pR60_72 :
    Dense.pack ((R.drop 72).take 12) 10765 12 6 0 vR60_84 = vR60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_72 : Dense.pack (R.drop 72) 10765 12 6 0 0 = vR60_72 :=
  Dense.suffix (start := 72) (count := 12) qR60_84 pR60_72

private noncomputable def vR60_60 : Nat :=
  sevenBlock! R 10765 12 6 0 60 12 vR60_72

private theorem pR60_60 :
    Dense.pack ((R.drop 60).take 12) 10765 12 6 0 vR60_72 = vR60_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_60 : Dense.pack (R.drop 60) 10765 12 6 0 0 = vR60_60 :=
  Dense.suffix (start := 60) (count := 12) qR60_72 pR60_60

private noncomputable def vR60_48 : Nat :=
  sevenBlock! R 10765 12 6 0 48 12 vR60_60

private theorem pR60_48 :
    Dense.pack ((R.drop 48).take 12) 10765 12 6 0 vR60_60 = vR60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_48 : Dense.pack (R.drop 48) 10765 12 6 0 0 = vR60_48 :=
  Dense.suffix (start := 48) (count := 12) qR60_60 pR60_48

private noncomputable def vR60_36 : Nat :=
  sevenBlock! R 10765 12 6 0 36 12 vR60_48

private theorem pR60_36 :
    Dense.pack ((R.drop 36).take 12) 10765 12 6 0 vR60_48 = vR60_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_36 : Dense.pack (R.drop 36) 10765 12 6 0 0 = vR60_36 :=
  Dense.suffix (start := 36) (count := 12) qR60_48 pR60_36

private noncomputable def vR60_24 : Nat :=
  sevenBlock! R 10765 12 6 0 24 12 vR60_36

private theorem pR60_24 :
    Dense.pack ((R.drop 24).take 12) 10765 12 6 0 vR60_36 = vR60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_24 : Dense.pack (R.drop 24) 10765 12 6 0 0 = vR60_24 :=
  Dense.suffix (start := 24) (count := 12) qR60_36 pR60_24

private noncomputable def vR60_12 : Nat :=
  sevenBlock! R 10765 12 6 0 12 12 vR60_24

private theorem pR60_12 :
    Dense.pack ((R.drop 12).take 12) 10765 12 6 0 vR60_24 = vR60_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_12 : Dense.pack (R.drop 12) 10765 12 6 0 0 = vR60_12 :=
  Dense.suffix (start := 12) (count := 12) qR60_24 pR60_12

private theorem pR60_0 :
    Dense.pack (R.take 12) 10765 12 6 0 vR60_12 = result60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_0 : Dense.pack R 10765 12 6 0 0 = result60 :=
  Dense.first (count := 12) qR60_12 pR60_0

private theorem check60 : Dense.widePack L 10765 12 6 0 0 = Dense.widePack R 10765 12 6 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL60_0,qR60_0]

private noncomputable def vL61_192 : Nat :=
  sevenBlock! L 10765 15 6 1 192 3 0

private theorem qL61_192 : Dense.pack (L.drop 192) 10765 15 6 1 0 = vL61_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL61_180 : Nat :=
  sevenBlock! L 10765 15 6 1 180 12 vL61_192

private theorem pL61_180 :
    Dense.pack ((L.drop 180).take 12) 10765 15 6 1 vL61_192 = vL61_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_180 : Dense.pack (L.drop 180) 10765 15 6 1 0 = vL61_180 :=
  Dense.suffix (start := 180) (count := 12) qL61_192 pL61_180

private noncomputable def vL61_168 : Nat :=
  sevenBlock! L 10765 15 6 1 168 12 vL61_180

private theorem pL61_168 :
    Dense.pack ((L.drop 168).take 12) 10765 15 6 1 vL61_180 = vL61_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_168 : Dense.pack (L.drop 168) 10765 15 6 1 0 = vL61_168 :=
  Dense.suffix (start := 168) (count := 12) qL61_180 pL61_168

private noncomputable def vL61_156 : Nat :=
  sevenBlock! L 10765 15 6 1 156 12 vL61_168

private theorem pL61_156 :
    Dense.pack ((L.drop 156).take 12) 10765 15 6 1 vL61_168 = vL61_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_156 : Dense.pack (L.drop 156) 10765 15 6 1 0 = vL61_156 :=
  Dense.suffix (start := 156) (count := 12) qL61_168 pL61_156

private noncomputable def vL61_144 : Nat :=
  sevenBlock! L 10765 15 6 1 144 12 vL61_156

private theorem pL61_144 :
    Dense.pack ((L.drop 144).take 12) 10765 15 6 1 vL61_156 = vL61_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_144 : Dense.pack (L.drop 144) 10765 15 6 1 0 = vL61_144 :=
  Dense.suffix (start := 144) (count := 12) qL61_156 pL61_144

private noncomputable def vL61_132 : Nat :=
  sevenBlock! L 10765 15 6 1 132 12 vL61_144

private theorem pL61_132 :
    Dense.pack ((L.drop 132).take 12) 10765 15 6 1 vL61_144 = vL61_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_132 : Dense.pack (L.drop 132) 10765 15 6 1 0 = vL61_132 :=
  Dense.suffix (start := 132) (count := 12) qL61_144 pL61_132

private noncomputable def vL61_120 : Nat :=
  sevenBlock! L 10765 15 6 1 120 12 vL61_132

private theorem pL61_120 :
    Dense.pack ((L.drop 120).take 12) 10765 15 6 1 vL61_132 = vL61_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_120 : Dense.pack (L.drop 120) 10765 15 6 1 0 = vL61_120 :=
  Dense.suffix (start := 120) (count := 12) qL61_132 pL61_120

private noncomputable def vL61_108 : Nat :=
  sevenBlock! L 10765 15 6 1 108 12 vL61_120

private theorem pL61_108 :
    Dense.pack ((L.drop 108).take 12) 10765 15 6 1 vL61_120 = vL61_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_108 : Dense.pack (L.drop 108) 10765 15 6 1 0 = vL61_108 :=
  Dense.suffix (start := 108) (count := 12) qL61_120 pL61_108

private noncomputable def vL61_96 : Nat :=
  sevenBlock! L 10765 15 6 1 96 12 vL61_108

private theorem pL61_96 :
    Dense.pack ((L.drop 96).take 12) 10765 15 6 1 vL61_108 = vL61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_96 : Dense.pack (L.drop 96) 10765 15 6 1 0 = vL61_96 :=
  Dense.suffix (start := 96) (count := 12) qL61_108 pL61_96

private noncomputable def vL61_84 : Nat :=
  sevenBlock! L 10765 15 6 1 84 12 vL61_96

private theorem pL61_84 :
    Dense.pack ((L.drop 84).take 12) 10765 15 6 1 vL61_96 = vL61_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_84 : Dense.pack (L.drop 84) 10765 15 6 1 0 = vL61_84 :=
  Dense.suffix (start := 84) (count := 12) qL61_96 pL61_84

private noncomputable def vL61_72 : Nat :=
  sevenBlock! L 10765 15 6 1 72 12 vL61_84

private theorem pL61_72 :
    Dense.pack ((L.drop 72).take 12) 10765 15 6 1 vL61_84 = vL61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_72 : Dense.pack (L.drop 72) 10765 15 6 1 0 = vL61_72 :=
  Dense.suffix (start := 72) (count := 12) qL61_84 pL61_72

private noncomputable def vL61_60 : Nat :=
  sevenBlock! L 10765 15 6 1 60 12 vL61_72

private theorem pL61_60 :
    Dense.pack ((L.drop 60).take 12) 10765 15 6 1 vL61_72 = vL61_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_60 : Dense.pack (L.drop 60) 10765 15 6 1 0 = vL61_60 :=
  Dense.suffix (start := 60) (count := 12) qL61_72 pL61_60

private noncomputable def vL61_48 : Nat :=
  sevenBlock! L 10765 15 6 1 48 12 vL61_60

private theorem pL61_48 :
    Dense.pack ((L.drop 48).take 12) 10765 15 6 1 vL61_60 = vL61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_48 : Dense.pack (L.drop 48) 10765 15 6 1 0 = vL61_48 :=
  Dense.suffix (start := 48) (count := 12) qL61_60 pL61_48

private noncomputable def vL61_36 : Nat :=
  sevenBlock! L 10765 15 6 1 36 12 vL61_48

private theorem pL61_36 :
    Dense.pack ((L.drop 36).take 12) 10765 15 6 1 vL61_48 = vL61_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_36 : Dense.pack (L.drop 36) 10765 15 6 1 0 = vL61_36 :=
  Dense.suffix (start := 36) (count := 12) qL61_48 pL61_36

private noncomputable def vL61_24 : Nat :=
  sevenBlock! L 10765 15 6 1 24 12 vL61_36

private theorem pL61_24 :
    Dense.pack ((L.drop 24).take 12) 10765 15 6 1 vL61_36 = vL61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_24 : Dense.pack (L.drop 24) 10765 15 6 1 0 = vL61_24 :=
  Dense.suffix (start := 24) (count := 12) qL61_36 pL61_24

private noncomputable def vL61_12 : Nat :=
  sevenBlock! L 10765 15 6 1 12 12 vL61_24

private theorem pL61_12 :
    Dense.pack ((L.drop 12).take 12) 10765 15 6 1 vL61_24 = vL61_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_12 : Dense.pack (L.drop 12) 10765 15 6 1 0 = vL61_12 :=
  Dense.suffix (start := 12) (count := 12) qL61_24 pL61_12

private noncomputable def result61 : Nat :=
  sevenBlock! L 10765 15 6 1 0 12 vL61_12

private theorem pL61_0 :
    Dense.pack (L.take 12) 10765 15 6 1 vL61_12 = result61 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_0 : Dense.pack L 10765 15 6 1 0 = result61 :=
  Dense.first (count := 12) qL61_12 pL61_0

private noncomputable def vR61_192 : Nat :=
  sevenBlock! R 10765 15 6 1 192 3 0

private theorem qR61_192 : Dense.pack (R.drop 192) 10765 15 6 1 0 = vR61_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR61_180 : Nat :=
  sevenBlock! R 10765 15 6 1 180 12 vR61_192

private theorem pR61_180 :
    Dense.pack ((R.drop 180).take 12) 10765 15 6 1 vR61_192 = vR61_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_180 : Dense.pack (R.drop 180) 10765 15 6 1 0 = vR61_180 :=
  Dense.suffix (start := 180) (count := 12) qR61_192 pR61_180

private noncomputable def vR61_168 : Nat :=
  sevenBlock! R 10765 15 6 1 168 12 vR61_180

private theorem pR61_168 :
    Dense.pack ((R.drop 168).take 12) 10765 15 6 1 vR61_180 = vR61_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_168 : Dense.pack (R.drop 168) 10765 15 6 1 0 = vR61_168 :=
  Dense.suffix (start := 168) (count := 12) qR61_180 pR61_168

private noncomputable def vR61_156 : Nat :=
  sevenBlock! R 10765 15 6 1 156 12 vR61_168

private theorem pR61_156 :
    Dense.pack ((R.drop 156).take 12) 10765 15 6 1 vR61_168 = vR61_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_156 : Dense.pack (R.drop 156) 10765 15 6 1 0 = vR61_156 :=
  Dense.suffix (start := 156) (count := 12) qR61_168 pR61_156

private noncomputable def vR61_144 : Nat :=
  sevenBlock! R 10765 15 6 1 144 12 vR61_156

private theorem pR61_144 :
    Dense.pack ((R.drop 144).take 12) 10765 15 6 1 vR61_156 = vR61_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_144 : Dense.pack (R.drop 144) 10765 15 6 1 0 = vR61_144 :=
  Dense.suffix (start := 144) (count := 12) qR61_156 pR61_144

private noncomputable def vR61_132 : Nat :=
  sevenBlock! R 10765 15 6 1 132 12 vR61_144

private theorem pR61_132 :
    Dense.pack ((R.drop 132).take 12) 10765 15 6 1 vR61_144 = vR61_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_132 : Dense.pack (R.drop 132) 10765 15 6 1 0 = vR61_132 :=
  Dense.suffix (start := 132) (count := 12) qR61_144 pR61_132

private noncomputable def vR61_120 : Nat :=
  sevenBlock! R 10765 15 6 1 120 12 vR61_132

private theorem pR61_120 :
    Dense.pack ((R.drop 120).take 12) 10765 15 6 1 vR61_132 = vR61_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_120 : Dense.pack (R.drop 120) 10765 15 6 1 0 = vR61_120 :=
  Dense.suffix (start := 120) (count := 12) qR61_132 pR61_120

private noncomputable def vR61_108 : Nat :=
  sevenBlock! R 10765 15 6 1 108 12 vR61_120

private theorem pR61_108 :
    Dense.pack ((R.drop 108).take 12) 10765 15 6 1 vR61_120 = vR61_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_108 : Dense.pack (R.drop 108) 10765 15 6 1 0 = vR61_108 :=
  Dense.suffix (start := 108) (count := 12) qR61_120 pR61_108

private noncomputable def vR61_96 : Nat :=
  sevenBlock! R 10765 15 6 1 96 12 vR61_108

private theorem pR61_96 :
    Dense.pack ((R.drop 96).take 12) 10765 15 6 1 vR61_108 = vR61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_96 : Dense.pack (R.drop 96) 10765 15 6 1 0 = vR61_96 :=
  Dense.suffix (start := 96) (count := 12) qR61_108 pR61_96

private noncomputable def vR61_84 : Nat :=
  sevenBlock! R 10765 15 6 1 84 12 vR61_96

private theorem pR61_84 :
    Dense.pack ((R.drop 84).take 12) 10765 15 6 1 vR61_96 = vR61_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_84 : Dense.pack (R.drop 84) 10765 15 6 1 0 = vR61_84 :=
  Dense.suffix (start := 84) (count := 12) qR61_96 pR61_84

private noncomputable def vR61_72 : Nat :=
  sevenBlock! R 10765 15 6 1 72 12 vR61_84

private theorem pR61_72 :
    Dense.pack ((R.drop 72).take 12) 10765 15 6 1 vR61_84 = vR61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_72 : Dense.pack (R.drop 72) 10765 15 6 1 0 = vR61_72 :=
  Dense.suffix (start := 72) (count := 12) qR61_84 pR61_72

private noncomputable def vR61_60 : Nat :=
  sevenBlock! R 10765 15 6 1 60 12 vR61_72

private theorem pR61_60 :
    Dense.pack ((R.drop 60).take 12) 10765 15 6 1 vR61_72 = vR61_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_60 : Dense.pack (R.drop 60) 10765 15 6 1 0 = vR61_60 :=
  Dense.suffix (start := 60) (count := 12) qR61_72 pR61_60

private noncomputable def vR61_48 : Nat :=
  sevenBlock! R 10765 15 6 1 48 12 vR61_60

private theorem pR61_48 :
    Dense.pack ((R.drop 48).take 12) 10765 15 6 1 vR61_60 = vR61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_48 : Dense.pack (R.drop 48) 10765 15 6 1 0 = vR61_48 :=
  Dense.suffix (start := 48) (count := 12) qR61_60 pR61_48

private noncomputable def vR61_36 : Nat :=
  sevenBlock! R 10765 15 6 1 36 12 vR61_48

private theorem pR61_36 :
    Dense.pack ((R.drop 36).take 12) 10765 15 6 1 vR61_48 = vR61_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_36 : Dense.pack (R.drop 36) 10765 15 6 1 0 = vR61_36 :=
  Dense.suffix (start := 36) (count := 12) qR61_48 pR61_36

private noncomputable def vR61_24 : Nat :=
  sevenBlock! R 10765 15 6 1 24 12 vR61_36

private theorem pR61_24 :
    Dense.pack ((R.drop 24).take 12) 10765 15 6 1 vR61_36 = vR61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_24 : Dense.pack (R.drop 24) 10765 15 6 1 0 = vR61_24 :=
  Dense.suffix (start := 24) (count := 12) qR61_36 pR61_24

private noncomputable def vR61_12 : Nat :=
  sevenBlock! R 10765 15 6 1 12 12 vR61_24

private theorem pR61_12 :
    Dense.pack ((R.drop 12).take 12) 10765 15 6 1 vR61_24 = vR61_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_12 : Dense.pack (R.drop 12) 10765 15 6 1 0 = vR61_12 :=
  Dense.suffix (start := 12) (count := 12) qR61_24 pR61_12

private theorem pR61_0 :
    Dense.pack (R.take 12) 10765 15 6 1 vR61_12 = result61 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_0 : Dense.pack R 10765 15 6 1 0 = result61 :=
  Dense.first (count := 12) qR61_12 pR61_0

private theorem check61 : Dense.widePack L 10765 15 6 1 0 = Dense.widePack R 10765 15 6 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL61_0,qR61_0]

theorem rowA6 : Signed.testRow L R 10765 m axis 6 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 2 := ht
  interval_cases t
  · exact Or.inr check60
  · exact Or.inr check61

private noncomputable def vL70_192 : Nat :=
  sevenBlock! L 10765 5 7 0 192 3 0

private theorem qL70_192 : Dense.pack (L.drop 192) 10765 5 7 0 0 = vL70_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL70_180 : Nat :=
  sevenBlock! L 10765 5 7 0 180 12 vL70_192

private theorem pL70_180 :
    Dense.pack ((L.drop 180).take 12) 10765 5 7 0 vL70_192 = vL70_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_180 : Dense.pack (L.drop 180) 10765 5 7 0 0 = vL70_180 :=
  Dense.suffix (start := 180) (count := 12) qL70_192 pL70_180

private noncomputable def vL70_168 : Nat :=
  sevenBlock! L 10765 5 7 0 168 12 vL70_180

private theorem pL70_168 :
    Dense.pack ((L.drop 168).take 12) 10765 5 7 0 vL70_180 = vL70_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_168 : Dense.pack (L.drop 168) 10765 5 7 0 0 = vL70_168 :=
  Dense.suffix (start := 168) (count := 12) qL70_180 pL70_168

private noncomputable def vL70_156 : Nat :=
  sevenBlock! L 10765 5 7 0 156 12 vL70_168

private theorem pL70_156 :
    Dense.pack ((L.drop 156).take 12) 10765 5 7 0 vL70_168 = vL70_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_156 : Dense.pack (L.drop 156) 10765 5 7 0 0 = vL70_156 :=
  Dense.suffix (start := 156) (count := 12) qL70_168 pL70_156

private noncomputable def vL70_144 : Nat :=
  sevenBlock! L 10765 5 7 0 144 12 vL70_156

private theorem pL70_144 :
    Dense.pack ((L.drop 144).take 12) 10765 5 7 0 vL70_156 = vL70_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_144 : Dense.pack (L.drop 144) 10765 5 7 0 0 = vL70_144 :=
  Dense.suffix (start := 144) (count := 12) qL70_156 pL70_144

private noncomputable def vL70_132 : Nat :=
  sevenBlock! L 10765 5 7 0 132 12 vL70_144

private theorem pL70_132 :
    Dense.pack ((L.drop 132).take 12) 10765 5 7 0 vL70_144 = vL70_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_132 : Dense.pack (L.drop 132) 10765 5 7 0 0 = vL70_132 :=
  Dense.suffix (start := 132) (count := 12) qL70_144 pL70_132

private noncomputable def vL70_120 : Nat :=
  sevenBlock! L 10765 5 7 0 120 12 vL70_132

private theorem pL70_120 :
    Dense.pack ((L.drop 120).take 12) 10765 5 7 0 vL70_132 = vL70_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_120 : Dense.pack (L.drop 120) 10765 5 7 0 0 = vL70_120 :=
  Dense.suffix (start := 120) (count := 12) qL70_132 pL70_120

private noncomputable def vL70_108 : Nat :=
  sevenBlock! L 10765 5 7 0 108 12 vL70_120

private theorem pL70_108 :
    Dense.pack ((L.drop 108).take 12) 10765 5 7 0 vL70_120 = vL70_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_108 : Dense.pack (L.drop 108) 10765 5 7 0 0 = vL70_108 :=
  Dense.suffix (start := 108) (count := 12) qL70_120 pL70_108

private noncomputable def vL70_96 : Nat :=
  sevenBlock! L 10765 5 7 0 96 12 vL70_108

private theorem pL70_96 :
    Dense.pack ((L.drop 96).take 12) 10765 5 7 0 vL70_108 = vL70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_96 : Dense.pack (L.drop 96) 10765 5 7 0 0 = vL70_96 :=
  Dense.suffix (start := 96) (count := 12) qL70_108 pL70_96

private noncomputable def vL70_84 : Nat :=
  sevenBlock! L 10765 5 7 0 84 12 vL70_96

private theorem pL70_84 :
    Dense.pack ((L.drop 84).take 12) 10765 5 7 0 vL70_96 = vL70_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_84 : Dense.pack (L.drop 84) 10765 5 7 0 0 = vL70_84 :=
  Dense.suffix (start := 84) (count := 12) qL70_96 pL70_84

private noncomputable def vL70_72 : Nat :=
  sevenBlock! L 10765 5 7 0 72 12 vL70_84

private theorem pL70_72 :
    Dense.pack ((L.drop 72).take 12) 10765 5 7 0 vL70_84 = vL70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_72 : Dense.pack (L.drop 72) 10765 5 7 0 0 = vL70_72 :=
  Dense.suffix (start := 72) (count := 12) qL70_84 pL70_72

private noncomputable def vL70_60 : Nat :=
  sevenBlock! L 10765 5 7 0 60 12 vL70_72

private theorem pL70_60 :
    Dense.pack ((L.drop 60).take 12) 10765 5 7 0 vL70_72 = vL70_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_60 : Dense.pack (L.drop 60) 10765 5 7 0 0 = vL70_60 :=
  Dense.suffix (start := 60) (count := 12) qL70_72 pL70_60

private noncomputable def vL70_48 : Nat :=
  sevenBlock! L 10765 5 7 0 48 12 vL70_60

private theorem pL70_48 :
    Dense.pack ((L.drop 48).take 12) 10765 5 7 0 vL70_60 = vL70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_48 : Dense.pack (L.drop 48) 10765 5 7 0 0 = vL70_48 :=
  Dense.suffix (start := 48) (count := 12) qL70_60 pL70_48

private noncomputable def vL70_36 : Nat :=
  sevenBlock! L 10765 5 7 0 36 12 vL70_48

private theorem pL70_36 :
    Dense.pack ((L.drop 36).take 12) 10765 5 7 0 vL70_48 = vL70_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_36 : Dense.pack (L.drop 36) 10765 5 7 0 0 = vL70_36 :=
  Dense.suffix (start := 36) (count := 12) qL70_48 pL70_36

private noncomputable def vL70_24 : Nat :=
  sevenBlock! L 10765 5 7 0 24 12 vL70_36

private theorem pL70_24 :
    Dense.pack ((L.drop 24).take 12) 10765 5 7 0 vL70_36 = vL70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_24 : Dense.pack (L.drop 24) 10765 5 7 0 0 = vL70_24 :=
  Dense.suffix (start := 24) (count := 12) qL70_36 pL70_24

private noncomputable def vL70_12 : Nat :=
  sevenBlock! L 10765 5 7 0 12 12 vL70_24

private theorem pL70_12 :
    Dense.pack ((L.drop 12).take 12) 10765 5 7 0 vL70_24 = vL70_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_12 : Dense.pack (L.drop 12) 10765 5 7 0 0 = vL70_12 :=
  Dense.suffix (start := 12) (count := 12) qL70_24 pL70_12

private noncomputable def result70 : Nat :=
  sevenBlock! L 10765 5 7 0 0 12 vL70_12

private theorem pL70_0 :
    Dense.pack (L.take 12) 10765 5 7 0 vL70_12 = result70 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_0 : Dense.pack L 10765 5 7 0 0 = result70 :=
  Dense.first (count := 12) qL70_12 pL70_0

private noncomputable def vR70_192 : Nat :=
  sevenBlock! R 10765 5 7 0 192 3 0

private theorem qR70_192 : Dense.pack (R.drop 192) 10765 5 7 0 0 = vR70_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR70_180 : Nat :=
  sevenBlock! R 10765 5 7 0 180 12 vR70_192

private theorem pR70_180 :
    Dense.pack ((R.drop 180).take 12) 10765 5 7 0 vR70_192 = vR70_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_180 : Dense.pack (R.drop 180) 10765 5 7 0 0 = vR70_180 :=
  Dense.suffix (start := 180) (count := 12) qR70_192 pR70_180

private noncomputable def vR70_168 : Nat :=
  sevenBlock! R 10765 5 7 0 168 12 vR70_180

private theorem pR70_168 :
    Dense.pack ((R.drop 168).take 12) 10765 5 7 0 vR70_180 = vR70_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_168 : Dense.pack (R.drop 168) 10765 5 7 0 0 = vR70_168 :=
  Dense.suffix (start := 168) (count := 12) qR70_180 pR70_168

private noncomputable def vR70_156 : Nat :=
  sevenBlock! R 10765 5 7 0 156 12 vR70_168

private theorem pR70_156 :
    Dense.pack ((R.drop 156).take 12) 10765 5 7 0 vR70_168 = vR70_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_156 : Dense.pack (R.drop 156) 10765 5 7 0 0 = vR70_156 :=
  Dense.suffix (start := 156) (count := 12) qR70_168 pR70_156

private noncomputable def vR70_144 : Nat :=
  sevenBlock! R 10765 5 7 0 144 12 vR70_156

private theorem pR70_144 :
    Dense.pack ((R.drop 144).take 12) 10765 5 7 0 vR70_156 = vR70_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_144 : Dense.pack (R.drop 144) 10765 5 7 0 0 = vR70_144 :=
  Dense.suffix (start := 144) (count := 12) qR70_156 pR70_144

private noncomputable def vR70_132 : Nat :=
  sevenBlock! R 10765 5 7 0 132 12 vR70_144

private theorem pR70_132 :
    Dense.pack ((R.drop 132).take 12) 10765 5 7 0 vR70_144 = vR70_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_132 : Dense.pack (R.drop 132) 10765 5 7 0 0 = vR70_132 :=
  Dense.suffix (start := 132) (count := 12) qR70_144 pR70_132

private noncomputable def vR70_120 : Nat :=
  sevenBlock! R 10765 5 7 0 120 12 vR70_132

private theorem pR70_120 :
    Dense.pack ((R.drop 120).take 12) 10765 5 7 0 vR70_132 = vR70_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_120 : Dense.pack (R.drop 120) 10765 5 7 0 0 = vR70_120 :=
  Dense.suffix (start := 120) (count := 12) qR70_132 pR70_120

private noncomputable def vR70_108 : Nat :=
  sevenBlock! R 10765 5 7 0 108 12 vR70_120

private theorem pR70_108 :
    Dense.pack ((R.drop 108).take 12) 10765 5 7 0 vR70_120 = vR70_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_108 : Dense.pack (R.drop 108) 10765 5 7 0 0 = vR70_108 :=
  Dense.suffix (start := 108) (count := 12) qR70_120 pR70_108

private noncomputable def vR70_96 : Nat :=
  sevenBlock! R 10765 5 7 0 96 12 vR70_108

private theorem pR70_96 :
    Dense.pack ((R.drop 96).take 12) 10765 5 7 0 vR70_108 = vR70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_96 : Dense.pack (R.drop 96) 10765 5 7 0 0 = vR70_96 :=
  Dense.suffix (start := 96) (count := 12) qR70_108 pR70_96

private noncomputable def vR70_84 : Nat :=
  sevenBlock! R 10765 5 7 0 84 12 vR70_96

private theorem pR70_84 :
    Dense.pack ((R.drop 84).take 12) 10765 5 7 0 vR70_96 = vR70_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_84 : Dense.pack (R.drop 84) 10765 5 7 0 0 = vR70_84 :=
  Dense.suffix (start := 84) (count := 12) qR70_96 pR70_84

private noncomputable def vR70_72 : Nat :=
  sevenBlock! R 10765 5 7 0 72 12 vR70_84

private theorem pR70_72 :
    Dense.pack ((R.drop 72).take 12) 10765 5 7 0 vR70_84 = vR70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_72 : Dense.pack (R.drop 72) 10765 5 7 0 0 = vR70_72 :=
  Dense.suffix (start := 72) (count := 12) qR70_84 pR70_72

private noncomputable def vR70_60 : Nat :=
  sevenBlock! R 10765 5 7 0 60 12 vR70_72

private theorem pR70_60 :
    Dense.pack ((R.drop 60).take 12) 10765 5 7 0 vR70_72 = vR70_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_60 : Dense.pack (R.drop 60) 10765 5 7 0 0 = vR70_60 :=
  Dense.suffix (start := 60) (count := 12) qR70_72 pR70_60

private noncomputable def vR70_48 : Nat :=
  sevenBlock! R 10765 5 7 0 48 12 vR70_60

private theorem pR70_48 :
    Dense.pack ((R.drop 48).take 12) 10765 5 7 0 vR70_60 = vR70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_48 : Dense.pack (R.drop 48) 10765 5 7 0 0 = vR70_48 :=
  Dense.suffix (start := 48) (count := 12) qR70_60 pR70_48

private noncomputable def vR70_36 : Nat :=
  sevenBlock! R 10765 5 7 0 36 12 vR70_48

private theorem pR70_36 :
    Dense.pack ((R.drop 36).take 12) 10765 5 7 0 vR70_48 = vR70_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_36 : Dense.pack (R.drop 36) 10765 5 7 0 0 = vR70_36 :=
  Dense.suffix (start := 36) (count := 12) qR70_48 pR70_36

private noncomputable def vR70_24 : Nat :=
  sevenBlock! R 10765 5 7 0 24 12 vR70_36

private theorem pR70_24 :
    Dense.pack ((R.drop 24).take 12) 10765 5 7 0 vR70_36 = vR70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_24 : Dense.pack (R.drop 24) 10765 5 7 0 0 = vR70_24 :=
  Dense.suffix (start := 24) (count := 12) qR70_36 pR70_24

private noncomputable def vR70_12 : Nat :=
  sevenBlock! R 10765 5 7 0 12 12 vR70_24

private theorem pR70_12 :
    Dense.pack ((R.drop 12).take 12) 10765 5 7 0 vR70_24 = vR70_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_12 : Dense.pack (R.drop 12) 10765 5 7 0 0 = vR70_12 :=
  Dense.suffix (start := 12) (count := 12) qR70_24 pR70_12

private theorem pR70_0 :
    Dense.pack (R.take 12) 10765 5 7 0 vR70_12 = result70 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_0 : Dense.pack R 10765 5 7 0 0 = result70 :=
  Dense.first (count := 12) qR70_12 pR70_0

private theorem check70 : Dense.widePack L 10765 5 7 0 0 = Dense.widePack R 10765 5 7 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL70_0,qR70_0]

theorem rowA7 : Signed.testRow L R 10765 m axis 7 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 1 := ht
  interval_cases t
  · exact Or.inr check70

end Erdos699.Peaks.Eight.Ord0341.P194
