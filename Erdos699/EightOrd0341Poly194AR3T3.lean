module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (3, 3) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL33_192 : Nat :=
  sevenBlock! L 10765 56 3 3 192 3 0

private theorem qL33_192 : Dense.pack (L.drop 192) 10765 56 3 3 0 = vL33_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL33_186 : Nat :=
  sevenBlock! L 10765 56 3 3 186 6 vL33_192

private theorem pL33_186 :
    Dense.pack ((L.drop 186).take 6) 10765 56 3 3 vL33_192 = vL33_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_186 : Dense.pack (L.drop 186) 10765 56 3 3 0 = vL33_186 :=
  Dense.suffix (start := 186) (count := 6) qL33_192 pL33_186

private noncomputable def vL33_180 : Nat :=
  sevenBlock! L 10765 56 3 3 180 6 vL33_186

private theorem pL33_180 :
    Dense.pack ((L.drop 180).take 6) 10765 56 3 3 vL33_186 = vL33_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_180 : Dense.pack (L.drop 180) 10765 56 3 3 0 = vL33_180 :=
  Dense.suffix (start := 180) (count := 6) qL33_186 pL33_180

private noncomputable def vL33_174 : Nat :=
  sevenBlock! L 10765 56 3 3 174 6 vL33_180

private theorem pL33_174 :
    Dense.pack ((L.drop 174).take 6) 10765 56 3 3 vL33_180 = vL33_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_174 : Dense.pack (L.drop 174) 10765 56 3 3 0 = vL33_174 :=
  Dense.suffix (start := 174) (count := 6) qL33_180 pL33_174

private noncomputable def vL33_168 : Nat :=
  sevenBlock! L 10765 56 3 3 168 6 vL33_174

private theorem pL33_168 :
    Dense.pack ((L.drop 168).take 6) 10765 56 3 3 vL33_174 = vL33_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_168 : Dense.pack (L.drop 168) 10765 56 3 3 0 = vL33_168 :=
  Dense.suffix (start := 168) (count := 6) qL33_174 pL33_168

private noncomputable def vL33_162 : Nat :=
  sevenBlock! L 10765 56 3 3 162 6 vL33_168

private theorem pL33_162 :
    Dense.pack ((L.drop 162).take 6) 10765 56 3 3 vL33_168 = vL33_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_162 : Dense.pack (L.drop 162) 10765 56 3 3 0 = vL33_162 :=
  Dense.suffix (start := 162) (count := 6) qL33_168 pL33_162

private noncomputable def vL33_156 : Nat :=
  sevenBlock! L 10765 56 3 3 156 6 vL33_162

private theorem pL33_156 :
    Dense.pack ((L.drop 156).take 6) 10765 56 3 3 vL33_162 = vL33_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_156 : Dense.pack (L.drop 156) 10765 56 3 3 0 = vL33_156 :=
  Dense.suffix (start := 156) (count := 6) qL33_162 pL33_156

private noncomputable def vL33_150 : Nat :=
  sevenBlock! L 10765 56 3 3 150 6 vL33_156

private theorem pL33_150 :
    Dense.pack ((L.drop 150).take 6) 10765 56 3 3 vL33_156 = vL33_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_150 : Dense.pack (L.drop 150) 10765 56 3 3 0 = vL33_150 :=
  Dense.suffix (start := 150) (count := 6) qL33_156 pL33_150

private noncomputable def vL33_144 : Nat :=
  sevenBlock! L 10765 56 3 3 144 6 vL33_150

private theorem pL33_144 :
    Dense.pack ((L.drop 144).take 6) 10765 56 3 3 vL33_150 = vL33_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_144 : Dense.pack (L.drop 144) 10765 56 3 3 0 = vL33_144 :=
  Dense.suffix (start := 144) (count := 6) qL33_150 pL33_144

private noncomputable def vL33_138 : Nat :=
  sevenBlock! L 10765 56 3 3 138 6 vL33_144

private theorem pL33_138 :
    Dense.pack ((L.drop 138).take 6) 10765 56 3 3 vL33_144 = vL33_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_138 : Dense.pack (L.drop 138) 10765 56 3 3 0 = vL33_138 :=
  Dense.suffix (start := 138) (count := 6) qL33_144 pL33_138

private noncomputable def vL33_132 : Nat :=
  sevenBlock! L 10765 56 3 3 132 6 vL33_138

private theorem pL33_132 :
    Dense.pack ((L.drop 132).take 6) 10765 56 3 3 vL33_138 = vL33_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_132 : Dense.pack (L.drop 132) 10765 56 3 3 0 = vL33_132 :=
  Dense.suffix (start := 132) (count := 6) qL33_138 pL33_132

private noncomputable def vL33_126 : Nat :=
  sevenBlock! L 10765 56 3 3 126 6 vL33_132

private theorem pL33_126 :
    Dense.pack ((L.drop 126).take 6) 10765 56 3 3 vL33_132 = vL33_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_126 : Dense.pack (L.drop 126) 10765 56 3 3 0 = vL33_126 :=
  Dense.suffix (start := 126) (count := 6) qL33_132 pL33_126

private noncomputable def vL33_120 : Nat :=
  sevenBlock! L 10765 56 3 3 120 6 vL33_126

private theorem pL33_120 :
    Dense.pack ((L.drop 120).take 6) 10765 56 3 3 vL33_126 = vL33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_120 : Dense.pack (L.drop 120) 10765 56 3 3 0 = vL33_120 :=
  Dense.suffix (start := 120) (count := 6) qL33_126 pL33_120

private noncomputable def vL33_114 : Nat :=
  sevenBlock! L 10765 56 3 3 114 6 vL33_120

private theorem pL33_114 :
    Dense.pack ((L.drop 114).take 6) 10765 56 3 3 vL33_120 = vL33_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_114 : Dense.pack (L.drop 114) 10765 56 3 3 0 = vL33_114 :=
  Dense.suffix (start := 114) (count := 6) qL33_120 pL33_114

private noncomputable def vL33_108 : Nat :=
  sevenBlock! L 10765 56 3 3 108 6 vL33_114

private theorem pL33_108 :
    Dense.pack ((L.drop 108).take 6) 10765 56 3 3 vL33_114 = vL33_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_108 : Dense.pack (L.drop 108) 10765 56 3 3 0 = vL33_108 :=
  Dense.suffix (start := 108) (count := 6) qL33_114 pL33_108

private noncomputable def vL33_102 : Nat :=
  sevenBlock! L 10765 56 3 3 102 6 vL33_108

private theorem pL33_102 :
    Dense.pack ((L.drop 102).take 6) 10765 56 3 3 vL33_108 = vL33_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_102 : Dense.pack (L.drop 102) 10765 56 3 3 0 = vL33_102 :=
  Dense.suffix (start := 102) (count := 6) qL33_108 pL33_102

private noncomputable def vL33_96 : Nat :=
  sevenBlock! L 10765 56 3 3 96 6 vL33_102

private theorem pL33_96 :
    Dense.pack ((L.drop 96).take 6) 10765 56 3 3 vL33_102 = vL33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_96 : Dense.pack (L.drop 96) 10765 56 3 3 0 = vL33_96 :=
  Dense.suffix (start := 96) (count := 6) qL33_102 pL33_96

private noncomputable def vL33_90 : Nat :=
  sevenBlock! L 10765 56 3 3 90 6 vL33_96

private theorem pL33_90 :
    Dense.pack ((L.drop 90).take 6) 10765 56 3 3 vL33_96 = vL33_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_90 : Dense.pack (L.drop 90) 10765 56 3 3 0 = vL33_90 :=
  Dense.suffix (start := 90) (count := 6) qL33_96 pL33_90

private noncomputable def vL33_84 : Nat :=
  sevenBlock! L 10765 56 3 3 84 6 vL33_90

private theorem pL33_84 :
    Dense.pack ((L.drop 84).take 6) 10765 56 3 3 vL33_90 = vL33_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_84 : Dense.pack (L.drop 84) 10765 56 3 3 0 = vL33_84 :=
  Dense.suffix (start := 84) (count := 6) qL33_90 pL33_84

private noncomputable def vL33_78 : Nat :=
  sevenBlock! L 10765 56 3 3 78 6 vL33_84

private theorem pL33_78 :
    Dense.pack ((L.drop 78).take 6) 10765 56 3 3 vL33_84 = vL33_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_78 : Dense.pack (L.drop 78) 10765 56 3 3 0 = vL33_78 :=
  Dense.suffix (start := 78) (count := 6) qL33_84 pL33_78

private noncomputable def vL33_72 : Nat :=
  sevenBlock! L 10765 56 3 3 72 6 vL33_78

private theorem pL33_72 :
    Dense.pack ((L.drop 72).take 6) 10765 56 3 3 vL33_78 = vL33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_72 : Dense.pack (L.drop 72) 10765 56 3 3 0 = vL33_72 :=
  Dense.suffix (start := 72) (count := 6) qL33_78 pL33_72

private noncomputable def vL33_66 : Nat :=
  sevenBlock! L 10765 56 3 3 66 6 vL33_72

private theorem pL33_66 :
    Dense.pack ((L.drop 66).take 6) 10765 56 3 3 vL33_72 = vL33_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_66 : Dense.pack (L.drop 66) 10765 56 3 3 0 = vL33_66 :=
  Dense.suffix (start := 66) (count := 6) qL33_72 pL33_66

private noncomputable def vL33_60 : Nat :=
  sevenBlock! L 10765 56 3 3 60 6 vL33_66

private theorem pL33_60 :
    Dense.pack ((L.drop 60).take 6) 10765 56 3 3 vL33_66 = vL33_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_60 : Dense.pack (L.drop 60) 10765 56 3 3 0 = vL33_60 :=
  Dense.suffix (start := 60) (count := 6) qL33_66 pL33_60

private noncomputable def vL33_54 : Nat :=
  sevenBlock! L 10765 56 3 3 54 6 vL33_60

private theorem pL33_54 :
    Dense.pack ((L.drop 54).take 6) 10765 56 3 3 vL33_60 = vL33_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_54 : Dense.pack (L.drop 54) 10765 56 3 3 0 = vL33_54 :=
  Dense.suffix (start := 54) (count := 6) qL33_60 pL33_54

private noncomputable def vL33_48 : Nat :=
  sevenBlock! L 10765 56 3 3 48 6 vL33_54

private theorem pL33_48 :
    Dense.pack ((L.drop 48).take 6) 10765 56 3 3 vL33_54 = vL33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_48 : Dense.pack (L.drop 48) 10765 56 3 3 0 = vL33_48 :=
  Dense.suffix (start := 48) (count := 6) qL33_54 pL33_48

private noncomputable def vL33_42 : Nat :=
  sevenBlock! L 10765 56 3 3 42 6 vL33_48

private theorem pL33_42 :
    Dense.pack ((L.drop 42).take 6) 10765 56 3 3 vL33_48 = vL33_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_42 : Dense.pack (L.drop 42) 10765 56 3 3 0 = vL33_42 :=
  Dense.suffix (start := 42) (count := 6) qL33_48 pL33_42

private noncomputable def vL33_36 : Nat :=
  sevenBlock! L 10765 56 3 3 36 6 vL33_42

private theorem pL33_36 :
    Dense.pack ((L.drop 36).take 6) 10765 56 3 3 vL33_42 = vL33_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_36 : Dense.pack (L.drop 36) 10765 56 3 3 0 = vL33_36 :=
  Dense.suffix (start := 36) (count := 6) qL33_42 pL33_36

private noncomputable def vL33_30 : Nat :=
  sevenBlock! L 10765 56 3 3 30 6 vL33_36

private theorem pL33_30 :
    Dense.pack ((L.drop 30).take 6) 10765 56 3 3 vL33_36 = vL33_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_30 : Dense.pack (L.drop 30) 10765 56 3 3 0 = vL33_30 :=
  Dense.suffix (start := 30) (count := 6) qL33_36 pL33_30

private noncomputable def vL33_24 : Nat :=
  sevenBlock! L 10765 56 3 3 24 6 vL33_30

private theorem pL33_24 :
    Dense.pack ((L.drop 24).take 6) 10765 56 3 3 vL33_30 = vL33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_24 : Dense.pack (L.drop 24) 10765 56 3 3 0 = vL33_24 :=
  Dense.suffix (start := 24) (count := 6) qL33_30 pL33_24

private noncomputable def vL33_18 : Nat :=
  sevenBlock! L 10765 56 3 3 18 6 vL33_24

private theorem pL33_18 :
    Dense.pack ((L.drop 18).take 6) 10765 56 3 3 vL33_24 = vL33_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_18 : Dense.pack (L.drop 18) 10765 56 3 3 0 = vL33_18 :=
  Dense.suffix (start := 18) (count := 6) qL33_24 pL33_18

private noncomputable def vL33_12 : Nat :=
  sevenBlock! L 10765 56 3 3 12 6 vL33_18

private theorem pL33_12 :
    Dense.pack ((L.drop 12).take 6) 10765 56 3 3 vL33_18 = vL33_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_12 : Dense.pack (L.drop 12) 10765 56 3 3 0 = vL33_12 :=
  Dense.suffix (start := 12) (count := 6) qL33_18 pL33_12

private noncomputable def vL33_6 : Nat :=
  sevenBlock! L 10765 56 3 3 6 6 vL33_12

private theorem pL33_6 :
    Dense.pack ((L.drop 6).take 6) 10765 56 3 3 vL33_12 = vL33_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_6 : Dense.pack (L.drop 6) 10765 56 3 3 0 = vL33_6 :=
  Dense.suffix (start := 6) (count := 6) qL33_12 pL33_6

private noncomputable def result33 : Nat :=
  sevenBlock! L 10765 56 3 3 0 6 vL33_6

private theorem pL33_0 :
    Dense.pack (L.take 6) 10765 56 3 3 vL33_6 = result33 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_0 : Dense.pack L 10765 56 3 3 0 = result33 :=
  Dense.first (count := 6) qL33_6 pL33_0

private noncomputable def vR33_192 : Nat :=
  sevenBlock! R 10765 56 3 3 192 3 0

private theorem qR33_192 : Dense.pack (R.drop 192) 10765 56 3 3 0 = vR33_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR33_186 : Nat :=
  sevenBlock! R 10765 56 3 3 186 6 vR33_192

private theorem pR33_186 :
    Dense.pack ((R.drop 186).take 6) 10765 56 3 3 vR33_192 = vR33_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_186 : Dense.pack (R.drop 186) 10765 56 3 3 0 = vR33_186 :=
  Dense.suffix (start := 186) (count := 6) qR33_192 pR33_186

private noncomputable def vR33_180 : Nat :=
  sevenBlock! R 10765 56 3 3 180 6 vR33_186

private theorem pR33_180 :
    Dense.pack ((R.drop 180).take 6) 10765 56 3 3 vR33_186 = vR33_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_180 : Dense.pack (R.drop 180) 10765 56 3 3 0 = vR33_180 :=
  Dense.suffix (start := 180) (count := 6) qR33_186 pR33_180

private noncomputable def vR33_174 : Nat :=
  sevenBlock! R 10765 56 3 3 174 6 vR33_180

private theorem pR33_174 :
    Dense.pack ((R.drop 174).take 6) 10765 56 3 3 vR33_180 = vR33_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_174 : Dense.pack (R.drop 174) 10765 56 3 3 0 = vR33_174 :=
  Dense.suffix (start := 174) (count := 6) qR33_180 pR33_174

private noncomputable def vR33_168 : Nat :=
  sevenBlock! R 10765 56 3 3 168 6 vR33_174

private theorem pR33_168 :
    Dense.pack ((R.drop 168).take 6) 10765 56 3 3 vR33_174 = vR33_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_168 : Dense.pack (R.drop 168) 10765 56 3 3 0 = vR33_168 :=
  Dense.suffix (start := 168) (count := 6) qR33_174 pR33_168

private noncomputable def vR33_162 : Nat :=
  sevenBlock! R 10765 56 3 3 162 6 vR33_168

private theorem pR33_162 :
    Dense.pack ((R.drop 162).take 6) 10765 56 3 3 vR33_168 = vR33_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_162 : Dense.pack (R.drop 162) 10765 56 3 3 0 = vR33_162 :=
  Dense.suffix (start := 162) (count := 6) qR33_168 pR33_162

private noncomputable def vR33_156 : Nat :=
  sevenBlock! R 10765 56 3 3 156 6 vR33_162

private theorem pR33_156 :
    Dense.pack ((R.drop 156).take 6) 10765 56 3 3 vR33_162 = vR33_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_156 : Dense.pack (R.drop 156) 10765 56 3 3 0 = vR33_156 :=
  Dense.suffix (start := 156) (count := 6) qR33_162 pR33_156

private noncomputable def vR33_150 : Nat :=
  sevenBlock! R 10765 56 3 3 150 6 vR33_156

private theorem pR33_150 :
    Dense.pack ((R.drop 150).take 6) 10765 56 3 3 vR33_156 = vR33_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_150 : Dense.pack (R.drop 150) 10765 56 3 3 0 = vR33_150 :=
  Dense.suffix (start := 150) (count := 6) qR33_156 pR33_150

private noncomputable def vR33_144 : Nat :=
  sevenBlock! R 10765 56 3 3 144 6 vR33_150

private theorem pR33_144 :
    Dense.pack ((R.drop 144).take 6) 10765 56 3 3 vR33_150 = vR33_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_144 : Dense.pack (R.drop 144) 10765 56 3 3 0 = vR33_144 :=
  Dense.suffix (start := 144) (count := 6) qR33_150 pR33_144

private noncomputable def vR33_138 : Nat :=
  sevenBlock! R 10765 56 3 3 138 6 vR33_144

private theorem pR33_138 :
    Dense.pack ((R.drop 138).take 6) 10765 56 3 3 vR33_144 = vR33_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_138 : Dense.pack (R.drop 138) 10765 56 3 3 0 = vR33_138 :=
  Dense.suffix (start := 138) (count := 6) qR33_144 pR33_138

private noncomputable def vR33_132 : Nat :=
  sevenBlock! R 10765 56 3 3 132 6 vR33_138

private theorem pR33_132 :
    Dense.pack ((R.drop 132).take 6) 10765 56 3 3 vR33_138 = vR33_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_132 : Dense.pack (R.drop 132) 10765 56 3 3 0 = vR33_132 :=
  Dense.suffix (start := 132) (count := 6) qR33_138 pR33_132

private noncomputable def vR33_126 : Nat :=
  sevenBlock! R 10765 56 3 3 126 6 vR33_132

private theorem pR33_126 :
    Dense.pack ((R.drop 126).take 6) 10765 56 3 3 vR33_132 = vR33_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_126 : Dense.pack (R.drop 126) 10765 56 3 3 0 = vR33_126 :=
  Dense.suffix (start := 126) (count := 6) qR33_132 pR33_126

private noncomputable def vR33_120 : Nat :=
  sevenBlock! R 10765 56 3 3 120 6 vR33_126

private theorem pR33_120 :
    Dense.pack ((R.drop 120).take 6) 10765 56 3 3 vR33_126 = vR33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_120 : Dense.pack (R.drop 120) 10765 56 3 3 0 = vR33_120 :=
  Dense.suffix (start := 120) (count := 6) qR33_126 pR33_120

private noncomputable def vR33_114 : Nat :=
  sevenBlock! R 10765 56 3 3 114 6 vR33_120

private theorem pR33_114 :
    Dense.pack ((R.drop 114).take 6) 10765 56 3 3 vR33_120 = vR33_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_114 : Dense.pack (R.drop 114) 10765 56 3 3 0 = vR33_114 :=
  Dense.suffix (start := 114) (count := 6) qR33_120 pR33_114

private noncomputable def vR33_108 : Nat :=
  sevenBlock! R 10765 56 3 3 108 6 vR33_114

private theorem pR33_108 :
    Dense.pack ((R.drop 108).take 6) 10765 56 3 3 vR33_114 = vR33_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_108 : Dense.pack (R.drop 108) 10765 56 3 3 0 = vR33_108 :=
  Dense.suffix (start := 108) (count := 6) qR33_114 pR33_108

private noncomputable def vR33_102 : Nat :=
  sevenBlock! R 10765 56 3 3 102 6 vR33_108

private theorem pR33_102 :
    Dense.pack ((R.drop 102).take 6) 10765 56 3 3 vR33_108 = vR33_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_102 : Dense.pack (R.drop 102) 10765 56 3 3 0 = vR33_102 :=
  Dense.suffix (start := 102) (count := 6) qR33_108 pR33_102

private noncomputable def vR33_96 : Nat :=
  sevenBlock! R 10765 56 3 3 96 6 vR33_102

private theorem pR33_96 :
    Dense.pack ((R.drop 96).take 6) 10765 56 3 3 vR33_102 = vR33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_96 : Dense.pack (R.drop 96) 10765 56 3 3 0 = vR33_96 :=
  Dense.suffix (start := 96) (count := 6) qR33_102 pR33_96

private noncomputable def vR33_90 : Nat :=
  sevenBlock! R 10765 56 3 3 90 6 vR33_96

private theorem pR33_90 :
    Dense.pack ((R.drop 90).take 6) 10765 56 3 3 vR33_96 = vR33_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_90 : Dense.pack (R.drop 90) 10765 56 3 3 0 = vR33_90 :=
  Dense.suffix (start := 90) (count := 6) qR33_96 pR33_90

private noncomputable def vR33_84 : Nat :=
  sevenBlock! R 10765 56 3 3 84 6 vR33_90

private theorem pR33_84 :
    Dense.pack ((R.drop 84).take 6) 10765 56 3 3 vR33_90 = vR33_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_84 : Dense.pack (R.drop 84) 10765 56 3 3 0 = vR33_84 :=
  Dense.suffix (start := 84) (count := 6) qR33_90 pR33_84

private noncomputable def vR33_78 : Nat :=
  sevenBlock! R 10765 56 3 3 78 6 vR33_84

private theorem pR33_78 :
    Dense.pack ((R.drop 78).take 6) 10765 56 3 3 vR33_84 = vR33_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_78 : Dense.pack (R.drop 78) 10765 56 3 3 0 = vR33_78 :=
  Dense.suffix (start := 78) (count := 6) qR33_84 pR33_78

private noncomputable def vR33_72 : Nat :=
  sevenBlock! R 10765 56 3 3 72 6 vR33_78

private theorem pR33_72 :
    Dense.pack ((R.drop 72).take 6) 10765 56 3 3 vR33_78 = vR33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_72 : Dense.pack (R.drop 72) 10765 56 3 3 0 = vR33_72 :=
  Dense.suffix (start := 72) (count := 6) qR33_78 pR33_72

private noncomputable def vR33_66 : Nat :=
  sevenBlock! R 10765 56 3 3 66 6 vR33_72

private theorem pR33_66 :
    Dense.pack ((R.drop 66).take 6) 10765 56 3 3 vR33_72 = vR33_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_66 : Dense.pack (R.drop 66) 10765 56 3 3 0 = vR33_66 :=
  Dense.suffix (start := 66) (count := 6) qR33_72 pR33_66

private noncomputable def vR33_60 : Nat :=
  sevenBlock! R 10765 56 3 3 60 6 vR33_66

private theorem pR33_60 :
    Dense.pack ((R.drop 60).take 6) 10765 56 3 3 vR33_66 = vR33_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_60 : Dense.pack (R.drop 60) 10765 56 3 3 0 = vR33_60 :=
  Dense.suffix (start := 60) (count := 6) qR33_66 pR33_60

private noncomputable def vR33_54 : Nat :=
  sevenBlock! R 10765 56 3 3 54 6 vR33_60

private theorem pR33_54 :
    Dense.pack ((R.drop 54).take 6) 10765 56 3 3 vR33_60 = vR33_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_54 : Dense.pack (R.drop 54) 10765 56 3 3 0 = vR33_54 :=
  Dense.suffix (start := 54) (count := 6) qR33_60 pR33_54

private noncomputable def vR33_48 : Nat :=
  sevenBlock! R 10765 56 3 3 48 6 vR33_54

private theorem pR33_48 :
    Dense.pack ((R.drop 48).take 6) 10765 56 3 3 vR33_54 = vR33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_48 : Dense.pack (R.drop 48) 10765 56 3 3 0 = vR33_48 :=
  Dense.suffix (start := 48) (count := 6) qR33_54 pR33_48

private noncomputable def vR33_42 : Nat :=
  sevenBlock! R 10765 56 3 3 42 6 vR33_48

private theorem pR33_42 :
    Dense.pack ((R.drop 42).take 6) 10765 56 3 3 vR33_48 = vR33_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_42 : Dense.pack (R.drop 42) 10765 56 3 3 0 = vR33_42 :=
  Dense.suffix (start := 42) (count := 6) qR33_48 pR33_42

private noncomputable def vR33_36 : Nat :=
  sevenBlock! R 10765 56 3 3 36 6 vR33_42

private theorem pR33_36 :
    Dense.pack ((R.drop 36).take 6) 10765 56 3 3 vR33_42 = vR33_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_36 : Dense.pack (R.drop 36) 10765 56 3 3 0 = vR33_36 :=
  Dense.suffix (start := 36) (count := 6) qR33_42 pR33_36

private noncomputable def vR33_30 : Nat :=
  sevenBlock! R 10765 56 3 3 30 6 vR33_36

private theorem pR33_30 :
    Dense.pack ((R.drop 30).take 6) 10765 56 3 3 vR33_36 = vR33_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_30 : Dense.pack (R.drop 30) 10765 56 3 3 0 = vR33_30 :=
  Dense.suffix (start := 30) (count := 6) qR33_36 pR33_30

private noncomputable def vR33_24 : Nat :=
  sevenBlock! R 10765 56 3 3 24 6 vR33_30

private theorem pR33_24 :
    Dense.pack ((R.drop 24).take 6) 10765 56 3 3 vR33_30 = vR33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_24 : Dense.pack (R.drop 24) 10765 56 3 3 0 = vR33_24 :=
  Dense.suffix (start := 24) (count := 6) qR33_30 pR33_24

private noncomputable def vR33_18 : Nat :=
  sevenBlock! R 10765 56 3 3 18 6 vR33_24

private theorem pR33_18 :
    Dense.pack ((R.drop 18).take 6) 10765 56 3 3 vR33_24 = vR33_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_18 : Dense.pack (R.drop 18) 10765 56 3 3 0 = vR33_18 :=
  Dense.suffix (start := 18) (count := 6) qR33_24 pR33_18

private noncomputable def vR33_12 : Nat :=
  sevenBlock! R 10765 56 3 3 12 6 vR33_18

private theorem pR33_12 :
    Dense.pack ((R.drop 12).take 6) 10765 56 3 3 vR33_18 = vR33_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_12 : Dense.pack (R.drop 12) 10765 56 3 3 0 = vR33_12 :=
  Dense.suffix (start := 12) (count := 6) qR33_18 pR33_12

private noncomputable def vR33_6 : Nat :=
  sevenBlock! R 10765 56 3 3 6 6 vR33_12

private theorem pR33_6 :
    Dense.pack ((R.drop 6).take 6) 10765 56 3 3 vR33_12 = vR33_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_6 : Dense.pack (R.drop 6) 10765 56 3 3 0 = vR33_6 :=
  Dense.suffix (start := 6) (count := 6) qR33_12 pR33_6

private theorem pR33_0 :
    Dense.pack (R.take 6) 10765 56 3 3 vR33_6 = result33 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_0 : Dense.pack R 10765 56 3 3 0 = result33 :=
  Dense.first (count := 6) qR33_6 pR33_0

theorem verifyA33 : Dense.widePack L 10765 56 3 3 0 = Dense.widePack R 10765 56 3 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL33_0,qR33_0]

end Erdos699.Peaks.Eight.Ord0341.P194
