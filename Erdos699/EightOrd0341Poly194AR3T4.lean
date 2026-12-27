module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (3, 4) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL34_192 : Nat :=
  sevenBlock! L 10765 49 3 4 192 3 0

private theorem qL34_192 : Dense.pack (L.drop 192) 10765 49 3 4 0 = vL34_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL34_186 : Nat :=
  sevenBlock! L 10765 49 3 4 186 6 vL34_192

private theorem pL34_186 :
    Dense.pack ((L.drop 186).take 6) 10765 49 3 4 vL34_192 = vL34_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_186 : Dense.pack (L.drop 186) 10765 49 3 4 0 = vL34_186 :=
  Dense.suffix (start := 186) (count := 6) qL34_192 pL34_186

private noncomputable def vL34_180 : Nat :=
  sevenBlock! L 10765 49 3 4 180 6 vL34_186

private theorem pL34_180 :
    Dense.pack ((L.drop 180).take 6) 10765 49 3 4 vL34_186 = vL34_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_180 : Dense.pack (L.drop 180) 10765 49 3 4 0 = vL34_180 :=
  Dense.suffix (start := 180) (count := 6) qL34_186 pL34_180

private noncomputable def vL34_174 : Nat :=
  sevenBlock! L 10765 49 3 4 174 6 vL34_180

private theorem pL34_174 :
    Dense.pack ((L.drop 174).take 6) 10765 49 3 4 vL34_180 = vL34_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_174 : Dense.pack (L.drop 174) 10765 49 3 4 0 = vL34_174 :=
  Dense.suffix (start := 174) (count := 6) qL34_180 pL34_174

private noncomputable def vL34_168 : Nat :=
  sevenBlock! L 10765 49 3 4 168 6 vL34_174

private theorem pL34_168 :
    Dense.pack ((L.drop 168).take 6) 10765 49 3 4 vL34_174 = vL34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_168 : Dense.pack (L.drop 168) 10765 49 3 4 0 = vL34_168 :=
  Dense.suffix (start := 168) (count := 6) qL34_174 pL34_168

private noncomputable def vL34_162 : Nat :=
  sevenBlock! L 10765 49 3 4 162 6 vL34_168

private theorem pL34_162 :
    Dense.pack ((L.drop 162).take 6) 10765 49 3 4 vL34_168 = vL34_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_162 : Dense.pack (L.drop 162) 10765 49 3 4 0 = vL34_162 :=
  Dense.suffix (start := 162) (count := 6) qL34_168 pL34_162

private noncomputable def vL34_156 : Nat :=
  sevenBlock! L 10765 49 3 4 156 6 vL34_162

private theorem pL34_156 :
    Dense.pack ((L.drop 156).take 6) 10765 49 3 4 vL34_162 = vL34_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_156 : Dense.pack (L.drop 156) 10765 49 3 4 0 = vL34_156 :=
  Dense.suffix (start := 156) (count := 6) qL34_162 pL34_156

private noncomputable def vL34_150 : Nat :=
  sevenBlock! L 10765 49 3 4 150 6 vL34_156

private theorem pL34_150 :
    Dense.pack ((L.drop 150).take 6) 10765 49 3 4 vL34_156 = vL34_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_150 : Dense.pack (L.drop 150) 10765 49 3 4 0 = vL34_150 :=
  Dense.suffix (start := 150) (count := 6) qL34_156 pL34_150

private noncomputable def vL34_144 : Nat :=
  sevenBlock! L 10765 49 3 4 144 6 vL34_150

private theorem pL34_144 :
    Dense.pack ((L.drop 144).take 6) 10765 49 3 4 vL34_150 = vL34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_144 : Dense.pack (L.drop 144) 10765 49 3 4 0 = vL34_144 :=
  Dense.suffix (start := 144) (count := 6) qL34_150 pL34_144

private noncomputable def vL34_138 : Nat :=
  sevenBlock! L 10765 49 3 4 138 6 vL34_144

private theorem pL34_138 :
    Dense.pack ((L.drop 138).take 6) 10765 49 3 4 vL34_144 = vL34_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_138 : Dense.pack (L.drop 138) 10765 49 3 4 0 = vL34_138 :=
  Dense.suffix (start := 138) (count := 6) qL34_144 pL34_138

private noncomputable def vL34_132 : Nat :=
  sevenBlock! L 10765 49 3 4 132 6 vL34_138

private theorem pL34_132 :
    Dense.pack ((L.drop 132).take 6) 10765 49 3 4 vL34_138 = vL34_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_132 : Dense.pack (L.drop 132) 10765 49 3 4 0 = vL34_132 :=
  Dense.suffix (start := 132) (count := 6) qL34_138 pL34_132

private noncomputable def vL34_126 : Nat :=
  sevenBlock! L 10765 49 3 4 126 6 vL34_132

private theorem pL34_126 :
    Dense.pack ((L.drop 126).take 6) 10765 49 3 4 vL34_132 = vL34_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_126 : Dense.pack (L.drop 126) 10765 49 3 4 0 = vL34_126 :=
  Dense.suffix (start := 126) (count := 6) qL34_132 pL34_126

private noncomputable def vL34_120 : Nat :=
  sevenBlock! L 10765 49 3 4 120 6 vL34_126

private theorem pL34_120 :
    Dense.pack ((L.drop 120).take 6) 10765 49 3 4 vL34_126 = vL34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_120 : Dense.pack (L.drop 120) 10765 49 3 4 0 = vL34_120 :=
  Dense.suffix (start := 120) (count := 6) qL34_126 pL34_120

private noncomputable def vL34_114 : Nat :=
  sevenBlock! L 10765 49 3 4 114 6 vL34_120

private theorem pL34_114 :
    Dense.pack ((L.drop 114).take 6) 10765 49 3 4 vL34_120 = vL34_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_114 : Dense.pack (L.drop 114) 10765 49 3 4 0 = vL34_114 :=
  Dense.suffix (start := 114) (count := 6) qL34_120 pL34_114

private noncomputable def vL34_108 : Nat :=
  sevenBlock! L 10765 49 3 4 108 6 vL34_114

private theorem pL34_108 :
    Dense.pack ((L.drop 108).take 6) 10765 49 3 4 vL34_114 = vL34_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_108 : Dense.pack (L.drop 108) 10765 49 3 4 0 = vL34_108 :=
  Dense.suffix (start := 108) (count := 6) qL34_114 pL34_108

private noncomputable def vL34_102 : Nat :=
  sevenBlock! L 10765 49 3 4 102 6 vL34_108

private theorem pL34_102 :
    Dense.pack ((L.drop 102).take 6) 10765 49 3 4 vL34_108 = vL34_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_102 : Dense.pack (L.drop 102) 10765 49 3 4 0 = vL34_102 :=
  Dense.suffix (start := 102) (count := 6) qL34_108 pL34_102

private noncomputable def vL34_96 : Nat :=
  sevenBlock! L 10765 49 3 4 96 6 vL34_102

private theorem pL34_96 :
    Dense.pack ((L.drop 96).take 6) 10765 49 3 4 vL34_102 = vL34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_96 : Dense.pack (L.drop 96) 10765 49 3 4 0 = vL34_96 :=
  Dense.suffix (start := 96) (count := 6) qL34_102 pL34_96

private noncomputable def vL34_90 : Nat :=
  sevenBlock! L 10765 49 3 4 90 6 vL34_96

private theorem pL34_90 :
    Dense.pack ((L.drop 90).take 6) 10765 49 3 4 vL34_96 = vL34_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_90 : Dense.pack (L.drop 90) 10765 49 3 4 0 = vL34_90 :=
  Dense.suffix (start := 90) (count := 6) qL34_96 pL34_90

private noncomputable def vL34_84 : Nat :=
  sevenBlock! L 10765 49 3 4 84 6 vL34_90

private theorem pL34_84 :
    Dense.pack ((L.drop 84).take 6) 10765 49 3 4 vL34_90 = vL34_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_84 : Dense.pack (L.drop 84) 10765 49 3 4 0 = vL34_84 :=
  Dense.suffix (start := 84) (count := 6) qL34_90 pL34_84

private noncomputable def vL34_78 : Nat :=
  sevenBlock! L 10765 49 3 4 78 6 vL34_84

private theorem pL34_78 :
    Dense.pack ((L.drop 78).take 6) 10765 49 3 4 vL34_84 = vL34_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_78 : Dense.pack (L.drop 78) 10765 49 3 4 0 = vL34_78 :=
  Dense.suffix (start := 78) (count := 6) qL34_84 pL34_78

private noncomputable def vL34_72 : Nat :=
  sevenBlock! L 10765 49 3 4 72 6 vL34_78

private theorem pL34_72 :
    Dense.pack ((L.drop 72).take 6) 10765 49 3 4 vL34_78 = vL34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_72 : Dense.pack (L.drop 72) 10765 49 3 4 0 = vL34_72 :=
  Dense.suffix (start := 72) (count := 6) qL34_78 pL34_72

private noncomputable def vL34_66 : Nat :=
  sevenBlock! L 10765 49 3 4 66 6 vL34_72

private theorem pL34_66 :
    Dense.pack ((L.drop 66).take 6) 10765 49 3 4 vL34_72 = vL34_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_66 : Dense.pack (L.drop 66) 10765 49 3 4 0 = vL34_66 :=
  Dense.suffix (start := 66) (count := 6) qL34_72 pL34_66

private noncomputable def vL34_60 : Nat :=
  sevenBlock! L 10765 49 3 4 60 6 vL34_66

private theorem pL34_60 :
    Dense.pack ((L.drop 60).take 6) 10765 49 3 4 vL34_66 = vL34_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_60 : Dense.pack (L.drop 60) 10765 49 3 4 0 = vL34_60 :=
  Dense.suffix (start := 60) (count := 6) qL34_66 pL34_60

private noncomputable def vL34_54 : Nat :=
  sevenBlock! L 10765 49 3 4 54 6 vL34_60

private theorem pL34_54 :
    Dense.pack ((L.drop 54).take 6) 10765 49 3 4 vL34_60 = vL34_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_54 : Dense.pack (L.drop 54) 10765 49 3 4 0 = vL34_54 :=
  Dense.suffix (start := 54) (count := 6) qL34_60 pL34_54

private noncomputable def vL34_48 : Nat :=
  sevenBlock! L 10765 49 3 4 48 6 vL34_54

private theorem pL34_48 :
    Dense.pack ((L.drop 48).take 6) 10765 49 3 4 vL34_54 = vL34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_48 : Dense.pack (L.drop 48) 10765 49 3 4 0 = vL34_48 :=
  Dense.suffix (start := 48) (count := 6) qL34_54 pL34_48

private noncomputable def vL34_42 : Nat :=
  sevenBlock! L 10765 49 3 4 42 6 vL34_48

private theorem pL34_42 :
    Dense.pack ((L.drop 42).take 6) 10765 49 3 4 vL34_48 = vL34_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_42 : Dense.pack (L.drop 42) 10765 49 3 4 0 = vL34_42 :=
  Dense.suffix (start := 42) (count := 6) qL34_48 pL34_42

private noncomputable def vL34_36 : Nat :=
  sevenBlock! L 10765 49 3 4 36 6 vL34_42

private theorem pL34_36 :
    Dense.pack ((L.drop 36).take 6) 10765 49 3 4 vL34_42 = vL34_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_36 : Dense.pack (L.drop 36) 10765 49 3 4 0 = vL34_36 :=
  Dense.suffix (start := 36) (count := 6) qL34_42 pL34_36

private noncomputable def vL34_30 : Nat :=
  sevenBlock! L 10765 49 3 4 30 6 vL34_36

private theorem pL34_30 :
    Dense.pack ((L.drop 30).take 6) 10765 49 3 4 vL34_36 = vL34_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_30 : Dense.pack (L.drop 30) 10765 49 3 4 0 = vL34_30 :=
  Dense.suffix (start := 30) (count := 6) qL34_36 pL34_30

private noncomputable def vL34_24 : Nat :=
  sevenBlock! L 10765 49 3 4 24 6 vL34_30

private theorem pL34_24 :
    Dense.pack ((L.drop 24).take 6) 10765 49 3 4 vL34_30 = vL34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_24 : Dense.pack (L.drop 24) 10765 49 3 4 0 = vL34_24 :=
  Dense.suffix (start := 24) (count := 6) qL34_30 pL34_24

private noncomputable def vL34_18 : Nat :=
  sevenBlock! L 10765 49 3 4 18 6 vL34_24

private theorem pL34_18 :
    Dense.pack ((L.drop 18).take 6) 10765 49 3 4 vL34_24 = vL34_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_18 : Dense.pack (L.drop 18) 10765 49 3 4 0 = vL34_18 :=
  Dense.suffix (start := 18) (count := 6) qL34_24 pL34_18

private noncomputable def vL34_12 : Nat :=
  sevenBlock! L 10765 49 3 4 12 6 vL34_18

private theorem pL34_12 :
    Dense.pack ((L.drop 12).take 6) 10765 49 3 4 vL34_18 = vL34_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_12 : Dense.pack (L.drop 12) 10765 49 3 4 0 = vL34_12 :=
  Dense.suffix (start := 12) (count := 6) qL34_18 pL34_12

private noncomputable def vL34_6 : Nat :=
  sevenBlock! L 10765 49 3 4 6 6 vL34_12

private theorem pL34_6 :
    Dense.pack ((L.drop 6).take 6) 10765 49 3 4 vL34_12 = vL34_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_6 : Dense.pack (L.drop 6) 10765 49 3 4 0 = vL34_6 :=
  Dense.suffix (start := 6) (count := 6) qL34_12 pL34_6

private noncomputable def result34 : Nat :=
  sevenBlock! L 10765 49 3 4 0 6 vL34_6

private theorem pL34_0 :
    Dense.pack (L.take 6) 10765 49 3 4 vL34_6 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_0 : Dense.pack L 10765 49 3 4 0 = result34 :=
  Dense.first (count := 6) qL34_6 pL34_0

private noncomputable def vR34_192 : Nat :=
  sevenBlock! R 10765 49 3 4 192 3 0

private theorem qR34_192 : Dense.pack (R.drop 192) 10765 49 3 4 0 = vR34_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR34_186 : Nat :=
  sevenBlock! R 10765 49 3 4 186 6 vR34_192

private theorem pR34_186 :
    Dense.pack ((R.drop 186).take 6) 10765 49 3 4 vR34_192 = vR34_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_186 : Dense.pack (R.drop 186) 10765 49 3 4 0 = vR34_186 :=
  Dense.suffix (start := 186) (count := 6) qR34_192 pR34_186

private noncomputable def vR34_180 : Nat :=
  sevenBlock! R 10765 49 3 4 180 6 vR34_186

private theorem pR34_180 :
    Dense.pack ((R.drop 180).take 6) 10765 49 3 4 vR34_186 = vR34_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_180 : Dense.pack (R.drop 180) 10765 49 3 4 0 = vR34_180 :=
  Dense.suffix (start := 180) (count := 6) qR34_186 pR34_180

private noncomputable def vR34_174 : Nat :=
  sevenBlock! R 10765 49 3 4 174 6 vR34_180

private theorem pR34_174 :
    Dense.pack ((R.drop 174).take 6) 10765 49 3 4 vR34_180 = vR34_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_174 : Dense.pack (R.drop 174) 10765 49 3 4 0 = vR34_174 :=
  Dense.suffix (start := 174) (count := 6) qR34_180 pR34_174

private noncomputable def vR34_168 : Nat :=
  sevenBlock! R 10765 49 3 4 168 6 vR34_174

private theorem pR34_168 :
    Dense.pack ((R.drop 168).take 6) 10765 49 3 4 vR34_174 = vR34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_168 : Dense.pack (R.drop 168) 10765 49 3 4 0 = vR34_168 :=
  Dense.suffix (start := 168) (count := 6) qR34_174 pR34_168

private noncomputable def vR34_162 : Nat :=
  sevenBlock! R 10765 49 3 4 162 6 vR34_168

private theorem pR34_162 :
    Dense.pack ((R.drop 162).take 6) 10765 49 3 4 vR34_168 = vR34_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_162 : Dense.pack (R.drop 162) 10765 49 3 4 0 = vR34_162 :=
  Dense.suffix (start := 162) (count := 6) qR34_168 pR34_162

private noncomputable def vR34_156 : Nat :=
  sevenBlock! R 10765 49 3 4 156 6 vR34_162

private theorem pR34_156 :
    Dense.pack ((R.drop 156).take 6) 10765 49 3 4 vR34_162 = vR34_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_156 : Dense.pack (R.drop 156) 10765 49 3 4 0 = vR34_156 :=
  Dense.suffix (start := 156) (count := 6) qR34_162 pR34_156

private noncomputable def vR34_150 : Nat :=
  sevenBlock! R 10765 49 3 4 150 6 vR34_156

private theorem pR34_150 :
    Dense.pack ((R.drop 150).take 6) 10765 49 3 4 vR34_156 = vR34_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_150 : Dense.pack (R.drop 150) 10765 49 3 4 0 = vR34_150 :=
  Dense.suffix (start := 150) (count := 6) qR34_156 pR34_150

private noncomputable def vR34_144 : Nat :=
  sevenBlock! R 10765 49 3 4 144 6 vR34_150

private theorem pR34_144 :
    Dense.pack ((R.drop 144).take 6) 10765 49 3 4 vR34_150 = vR34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_144 : Dense.pack (R.drop 144) 10765 49 3 4 0 = vR34_144 :=
  Dense.suffix (start := 144) (count := 6) qR34_150 pR34_144

private noncomputable def vR34_138 : Nat :=
  sevenBlock! R 10765 49 3 4 138 6 vR34_144

private theorem pR34_138 :
    Dense.pack ((R.drop 138).take 6) 10765 49 3 4 vR34_144 = vR34_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_138 : Dense.pack (R.drop 138) 10765 49 3 4 0 = vR34_138 :=
  Dense.suffix (start := 138) (count := 6) qR34_144 pR34_138

private noncomputable def vR34_132 : Nat :=
  sevenBlock! R 10765 49 3 4 132 6 vR34_138

private theorem pR34_132 :
    Dense.pack ((R.drop 132).take 6) 10765 49 3 4 vR34_138 = vR34_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_132 : Dense.pack (R.drop 132) 10765 49 3 4 0 = vR34_132 :=
  Dense.suffix (start := 132) (count := 6) qR34_138 pR34_132

private noncomputable def vR34_126 : Nat :=
  sevenBlock! R 10765 49 3 4 126 6 vR34_132

private theorem pR34_126 :
    Dense.pack ((R.drop 126).take 6) 10765 49 3 4 vR34_132 = vR34_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_126 : Dense.pack (R.drop 126) 10765 49 3 4 0 = vR34_126 :=
  Dense.suffix (start := 126) (count := 6) qR34_132 pR34_126

private noncomputable def vR34_120 : Nat :=
  sevenBlock! R 10765 49 3 4 120 6 vR34_126

private theorem pR34_120 :
    Dense.pack ((R.drop 120).take 6) 10765 49 3 4 vR34_126 = vR34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_120 : Dense.pack (R.drop 120) 10765 49 3 4 0 = vR34_120 :=
  Dense.suffix (start := 120) (count := 6) qR34_126 pR34_120

private noncomputable def vR34_114 : Nat :=
  sevenBlock! R 10765 49 3 4 114 6 vR34_120

private theorem pR34_114 :
    Dense.pack ((R.drop 114).take 6) 10765 49 3 4 vR34_120 = vR34_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_114 : Dense.pack (R.drop 114) 10765 49 3 4 0 = vR34_114 :=
  Dense.suffix (start := 114) (count := 6) qR34_120 pR34_114

private noncomputable def vR34_108 : Nat :=
  sevenBlock! R 10765 49 3 4 108 6 vR34_114

private theorem pR34_108 :
    Dense.pack ((R.drop 108).take 6) 10765 49 3 4 vR34_114 = vR34_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_108 : Dense.pack (R.drop 108) 10765 49 3 4 0 = vR34_108 :=
  Dense.suffix (start := 108) (count := 6) qR34_114 pR34_108

private noncomputable def vR34_102 : Nat :=
  sevenBlock! R 10765 49 3 4 102 6 vR34_108

private theorem pR34_102 :
    Dense.pack ((R.drop 102).take 6) 10765 49 3 4 vR34_108 = vR34_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_102 : Dense.pack (R.drop 102) 10765 49 3 4 0 = vR34_102 :=
  Dense.suffix (start := 102) (count := 6) qR34_108 pR34_102

private noncomputable def vR34_96 : Nat :=
  sevenBlock! R 10765 49 3 4 96 6 vR34_102

private theorem pR34_96 :
    Dense.pack ((R.drop 96).take 6) 10765 49 3 4 vR34_102 = vR34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_96 : Dense.pack (R.drop 96) 10765 49 3 4 0 = vR34_96 :=
  Dense.suffix (start := 96) (count := 6) qR34_102 pR34_96

private noncomputable def vR34_90 : Nat :=
  sevenBlock! R 10765 49 3 4 90 6 vR34_96

private theorem pR34_90 :
    Dense.pack ((R.drop 90).take 6) 10765 49 3 4 vR34_96 = vR34_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_90 : Dense.pack (R.drop 90) 10765 49 3 4 0 = vR34_90 :=
  Dense.suffix (start := 90) (count := 6) qR34_96 pR34_90

private noncomputable def vR34_84 : Nat :=
  sevenBlock! R 10765 49 3 4 84 6 vR34_90

private theorem pR34_84 :
    Dense.pack ((R.drop 84).take 6) 10765 49 3 4 vR34_90 = vR34_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_84 : Dense.pack (R.drop 84) 10765 49 3 4 0 = vR34_84 :=
  Dense.suffix (start := 84) (count := 6) qR34_90 pR34_84

private noncomputable def vR34_78 : Nat :=
  sevenBlock! R 10765 49 3 4 78 6 vR34_84

private theorem pR34_78 :
    Dense.pack ((R.drop 78).take 6) 10765 49 3 4 vR34_84 = vR34_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_78 : Dense.pack (R.drop 78) 10765 49 3 4 0 = vR34_78 :=
  Dense.suffix (start := 78) (count := 6) qR34_84 pR34_78

private noncomputable def vR34_72 : Nat :=
  sevenBlock! R 10765 49 3 4 72 6 vR34_78

private theorem pR34_72 :
    Dense.pack ((R.drop 72).take 6) 10765 49 3 4 vR34_78 = vR34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_72 : Dense.pack (R.drop 72) 10765 49 3 4 0 = vR34_72 :=
  Dense.suffix (start := 72) (count := 6) qR34_78 pR34_72

private noncomputable def vR34_66 : Nat :=
  sevenBlock! R 10765 49 3 4 66 6 vR34_72

private theorem pR34_66 :
    Dense.pack ((R.drop 66).take 6) 10765 49 3 4 vR34_72 = vR34_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_66 : Dense.pack (R.drop 66) 10765 49 3 4 0 = vR34_66 :=
  Dense.suffix (start := 66) (count := 6) qR34_72 pR34_66

private noncomputable def vR34_60 : Nat :=
  sevenBlock! R 10765 49 3 4 60 6 vR34_66

private theorem pR34_60 :
    Dense.pack ((R.drop 60).take 6) 10765 49 3 4 vR34_66 = vR34_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_60 : Dense.pack (R.drop 60) 10765 49 3 4 0 = vR34_60 :=
  Dense.suffix (start := 60) (count := 6) qR34_66 pR34_60

private noncomputable def vR34_54 : Nat :=
  sevenBlock! R 10765 49 3 4 54 6 vR34_60

private theorem pR34_54 :
    Dense.pack ((R.drop 54).take 6) 10765 49 3 4 vR34_60 = vR34_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_54 : Dense.pack (R.drop 54) 10765 49 3 4 0 = vR34_54 :=
  Dense.suffix (start := 54) (count := 6) qR34_60 pR34_54

private noncomputable def vR34_48 : Nat :=
  sevenBlock! R 10765 49 3 4 48 6 vR34_54

private theorem pR34_48 :
    Dense.pack ((R.drop 48).take 6) 10765 49 3 4 vR34_54 = vR34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_48 : Dense.pack (R.drop 48) 10765 49 3 4 0 = vR34_48 :=
  Dense.suffix (start := 48) (count := 6) qR34_54 pR34_48

private noncomputable def vR34_42 : Nat :=
  sevenBlock! R 10765 49 3 4 42 6 vR34_48

private theorem pR34_42 :
    Dense.pack ((R.drop 42).take 6) 10765 49 3 4 vR34_48 = vR34_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_42 : Dense.pack (R.drop 42) 10765 49 3 4 0 = vR34_42 :=
  Dense.suffix (start := 42) (count := 6) qR34_48 pR34_42

private noncomputable def vR34_36 : Nat :=
  sevenBlock! R 10765 49 3 4 36 6 vR34_42

private theorem pR34_36 :
    Dense.pack ((R.drop 36).take 6) 10765 49 3 4 vR34_42 = vR34_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_36 : Dense.pack (R.drop 36) 10765 49 3 4 0 = vR34_36 :=
  Dense.suffix (start := 36) (count := 6) qR34_42 pR34_36

private noncomputable def vR34_30 : Nat :=
  sevenBlock! R 10765 49 3 4 30 6 vR34_36

private theorem pR34_30 :
    Dense.pack ((R.drop 30).take 6) 10765 49 3 4 vR34_36 = vR34_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_30 : Dense.pack (R.drop 30) 10765 49 3 4 0 = vR34_30 :=
  Dense.suffix (start := 30) (count := 6) qR34_36 pR34_30

private noncomputable def vR34_24 : Nat :=
  sevenBlock! R 10765 49 3 4 24 6 vR34_30

private theorem pR34_24 :
    Dense.pack ((R.drop 24).take 6) 10765 49 3 4 vR34_30 = vR34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_24 : Dense.pack (R.drop 24) 10765 49 3 4 0 = vR34_24 :=
  Dense.suffix (start := 24) (count := 6) qR34_30 pR34_24

private noncomputable def vR34_18 : Nat :=
  sevenBlock! R 10765 49 3 4 18 6 vR34_24

private theorem pR34_18 :
    Dense.pack ((R.drop 18).take 6) 10765 49 3 4 vR34_24 = vR34_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_18 : Dense.pack (R.drop 18) 10765 49 3 4 0 = vR34_18 :=
  Dense.suffix (start := 18) (count := 6) qR34_24 pR34_18

private noncomputable def vR34_12 : Nat :=
  sevenBlock! R 10765 49 3 4 12 6 vR34_18

private theorem pR34_12 :
    Dense.pack ((R.drop 12).take 6) 10765 49 3 4 vR34_18 = vR34_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_12 : Dense.pack (R.drop 12) 10765 49 3 4 0 = vR34_12 :=
  Dense.suffix (start := 12) (count := 6) qR34_18 pR34_12

private noncomputable def vR34_6 : Nat :=
  sevenBlock! R 10765 49 3 4 6 6 vR34_12

private theorem pR34_6 :
    Dense.pack ((R.drop 6).take 6) 10765 49 3 4 vR34_12 = vR34_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_6 : Dense.pack (R.drop 6) 10765 49 3 4 0 = vR34_6 :=
  Dense.suffix (start := 6) (count := 6) qR34_12 pR34_6

private theorem pR34_0 :
    Dense.pack (R.take 6) 10765 49 3 4 vR34_6 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_0 : Dense.pack R 10765 49 3 4 0 = result34 :=
  Dense.first (count := 6) qR34_6 pR34_0

theorem verifyA34 : Dense.widePack L 10765 49 3 4 0 = Dense.widePack R 10765 49 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL34_0,qR34_0]

end Erdos699.Peaks.Eight.Ord0341.P194
