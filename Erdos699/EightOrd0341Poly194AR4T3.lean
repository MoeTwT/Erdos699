module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (4, 3) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL43_192 : Nat :=
  sevenBlock! L 10765 49 4 3 192 3 0

private theorem qL43_192 : Dense.pack (L.drop 192) 10765 49 4 3 0 = vL43_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL43_186 : Nat :=
  sevenBlock! L 10765 49 4 3 186 6 vL43_192

private theorem pL43_186 :
    Dense.pack ((L.drop 186).take 6) 10765 49 4 3 vL43_192 = vL43_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_186 : Dense.pack (L.drop 186) 10765 49 4 3 0 = vL43_186 :=
  Dense.suffix (start := 186) (count := 6) qL43_192 pL43_186

private noncomputable def vL43_180 : Nat :=
  sevenBlock! L 10765 49 4 3 180 6 vL43_186

private theorem pL43_180 :
    Dense.pack ((L.drop 180).take 6) 10765 49 4 3 vL43_186 = vL43_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_180 : Dense.pack (L.drop 180) 10765 49 4 3 0 = vL43_180 :=
  Dense.suffix (start := 180) (count := 6) qL43_186 pL43_180

private noncomputable def vL43_174 : Nat :=
  sevenBlock! L 10765 49 4 3 174 6 vL43_180

private theorem pL43_174 :
    Dense.pack ((L.drop 174).take 6) 10765 49 4 3 vL43_180 = vL43_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_174 : Dense.pack (L.drop 174) 10765 49 4 3 0 = vL43_174 :=
  Dense.suffix (start := 174) (count := 6) qL43_180 pL43_174

private noncomputable def vL43_168 : Nat :=
  sevenBlock! L 10765 49 4 3 168 6 vL43_174

private theorem pL43_168 :
    Dense.pack ((L.drop 168).take 6) 10765 49 4 3 vL43_174 = vL43_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_168 : Dense.pack (L.drop 168) 10765 49 4 3 0 = vL43_168 :=
  Dense.suffix (start := 168) (count := 6) qL43_174 pL43_168

private noncomputable def vL43_162 : Nat :=
  sevenBlock! L 10765 49 4 3 162 6 vL43_168

private theorem pL43_162 :
    Dense.pack ((L.drop 162).take 6) 10765 49 4 3 vL43_168 = vL43_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_162 : Dense.pack (L.drop 162) 10765 49 4 3 0 = vL43_162 :=
  Dense.suffix (start := 162) (count := 6) qL43_168 pL43_162

private noncomputable def vL43_156 : Nat :=
  sevenBlock! L 10765 49 4 3 156 6 vL43_162

private theorem pL43_156 :
    Dense.pack ((L.drop 156).take 6) 10765 49 4 3 vL43_162 = vL43_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_156 : Dense.pack (L.drop 156) 10765 49 4 3 0 = vL43_156 :=
  Dense.suffix (start := 156) (count := 6) qL43_162 pL43_156

private noncomputable def vL43_150 : Nat :=
  sevenBlock! L 10765 49 4 3 150 6 vL43_156

private theorem pL43_150 :
    Dense.pack ((L.drop 150).take 6) 10765 49 4 3 vL43_156 = vL43_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_150 : Dense.pack (L.drop 150) 10765 49 4 3 0 = vL43_150 :=
  Dense.suffix (start := 150) (count := 6) qL43_156 pL43_150

private noncomputable def vL43_144 : Nat :=
  sevenBlock! L 10765 49 4 3 144 6 vL43_150

private theorem pL43_144 :
    Dense.pack ((L.drop 144).take 6) 10765 49 4 3 vL43_150 = vL43_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_144 : Dense.pack (L.drop 144) 10765 49 4 3 0 = vL43_144 :=
  Dense.suffix (start := 144) (count := 6) qL43_150 pL43_144

private noncomputable def vL43_138 : Nat :=
  sevenBlock! L 10765 49 4 3 138 6 vL43_144

private theorem pL43_138 :
    Dense.pack ((L.drop 138).take 6) 10765 49 4 3 vL43_144 = vL43_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_138 : Dense.pack (L.drop 138) 10765 49 4 3 0 = vL43_138 :=
  Dense.suffix (start := 138) (count := 6) qL43_144 pL43_138

private noncomputable def vL43_132 : Nat :=
  sevenBlock! L 10765 49 4 3 132 6 vL43_138

private theorem pL43_132 :
    Dense.pack ((L.drop 132).take 6) 10765 49 4 3 vL43_138 = vL43_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_132 : Dense.pack (L.drop 132) 10765 49 4 3 0 = vL43_132 :=
  Dense.suffix (start := 132) (count := 6) qL43_138 pL43_132

private noncomputable def vL43_126 : Nat :=
  sevenBlock! L 10765 49 4 3 126 6 vL43_132

private theorem pL43_126 :
    Dense.pack ((L.drop 126).take 6) 10765 49 4 3 vL43_132 = vL43_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_126 : Dense.pack (L.drop 126) 10765 49 4 3 0 = vL43_126 :=
  Dense.suffix (start := 126) (count := 6) qL43_132 pL43_126

private noncomputable def vL43_120 : Nat :=
  sevenBlock! L 10765 49 4 3 120 6 vL43_126

private theorem pL43_120 :
    Dense.pack ((L.drop 120).take 6) 10765 49 4 3 vL43_126 = vL43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_120 : Dense.pack (L.drop 120) 10765 49 4 3 0 = vL43_120 :=
  Dense.suffix (start := 120) (count := 6) qL43_126 pL43_120

private noncomputable def vL43_114 : Nat :=
  sevenBlock! L 10765 49 4 3 114 6 vL43_120

private theorem pL43_114 :
    Dense.pack ((L.drop 114).take 6) 10765 49 4 3 vL43_120 = vL43_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_114 : Dense.pack (L.drop 114) 10765 49 4 3 0 = vL43_114 :=
  Dense.suffix (start := 114) (count := 6) qL43_120 pL43_114

private noncomputable def vL43_108 : Nat :=
  sevenBlock! L 10765 49 4 3 108 6 vL43_114

private theorem pL43_108 :
    Dense.pack ((L.drop 108).take 6) 10765 49 4 3 vL43_114 = vL43_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_108 : Dense.pack (L.drop 108) 10765 49 4 3 0 = vL43_108 :=
  Dense.suffix (start := 108) (count := 6) qL43_114 pL43_108

private noncomputable def vL43_102 : Nat :=
  sevenBlock! L 10765 49 4 3 102 6 vL43_108

private theorem pL43_102 :
    Dense.pack ((L.drop 102).take 6) 10765 49 4 3 vL43_108 = vL43_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_102 : Dense.pack (L.drop 102) 10765 49 4 3 0 = vL43_102 :=
  Dense.suffix (start := 102) (count := 6) qL43_108 pL43_102

private noncomputable def vL43_96 : Nat :=
  sevenBlock! L 10765 49 4 3 96 6 vL43_102

private theorem pL43_96 :
    Dense.pack ((L.drop 96).take 6) 10765 49 4 3 vL43_102 = vL43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_96 : Dense.pack (L.drop 96) 10765 49 4 3 0 = vL43_96 :=
  Dense.suffix (start := 96) (count := 6) qL43_102 pL43_96

private noncomputable def vL43_90 : Nat :=
  sevenBlock! L 10765 49 4 3 90 6 vL43_96

private theorem pL43_90 :
    Dense.pack ((L.drop 90).take 6) 10765 49 4 3 vL43_96 = vL43_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_90 : Dense.pack (L.drop 90) 10765 49 4 3 0 = vL43_90 :=
  Dense.suffix (start := 90) (count := 6) qL43_96 pL43_90

private noncomputable def vL43_84 : Nat :=
  sevenBlock! L 10765 49 4 3 84 6 vL43_90

private theorem pL43_84 :
    Dense.pack ((L.drop 84).take 6) 10765 49 4 3 vL43_90 = vL43_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_84 : Dense.pack (L.drop 84) 10765 49 4 3 0 = vL43_84 :=
  Dense.suffix (start := 84) (count := 6) qL43_90 pL43_84

private noncomputable def vL43_78 : Nat :=
  sevenBlock! L 10765 49 4 3 78 6 vL43_84

private theorem pL43_78 :
    Dense.pack ((L.drop 78).take 6) 10765 49 4 3 vL43_84 = vL43_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_78 : Dense.pack (L.drop 78) 10765 49 4 3 0 = vL43_78 :=
  Dense.suffix (start := 78) (count := 6) qL43_84 pL43_78

private noncomputable def vL43_72 : Nat :=
  sevenBlock! L 10765 49 4 3 72 6 vL43_78

private theorem pL43_72 :
    Dense.pack ((L.drop 72).take 6) 10765 49 4 3 vL43_78 = vL43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_72 : Dense.pack (L.drop 72) 10765 49 4 3 0 = vL43_72 :=
  Dense.suffix (start := 72) (count := 6) qL43_78 pL43_72

private noncomputable def vL43_66 : Nat :=
  sevenBlock! L 10765 49 4 3 66 6 vL43_72

private theorem pL43_66 :
    Dense.pack ((L.drop 66).take 6) 10765 49 4 3 vL43_72 = vL43_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_66 : Dense.pack (L.drop 66) 10765 49 4 3 0 = vL43_66 :=
  Dense.suffix (start := 66) (count := 6) qL43_72 pL43_66

private noncomputable def vL43_60 : Nat :=
  sevenBlock! L 10765 49 4 3 60 6 vL43_66

private theorem pL43_60 :
    Dense.pack ((L.drop 60).take 6) 10765 49 4 3 vL43_66 = vL43_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_60 : Dense.pack (L.drop 60) 10765 49 4 3 0 = vL43_60 :=
  Dense.suffix (start := 60) (count := 6) qL43_66 pL43_60

private noncomputable def vL43_54 : Nat :=
  sevenBlock! L 10765 49 4 3 54 6 vL43_60

private theorem pL43_54 :
    Dense.pack ((L.drop 54).take 6) 10765 49 4 3 vL43_60 = vL43_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_54 : Dense.pack (L.drop 54) 10765 49 4 3 0 = vL43_54 :=
  Dense.suffix (start := 54) (count := 6) qL43_60 pL43_54

private noncomputable def vL43_48 : Nat :=
  sevenBlock! L 10765 49 4 3 48 6 vL43_54

private theorem pL43_48 :
    Dense.pack ((L.drop 48).take 6) 10765 49 4 3 vL43_54 = vL43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_48 : Dense.pack (L.drop 48) 10765 49 4 3 0 = vL43_48 :=
  Dense.suffix (start := 48) (count := 6) qL43_54 pL43_48

private noncomputable def vL43_42 : Nat :=
  sevenBlock! L 10765 49 4 3 42 6 vL43_48

private theorem pL43_42 :
    Dense.pack ((L.drop 42).take 6) 10765 49 4 3 vL43_48 = vL43_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_42 : Dense.pack (L.drop 42) 10765 49 4 3 0 = vL43_42 :=
  Dense.suffix (start := 42) (count := 6) qL43_48 pL43_42

private noncomputable def vL43_36 : Nat :=
  sevenBlock! L 10765 49 4 3 36 6 vL43_42

private theorem pL43_36 :
    Dense.pack ((L.drop 36).take 6) 10765 49 4 3 vL43_42 = vL43_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_36 : Dense.pack (L.drop 36) 10765 49 4 3 0 = vL43_36 :=
  Dense.suffix (start := 36) (count := 6) qL43_42 pL43_36

private noncomputable def vL43_30 : Nat :=
  sevenBlock! L 10765 49 4 3 30 6 vL43_36

private theorem pL43_30 :
    Dense.pack ((L.drop 30).take 6) 10765 49 4 3 vL43_36 = vL43_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_30 : Dense.pack (L.drop 30) 10765 49 4 3 0 = vL43_30 :=
  Dense.suffix (start := 30) (count := 6) qL43_36 pL43_30

private noncomputable def vL43_24 : Nat :=
  sevenBlock! L 10765 49 4 3 24 6 vL43_30

private theorem pL43_24 :
    Dense.pack ((L.drop 24).take 6) 10765 49 4 3 vL43_30 = vL43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_24 : Dense.pack (L.drop 24) 10765 49 4 3 0 = vL43_24 :=
  Dense.suffix (start := 24) (count := 6) qL43_30 pL43_24

private noncomputable def vL43_18 : Nat :=
  sevenBlock! L 10765 49 4 3 18 6 vL43_24

private theorem pL43_18 :
    Dense.pack ((L.drop 18).take 6) 10765 49 4 3 vL43_24 = vL43_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_18 : Dense.pack (L.drop 18) 10765 49 4 3 0 = vL43_18 :=
  Dense.suffix (start := 18) (count := 6) qL43_24 pL43_18

private noncomputable def vL43_12 : Nat :=
  sevenBlock! L 10765 49 4 3 12 6 vL43_18

private theorem pL43_12 :
    Dense.pack ((L.drop 12).take 6) 10765 49 4 3 vL43_18 = vL43_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_12 : Dense.pack (L.drop 12) 10765 49 4 3 0 = vL43_12 :=
  Dense.suffix (start := 12) (count := 6) qL43_18 pL43_12

private noncomputable def vL43_6 : Nat :=
  sevenBlock! L 10765 49 4 3 6 6 vL43_12

private theorem pL43_6 :
    Dense.pack ((L.drop 6).take 6) 10765 49 4 3 vL43_12 = vL43_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_6 : Dense.pack (L.drop 6) 10765 49 4 3 0 = vL43_6 :=
  Dense.suffix (start := 6) (count := 6) qL43_12 pL43_6

private noncomputable def result43 : Nat :=
  sevenBlock! L 10765 49 4 3 0 6 vL43_6

private theorem pL43_0 :
    Dense.pack (L.take 6) 10765 49 4 3 vL43_6 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_0 : Dense.pack L 10765 49 4 3 0 = result43 :=
  Dense.first (count := 6) qL43_6 pL43_0

private noncomputable def vR43_192 : Nat :=
  sevenBlock! R 10765 49 4 3 192 3 0

private theorem qR43_192 : Dense.pack (R.drop 192) 10765 49 4 3 0 = vR43_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR43_186 : Nat :=
  sevenBlock! R 10765 49 4 3 186 6 vR43_192

private theorem pR43_186 :
    Dense.pack ((R.drop 186).take 6) 10765 49 4 3 vR43_192 = vR43_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_186 : Dense.pack (R.drop 186) 10765 49 4 3 0 = vR43_186 :=
  Dense.suffix (start := 186) (count := 6) qR43_192 pR43_186

private noncomputable def vR43_180 : Nat :=
  sevenBlock! R 10765 49 4 3 180 6 vR43_186

private theorem pR43_180 :
    Dense.pack ((R.drop 180).take 6) 10765 49 4 3 vR43_186 = vR43_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_180 : Dense.pack (R.drop 180) 10765 49 4 3 0 = vR43_180 :=
  Dense.suffix (start := 180) (count := 6) qR43_186 pR43_180

private noncomputable def vR43_174 : Nat :=
  sevenBlock! R 10765 49 4 3 174 6 vR43_180

private theorem pR43_174 :
    Dense.pack ((R.drop 174).take 6) 10765 49 4 3 vR43_180 = vR43_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_174 : Dense.pack (R.drop 174) 10765 49 4 3 0 = vR43_174 :=
  Dense.suffix (start := 174) (count := 6) qR43_180 pR43_174

private noncomputable def vR43_168 : Nat :=
  sevenBlock! R 10765 49 4 3 168 6 vR43_174

private theorem pR43_168 :
    Dense.pack ((R.drop 168).take 6) 10765 49 4 3 vR43_174 = vR43_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_168 : Dense.pack (R.drop 168) 10765 49 4 3 0 = vR43_168 :=
  Dense.suffix (start := 168) (count := 6) qR43_174 pR43_168

private noncomputable def vR43_162 : Nat :=
  sevenBlock! R 10765 49 4 3 162 6 vR43_168

private theorem pR43_162 :
    Dense.pack ((R.drop 162).take 6) 10765 49 4 3 vR43_168 = vR43_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_162 : Dense.pack (R.drop 162) 10765 49 4 3 0 = vR43_162 :=
  Dense.suffix (start := 162) (count := 6) qR43_168 pR43_162

private noncomputable def vR43_156 : Nat :=
  sevenBlock! R 10765 49 4 3 156 6 vR43_162

private theorem pR43_156 :
    Dense.pack ((R.drop 156).take 6) 10765 49 4 3 vR43_162 = vR43_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_156 : Dense.pack (R.drop 156) 10765 49 4 3 0 = vR43_156 :=
  Dense.suffix (start := 156) (count := 6) qR43_162 pR43_156

private noncomputable def vR43_150 : Nat :=
  sevenBlock! R 10765 49 4 3 150 6 vR43_156

private theorem pR43_150 :
    Dense.pack ((R.drop 150).take 6) 10765 49 4 3 vR43_156 = vR43_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_150 : Dense.pack (R.drop 150) 10765 49 4 3 0 = vR43_150 :=
  Dense.suffix (start := 150) (count := 6) qR43_156 pR43_150

private noncomputable def vR43_144 : Nat :=
  sevenBlock! R 10765 49 4 3 144 6 vR43_150

private theorem pR43_144 :
    Dense.pack ((R.drop 144).take 6) 10765 49 4 3 vR43_150 = vR43_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_144 : Dense.pack (R.drop 144) 10765 49 4 3 0 = vR43_144 :=
  Dense.suffix (start := 144) (count := 6) qR43_150 pR43_144

private noncomputable def vR43_138 : Nat :=
  sevenBlock! R 10765 49 4 3 138 6 vR43_144

private theorem pR43_138 :
    Dense.pack ((R.drop 138).take 6) 10765 49 4 3 vR43_144 = vR43_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_138 : Dense.pack (R.drop 138) 10765 49 4 3 0 = vR43_138 :=
  Dense.suffix (start := 138) (count := 6) qR43_144 pR43_138

private noncomputable def vR43_132 : Nat :=
  sevenBlock! R 10765 49 4 3 132 6 vR43_138

private theorem pR43_132 :
    Dense.pack ((R.drop 132).take 6) 10765 49 4 3 vR43_138 = vR43_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_132 : Dense.pack (R.drop 132) 10765 49 4 3 0 = vR43_132 :=
  Dense.suffix (start := 132) (count := 6) qR43_138 pR43_132

private noncomputable def vR43_126 : Nat :=
  sevenBlock! R 10765 49 4 3 126 6 vR43_132

private theorem pR43_126 :
    Dense.pack ((R.drop 126).take 6) 10765 49 4 3 vR43_132 = vR43_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_126 : Dense.pack (R.drop 126) 10765 49 4 3 0 = vR43_126 :=
  Dense.suffix (start := 126) (count := 6) qR43_132 pR43_126

private noncomputable def vR43_120 : Nat :=
  sevenBlock! R 10765 49 4 3 120 6 vR43_126

private theorem pR43_120 :
    Dense.pack ((R.drop 120).take 6) 10765 49 4 3 vR43_126 = vR43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_120 : Dense.pack (R.drop 120) 10765 49 4 3 0 = vR43_120 :=
  Dense.suffix (start := 120) (count := 6) qR43_126 pR43_120

private noncomputable def vR43_114 : Nat :=
  sevenBlock! R 10765 49 4 3 114 6 vR43_120

private theorem pR43_114 :
    Dense.pack ((R.drop 114).take 6) 10765 49 4 3 vR43_120 = vR43_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_114 : Dense.pack (R.drop 114) 10765 49 4 3 0 = vR43_114 :=
  Dense.suffix (start := 114) (count := 6) qR43_120 pR43_114

private noncomputable def vR43_108 : Nat :=
  sevenBlock! R 10765 49 4 3 108 6 vR43_114

private theorem pR43_108 :
    Dense.pack ((R.drop 108).take 6) 10765 49 4 3 vR43_114 = vR43_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_108 : Dense.pack (R.drop 108) 10765 49 4 3 0 = vR43_108 :=
  Dense.suffix (start := 108) (count := 6) qR43_114 pR43_108

private noncomputable def vR43_102 : Nat :=
  sevenBlock! R 10765 49 4 3 102 6 vR43_108

private theorem pR43_102 :
    Dense.pack ((R.drop 102).take 6) 10765 49 4 3 vR43_108 = vR43_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_102 : Dense.pack (R.drop 102) 10765 49 4 3 0 = vR43_102 :=
  Dense.suffix (start := 102) (count := 6) qR43_108 pR43_102

private noncomputable def vR43_96 : Nat :=
  sevenBlock! R 10765 49 4 3 96 6 vR43_102

private theorem pR43_96 :
    Dense.pack ((R.drop 96).take 6) 10765 49 4 3 vR43_102 = vR43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_96 : Dense.pack (R.drop 96) 10765 49 4 3 0 = vR43_96 :=
  Dense.suffix (start := 96) (count := 6) qR43_102 pR43_96

private noncomputable def vR43_90 : Nat :=
  sevenBlock! R 10765 49 4 3 90 6 vR43_96

private theorem pR43_90 :
    Dense.pack ((R.drop 90).take 6) 10765 49 4 3 vR43_96 = vR43_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_90 : Dense.pack (R.drop 90) 10765 49 4 3 0 = vR43_90 :=
  Dense.suffix (start := 90) (count := 6) qR43_96 pR43_90

private noncomputable def vR43_84 : Nat :=
  sevenBlock! R 10765 49 4 3 84 6 vR43_90

private theorem pR43_84 :
    Dense.pack ((R.drop 84).take 6) 10765 49 4 3 vR43_90 = vR43_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_84 : Dense.pack (R.drop 84) 10765 49 4 3 0 = vR43_84 :=
  Dense.suffix (start := 84) (count := 6) qR43_90 pR43_84

private noncomputable def vR43_78 : Nat :=
  sevenBlock! R 10765 49 4 3 78 6 vR43_84

private theorem pR43_78 :
    Dense.pack ((R.drop 78).take 6) 10765 49 4 3 vR43_84 = vR43_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_78 : Dense.pack (R.drop 78) 10765 49 4 3 0 = vR43_78 :=
  Dense.suffix (start := 78) (count := 6) qR43_84 pR43_78

private noncomputable def vR43_72 : Nat :=
  sevenBlock! R 10765 49 4 3 72 6 vR43_78

private theorem pR43_72 :
    Dense.pack ((R.drop 72).take 6) 10765 49 4 3 vR43_78 = vR43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_72 : Dense.pack (R.drop 72) 10765 49 4 3 0 = vR43_72 :=
  Dense.suffix (start := 72) (count := 6) qR43_78 pR43_72

private noncomputable def vR43_66 : Nat :=
  sevenBlock! R 10765 49 4 3 66 6 vR43_72

private theorem pR43_66 :
    Dense.pack ((R.drop 66).take 6) 10765 49 4 3 vR43_72 = vR43_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_66 : Dense.pack (R.drop 66) 10765 49 4 3 0 = vR43_66 :=
  Dense.suffix (start := 66) (count := 6) qR43_72 pR43_66

private noncomputable def vR43_60 : Nat :=
  sevenBlock! R 10765 49 4 3 60 6 vR43_66

private theorem pR43_60 :
    Dense.pack ((R.drop 60).take 6) 10765 49 4 3 vR43_66 = vR43_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_60 : Dense.pack (R.drop 60) 10765 49 4 3 0 = vR43_60 :=
  Dense.suffix (start := 60) (count := 6) qR43_66 pR43_60

private noncomputable def vR43_54 : Nat :=
  sevenBlock! R 10765 49 4 3 54 6 vR43_60

private theorem pR43_54 :
    Dense.pack ((R.drop 54).take 6) 10765 49 4 3 vR43_60 = vR43_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_54 : Dense.pack (R.drop 54) 10765 49 4 3 0 = vR43_54 :=
  Dense.suffix (start := 54) (count := 6) qR43_60 pR43_54

private noncomputable def vR43_48 : Nat :=
  sevenBlock! R 10765 49 4 3 48 6 vR43_54

private theorem pR43_48 :
    Dense.pack ((R.drop 48).take 6) 10765 49 4 3 vR43_54 = vR43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_48 : Dense.pack (R.drop 48) 10765 49 4 3 0 = vR43_48 :=
  Dense.suffix (start := 48) (count := 6) qR43_54 pR43_48

private noncomputable def vR43_42 : Nat :=
  sevenBlock! R 10765 49 4 3 42 6 vR43_48

private theorem pR43_42 :
    Dense.pack ((R.drop 42).take 6) 10765 49 4 3 vR43_48 = vR43_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_42 : Dense.pack (R.drop 42) 10765 49 4 3 0 = vR43_42 :=
  Dense.suffix (start := 42) (count := 6) qR43_48 pR43_42

private noncomputable def vR43_36 : Nat :=
  sevenBlock! R 10765 49 4 3 36 6 vR43_42

private theorem pR43_36 :
    Dense.pack ((R.drop 36).take 6) 10765 49 4 3 vR43_42 = vR43_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_36 : Dense.pack (R.drop 36) 10765 49 4 3 0 = vR43_36 :=
  Dense.suffix (start := 36) (count := 6) qR43_42 pR43_36

private noncomputable def vR43_30 : Nat :=
  sevenBlock! R 10765 49 4 3 30 6 vR43_36

private theorem pR43_30 :
    Dense.pack ((R.drop 30).take 6) 10765 49 4 3 vR43_36 = vR43_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_30 : Dense.pack (R.drop 30) 10765 49 4 3 0 = vR43_30 :=
  Dense.suffix (start := 30) (count := 6) qR43_36 pR43_30

private noncomputable def vR43_24 : Nat :=
  sevenBlock! R 10765 49 4 3 24 6 vR43_30

private theorem pR43_24 :
    Dense.pack ((R.drop 24).take 6) 10765 49 4 3 vR43_30 = vR43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_24 : Dense.pack (R.drop 24) 10765 49 4 3 0 = vR43_24 :=
  Dense.suffix (start := 24) (count := 6) qR43_30 pR43_24

private noncomputable def vR43_18 : Nat :=
  sevenBlock! R 10765 49 4 3 18 6 vR43_24

private theorem pR43_18 :
    Dense.pack ((R.drop 18).take 6) 10765 49 4 3 vR43_24 = vR43_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_18 : Dense.pack (R.drop 18) 10765 49 4 3 0 = vR43_18 :=
  Dense.suffix (start := 18) (count := 6) qR43_24 pR43_18

private noncomputable def vR43_12 : Nat :=
  sevenBlock! R 10765 49 4 3 12 6 vR43_18

private theorem pR43_12 :
    Dense.pack ((R.drop 12).take 6) 10765 49 4 3 vR43_18 = vR43_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_12 : Dense.pack (R.drop 12) 10765 49 4 3 0 = vR43_12 :=
  Dense.suffix (start := 12) (count := 6) qR43_18 pR43_12

private noncomputable def vR43_6 : Nat :=
  sevenBlock! R 10765 49 4 3 6 6 vR43_12

private theorem pR43_6 :
    Dense.pack ((R.drop 6).take 6) 10765 49 4 3 vR43_12 = vR43_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_6 : Dense.pack (R.drop 6) 10765 49 4 3 0 = vR43_6 :=
  Dense.suffix (start := 6) (count := 6) qR43_12 pR43_6

private theorem pR43_0 :
    Dense.pack (R.take 6) 10765 49 4 3 vR43_6 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_0 : Dense.pack R 10765 49 4 3 0 = result43 :=
  Dense.first (count := 6) qR43_6 pR43_0

theorem verifyA43 : Dense.widePack L 10765 49 4 3 0 = Dense.widePack R 10765 49 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL43_0,qR43_0]

end Erdos699.Peaks.Eight.Ord0341.P194
