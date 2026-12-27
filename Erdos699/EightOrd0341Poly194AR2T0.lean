module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (2, 0) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL20_192 : Nat :=
  sevenBlock! L 10765 65 2 0 192 3 0

private theorem qL20_192 : Dense.pack (L.drop 192) 10765 65 2 0 0 = vL20_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL20_186 : Nat :=
  sevenBlock! L 10765 65 2 0 186 6 vL20_192

private theorem pL20_186 :
    Dense.pack ((L.drop 186).take 6) 10765 65 2 0 vL20_192 = vL20_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_186 : Dense.pack (L.drop 186) 10765 65 2 0 0 = vL20_186 :=
  Dense.suffix (start := 186) (count := 6) qL20_192 pL20_186

private noncomputable def vL20_180 : Nat :=
  sevenBlock! L 10765 65 2 0 180 6 vL20_186

private theorem pL20_180 :
    Dense.pack ((L.drop 180).take 6) 10765 65 2 0 vL20_186 = vL20_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_180 : Dense.pack (L.drop 180) 10765 65 2 0 0 = vL20_180 :=
  Dense.suffix (start := 180) (count := 6) qL20_186 pL20_180

private noncomputable def vL20_174 : Nat :=
  sevenBlock! L 10765 65 2 0 174 6 vL20_180

private theorem pL20_174 :
    Dense.pack ((L.drop 174).take 6) 10765 65 2 0 vL20_180 = vL20_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_174 : Dense.pack (L.drop 174) 10765 65 2 0 0 = vL20_174 :=
  Dense.suffix (start := 174) (count := 6) qL20_180 pL20_174

private noncomputable def vL20_168 : Nat :=
  sevenBlock! L 10765 65 2 0 168 6 vL20_174

private theorem pL20_168 :
    Dense.pack ((L.drop 168).take 6) 10765 65 2 0 vL20_174 = vL20_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_168 : Dense.pack (L.drop 168) 10765 65 2 0 0 = vL20_168 :=
  Dense.suffix (start := 168) (count := 6) qL20_174 pL20_168

private noncomputable def vL20_162 : Nat :=
  sevenBlock! L 10765 65 2 0 162 6 vL20_168

private theorem pL20_162 :
    Dense.pack ((L.drop 162).take 6) 10765 65 2 0 vL20_168 = vL20_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_162 : Dense.pack (L.drop 162) 10765 65 2 0 0 = vL20_162 :=
  Dense.suffix (start := 162) (count := 6) qL20_168 pL20_162

private noncomputable def vL20_156 : Nat :=
  sevenBlock! L 10765 65 2 0 156 6 vL20_162

private theorem pL20_156 :
    Dense.pack ((L.drop 156).take 6) 10765 65 2 0 vL20_162 = vL20_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_156 : Dense.pack (L.drop 156) 10765 65 2 0 0 = vL20_156 :=
  Dense.suffix (start := 156) (count := 6) qL20_162 pL20_156

private noncomputable def vL20_150 : Nat :=
  sevenBlock! L 10765 65 2 0 150 6 vL20_156

private theorem pL20_150 :
    Dense.pack ((L.drop 150).take 6) 10765 65 2 0 vL20_156 = vL20_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_150 : Dense.pack (L.drop 150) 10765 65 2 0 0 = vL20_150 :=
  Dense.suffix (start := 150) (count := 6) qL20_156 pL20_150

private noncomputable def vL20_144 : Nat :=
  sevenBlock! L 10765 65 2 0 144 6 vL20_150

private theorem pL20_144 :
    Dense.pack ((L.drop 144).take 6) 10765 65 2 0 vL20_150 = vL20_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_144 : Dense.pack (L.drop 144) 10765 65 2 0 0 = vL20_144 :=
  Dense.suffix (start := 144) (count := 6) qL20_150 pL20_144

private noncomputable def vL20_138 : Nat :=
  sevenBlock! L 10765 65 2 0 138 6 vL20_144

private theorem pL20_138 :
    Dense.pack ((L.drop 138).take 6) 10765 65 2 0 vL20_144 = vL20_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_138 : Dense.pack (L.drop 138) 10765 65 2 0 0 = vL20_138 :=
  Dense.suffix (start := 138) (count := 6) qL20_144 pL20_138

private noncomputable def vL20_132 : Nat :=
  sevenBlock! L 10765 65 2 0 132 6 vL20_138

private theorem pL20_132 :
    Dense.pack ((L.drop 132).take 6) 10765 65 2 0 vL20_138 = vL20_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_132 : Dense.pack (L.drop 132) 10765 65 2 0 0 = vL20_132 :=
  Dense.suffix (start := 132) (count := 6) qL20_138 pL20_132

private noncomputable def vL20_126 : Nat :=
  sevenBlock! L 10765 65 2 0 126 6 vL20_132

private theorem pL20_126 :
    Dense.pack ((L.drop 126).take 6) 10765 65 2 0 vL20_132 = vL20_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_126 : Dense.pack (L.drop 126) 10765 65 2 0 0 = vL20_126 :=
  Dense.suffix (start := 126) (count := 6) qL20_132 pL20_126

private noncomputable def vL20_120 : Nat :=
  sevenBlock! L 10765 65 2 0 120 6 vL20_126

private theorem pL20_120 :
    Dense.pack ((L.drop 120).take 6) 10765 65 2 0 vL20_126 = vL20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_120 : Dense.pack (L.drop 120) 10765 65 2 0 0 = vL20_120 :=
  Dense.suffix (start := 120) (count := 6) qL20_126 pL20_120

private noncomputable def vL20_114 : Nat :=
  sevenBlock! L 10765 65 2 0 114 6 vL20_120

private theorem pL20_114 :
    Dense.pack ((L.drop 114).take 6) 10765 65 2 0 vL20_120 = vL20_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_114 : Dense.pack (L.drop 114) 10765 65 2 0 0 = vL20_114 :=
  Dense.suffix (start := 114) (count := 6) qL20_120 pL20_114

private noncomputable def vL20_108 : Nat :=
  sevenBlock! L 10765 65 2 0 108 6 vL20_114

private theorem pL20_108 :
    Dense.pack ((L.drop 108).take 6) 10765 65 2 0 vL20_114 = vL20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_108 : Dense.pack (L.drop 108) 10765 65 2 0 0 = vL20_108 :=
  Dense.suffix (start := 108) (count := 6) qL20_114 pL20_108

private noncomputable def vL20_102 : Nat :=
  sevenBlock! L 10765 65 2 0 102 6 vL20_108

private theorem pL20_102 :
    Dense.pack ((L.drop 102).take 6) 10765 65 2 0 vL20_108 = vL20_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_102 : Dense.pack (L.drop 102) 10765 65 2 0 0 = vL20_102 :=
  Dense.suffix (start := 102) (count := 6) qL20_108 pL20_102

private noncomputable def vL20_96 : Nat :=
  sevenBlock! L 10765 65 2 0 96 6 vL20_102

private theorem pL20_96 :
    Dense.pack ((L.drop 96).take 6) 10765 65 2 0 vL20_102 = vL20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_96 : Dense.pack (L.drop 96) 10765 65 2 0 0 = vL20_96 :=
  Dense.suffix (start := 96) (count := 6) qL20_102 pL20_96

private noncomputable def vL20_90 : Nat :=
  sevenBlock! L 10765 65 2 0 90 6 vL20_96

private theorem pL20_90 :
    Dense.pack ((L.drop 90).take 6) 10765 65 2 0 vL20_96 = vL20_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_90 : Dense.pack (L.drop 90) 10765 65 2 0 0 = vL20_90 :=
  Dense.suffix (start := 90) (count := 6) qL20_96 pL20_90

private noncomputable def vL20_84 : Nat :=
  sevenBlock! L 10765 65 2 0 84 6 vL20_90

private theorem pL20_84 :
    Dense.pack ((L.drop 84).take 6) 10765 65 2 0 vL20_90 = vL20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_84 : Dense.pack (L.drop 84) 10765 65 2 0 0 = vL20_84 :=
  Dense.suffix (start := 84) (count := 6) qL20_90 pL20_84

private noncomputable def vL20_78 : Nat :=
  sevenBlock! L 10765 65 2 0 78 6 vL20_84

private theorem pL20_78 :
    Dense.pack ((L.drop 78).take 6) 10765 65 2 0 vL20_84 = vL20_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_78 : Dense.pack (L.drop 78) 10765 65 2 0 0 = vL20_78 :=
  Dense.suffix (start := 78) (count := 6) qL20_84 pL20_78

private noncomputable def vL20_72 : Nat :=
  sevenBlock! L 10765 65 2 0 72 6 vL20_78

private theorem pL20_72 :
    Dense.pack ((L.drop 72).take 6) 10765 65 2 0 vL20_78 = vL20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_72 : Dense.pack (L.drop 72) 10765 65 2 0 0 = vL20_72 :=
  Dense.suffix (start := 72) (count := 6) qL20_78 pL20_72

private noncomputable def vL20_66 : Nat :=
  sevenBlock! L 10765 65 2 0 66 6 vL20_72

private theorem pL20_66 :
    Dense.pack ((L.drop 66).take 6) 10765 65 2 0 vL20_72 = vL20_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_66 : Dense.pack (L.drop 66) 10765 65 2 0 0 = vL20_66 :=
  Dense.suffix (start := 66) (count := 6) qL20_72 pL20_66

private noncomputable def vL20_60 : Nat :=
  sevenBlock! L 10765 65 2 0 60 6 vL20_66

private theorem pL20_60 :
    Dense.pack ((L.drop 60).take 6) 10765 65 2 0 vL20_66 = vL20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_60 : Dense.pack (L.drop 60) 10765 65 2 0 0 = vL20_60 :=
  Dense.suffix (start := 60) (count := 6) qL20_66 pL20_60

private noncomputable def vL20_54 : Nat :=
  sevenBlock! L 10765 65 2 0 54 6 vL20_60

private theorem pL20_54 :
    Dense.pack ((L.drop 54).take 6) 10765 65 2 0 vL20_60 = vL20_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_54 : Dense.pack (L.drop 54) 10765 65 2 0 0 = vL20_54 :=
  Dense.suffix (start := 54) (count := 6) qL20_60 pL20_54

private noncomputable def vL20_48 : Nat :=
  sevenBlock! L 10765 65 2 0 48 6 vL20_54

private theorem pL20_48 :
    Dense.pack ((L.drop 48).take 6) 10765 65 2 0 vL20_54 = vL20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_48 : Dense.pack (L.drop 48) 10765 65 2 0 0 = vL20_48 :=
  Dense.suffix (start := 48) (count := 6) qL20_54 pL20_48

private noncomputable def vL20_42 : Nat :=
  sevenBlock! L 10765 65 2 0 42 6 vL20_48

private theorem pL20_42 :
    Dense.pack ((L.drop 42).take 6) 10765 65 2 0 vL20_48 = vL20_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_42 : Dense.pack (L.drop 42) 10765 65 2 0 0 = vL20_42 :=
  Dense.suffix (start := 42) (count := 6) qL20_48 pL20_42

private noncomputable def vL20_36 : Nat :=
  sevenBlock! L 10765 65 2 0 36 6 vL20_42

private theorem pL20_36 :
    Dense.pack ((L.drop 36).take 6) 10765 65 2 0 vL20_42 = vL20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_36 : Dense.pack (L.drop 36) 10765 65 2 0 0 = vL20_36 :=
  Dense.suffix (start := 36) (count := 6) qL20_42 pL20_36

private noncomputable def vL20_30 : Nat :=
  sevenBlock! L 10765 65 2 0 30 6 vL20_36

private theorem pL20_30 :
    Dense.pack ((L.drop 30).take 6) 10765 65 2 0 vL20_36 = vL20_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_30 : Dense.pack (L.drop 30) 10765 65 2 0 0 = vL20_30 :=
  Dense.suffix (start := 30) (count := 6) qL20_36 pL20_30

private noncomputable def vL20_24 : Nat :=
  sevenBlock! L 10765 65 2 0 24 6 vL20_30

private theorem pL20_24 :
    Dense.pack ((L.drop 24).take 6) 10765 65 2 0 vL20_30 = vL20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_24 : Dense.pack (L.drop 24) 10765 65 2 0 0 = vL20_24 :=
  Dense.suffix (start := 24) (count := 6) qL20_30 pL20_24

private noncomputable def vL20_18 : Nat :=
  sevenBlock! L 10765 65 2 0 18 6 vL20_24

private theorem pL20_18 :
    Dense.pack ((L.drop 18).take 6) 10765 65 2 0 vL20_24 = vL20_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_18 : Dense.pack (L.drop 18) 10765 65 2 0 0 = vL20_18 :=
  Dense.suffix (start := 18) (count := 6) qL20_24 pL20_18

private noncomputable def vL20_12 : Nat :=
  sevenBlock! L 10765 65 2 0 12 6 vL20_18

private theorem pL20_12 :
    Dense.pack ((L.drop 12).take 6) 10765 65 2 0 vL20_18 = vL20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_12 : Dense.pack (L.drop 12) 10765 65 2 0 0 = vL20_12 :=
  Dense.suffix (start := 12) (count := 6) qL20_18 pL20_12

private noncomputable def vL20_6 : Nat :=
  sevenBlock! L 10765 65 2 0 6 6 vL20_12

private theorem pL20_6 :
    Dense.pack ((L.drop 6).take 6) 10765 65 2 0 vL20_12 = vL20_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_6 : Dense.pack (L.drop 6) 10765 65 2 0 0 = vL20_6 :=
  Dense.suffix (start := 6) (count := 6) qL20_12 pL20_6

private noncomputable def result20 : Nat :=
  sevenBlock! L 10765 65 2 0 0 6 vL20_6

private theorem pL20_0 :
    Dense.pack (L.take 6) 10765 65 2 0 vL20_6 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_0 : Dense.pack L 10765 65 2 0 0 = result20 :=
  Dense.first (count := 6) qL20_6 pL20_0

private noncomputable def vR20_192 : Nat :=
  sevenBlock! R 10765 65 2 0 192 3 0

private theorem qR20_192 : Dense.pack (R.drop 192) 10765 65 2 0 0 = vR20_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR20_186 : Nat :=
  sevenBlock! R 10765 65 2 0 186 6 vR20_192

private theorem pR20_186 :
    Dense.pack ((R.drop 186).take 6) 10765 65 2 0 vR20_192 = vR20_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_186 : Dense.pack (R.drop 186) 10765 65 2 0 0 = vR20_186 :=
  Dense.suffix (start := 186) (count := 6) qR20_192 pR20_186

private noncomputable def vR20_180 : Nat :=
  sevenBlock! R 10765 65 2 0 180 6 vR20_186

private theorem pR20_180 :
    Dense.pack ((R.drop 180).take 6) 10765 65 2 0 vR20_186 = vR20_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_180 : Dense.pack (R.drop 180) 10765 65 2 0 0 = vR20_180 :=
  Dense.suffix (start := 180) (count := 6) qR20_186 pR20_180

private noncomputable def vR20_174 : Nat :=
  sevenBlock! R 10765 65 2 0 174 6 vR20_180

private theorem pR20_174 :
    Dense.pack ((R.drop 174).take 6) 10765 65 2 0 vR20_180 = vR20_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_174 : Dense.pack (R.drop 174) 10765 65 2 0 0 = vR20_174 :=
  Dense.suffix (start := 174) (count := 6) qR20_180 pR20_174

private noncomputable def vR20_168 : Nat :=
  sevenBlock! R 10765 65 2 0 168 6 vR20_174

private theorem pR20_168 :
    Dense.pack ((R.drop 168).take 6) 10765 65 2 0 vR20_174 = vR20_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_168 : Dense.pack (R.drop 168) 10765 65 2 0 0 = vR20_168 :=
  Dense.suffix (start := 168) (count := 6) qR20_174 pR20_168

private noncomputable def vR20_162 : Nat :=
  sevenBlock! R 10765 65 2 0 162 6 vR20_168

private theorem pR20_162 :
    Dense.pack ((R.drop 162).take 6) 10765 65 2 0 vR20_168 = vR20_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_162 : Dense.pack (R.drop 162) 10765 65 2 0 0 = vR20_162 :=
  Dense.suffix (start := 162) (count := 6) qR20_168 pR20_162

private noncomputable def vR20_156 : Nat :=
  sevenBlock! R 10765 65 2 0 156 6 vR20_162

private theorem pR20_156 :
    Dense.pack ((R.drop 156).take 6) 10765 65 2 0 vR20_162 = vR20_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_156 : Dense.pack (R.drop 156) 10765 65 2 0 0 = vR20_156 :=
  Dense.suffix (start := 156) (count := 6) qR20_162 pR20_156

private noncomputable def vR20_150 : Nat :=
  sevenBlock! R 10765 65 2 0 150 6 vR20_156

private theorem pR20_150 :
    Dense.pack ((R.drop 150).take 6) 10765 65 2 0 vR20_156 = vR20_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_150 : Dense.pack (R.drop 150) 10765 65 2 0 0 = vR20_150 :=
  Dense.suffix (start := 150) (count := 6) qR20_156 pR20_150

private noncomputable def vR20_144 : Nat :=
  sevenBlock! R 10765 65 2 0 144 6 vR20_150

private theorem pR20_144 :
    Dense.pack ((R.drop 144).take 6) 10765 65 2 0 vR20_150 = vR20_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_144 : Dense.pack (R.drop 144) 10765 65 2 0 0 = vR20_144 :=
  Dense.suffix (start := 144) (count := 6) qR20_150 pR20_144

private noncomputable def vR20_138 : Nat :=
  sevenBlock! R 10765 65 2 0 138 6 vR20_144

private theorem pR20_138 :
    Dense.pack ((R.drop 138).take 6) 10765 65 2 0 vR20_144 = vR20_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_138 : Dense.pack (R.drop 138) 10765 65 2 0 0 = vR20_138 :=
  Dense.suffix (start := 138) (count := 6) qR20_144 pR20_138

private noncomputable def vR20_132 : Nat :=
  sevenBlock! R 10765 65 2 0 132 6 vR20_138

private theorem pR20_132 :
    Dense.pack ((R.drop 132).take 6) 10765 65 2 0 vR20_138 = vR20_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_132 : Dense.pack (R.drop 132) 10765 65 2 0 0 = vR20_132 :=
  Dense.suffix (start := 132) (count := 6) qR20_138 pR20_132

private noncomputable def vR20_126 : Nat :=
  sevenBlock! R 10765 65 2 0 126 6 vR20_132

private theorem pR20_126 :
    Dense.pack ((R.drop 126).take 6) 10765 65 2 0 vR20_132 = vR20_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_126 : Dense.pack (R.drop 126) 10765 65 2 0 0 = vR20_126 :=
  Dense.suffix (start := 126) (count := 6) qR20_132 pR20_126

private noncomputable def vR20_120 : Nat :=
  sevenBlock! R 10765 65 2 0 120 6 vR20_126

private theorem pR20_120 :
    Dense.pack ((R.drop 120).take 6) 10765 65 2 0 vR20_126 = vR20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_120 : Dense.pack (R.drop 120) 10765 65 2 0 0 = vR20_120 :=
  Dense.suffix (start := 120) (count := 6) qR20_126 pR20_120

private noncomputable def vR20_114 : Nat :=
  sevenBlock! R 10765 65 2 0 114 6 vR20_120

private theorem pR20_114 :
    Dense.pack ((R.drop 114).take 6) 10765 65 2 0 vR20_120 = vR20_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_114 : Dense.pack (R.drop 114) 10765 65 2 0 0 = vR20_114 :=
  Dense.suffix (start := 114) (count := 6) qR20_120 pR20_114

private noncomputable def vR20_108 : Nat :=
  sevenBlock! R 10765 65 2 0 108 6 vR20_114

private theorem pR20_108 :
    Dense.pack ((R.drop 108).take 6) 10765 65 2 0 vR20_114 = vR20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_108 : Dense.pack (R.drop 108) 10765 65 2 0 0 = vR20_108 :=
  Dense.suffix (start := 108) (count := 6) qR20_114 pR20_108

private noncomputable def vR20_102 : Nat :=
  sevenBlock! R 10765 65 2 0 102 6 vR20_108

private theorem pR20_102 :
    Dense.pack ((R.drop 102).take 6) 10765 65 2 0 vR20_108 = vR20_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_102 : Dense.pack (R.drop 102) 10765 65 2 0 0 = vR20_102 :=
  Dense.suffix (start := 102) (count := 6) qR20_108 pR20_102

private noncomputable def vR20_96 : Nat :=
  sevenBlock! R 10765 65 2 0 96 6 vR20_102

private theorem pR20_96 :
    Dense.pack ((R.drop 96).take 6) 10765 65 2 0 vR20_102 = vR20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_96 : Dense.pack (R.drop 96) 10765 65 2 0 0 = vR20_96 :=
  Dense.suffix (start := 96) (count := 6) qR20_102 pR20_96

private noncomputable def vR20_90 : Nat :=
  sevenBlock! R 10765 65 2 0 90 6 vR20_96

private theorem pR20_90 :
    Dense.pack ((R.drop 90).take 6) 10765 65 2 0 vR20_96 = vR20_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_90 : Dense.pack (R.drop 90) 10765 65 2 0 0 = vR20_90 :=
  Dense.suffix (start := 90) (count := 6) qR20_96 pR20_90

private noncomputable def vR20_84 : Nat :=
  sevenBlock! R 10765 65 2 0 84 6 vR20_90

private theorem pR20_84 :
    Dense.pack ((R.drop 84).take 6) 10765 65 2 0 vR20_90 = vR20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_84 : Dense.pack (R.drop 84) 10765 65 2 0 0 = vR20_84 :=
  Dense.suffix (start := 84) (count := 6) qR20_90 pR20_84

private noncomputable def vR20_78 : Nat :=
  sevenBlock! R 10765 65 2 0 78 6 vR20_84

private theorem pR20_78 :
    Dense.pack ((R.drop 78).take 6) 10765 65 2 0 vR20_84 = vR20_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_78 : Dense.pack (R.drop 78) 10765 65 2 0 0 = vR20_78 :=
  Dense.suffix (start := 78) (count := 6) qR20_84 pR20_78

private noncomputable def vR20_72 : Nat :=
  sevenBlock! R 10765 65 2 0 72 6 vR20_78

private theorem pR20_72 :
    Dense.pack ((R.drop 72).take 6) 10765 65 2 0 vR20_78 = vR20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_72 : Dense.pack (R.drop 72) 10765 65 2 0 0 = vR20_72 :=
  Dense.suffix (start := 72) (count := 6) qR20_78 pR20_72

private noncomputable def vR20_66 : Nat :=
  sevenBlock! R 10765 65 2 0 66 6 vR20_72

private theorem pR20_66 :
    Dense.pack ((R.drop 66).take 6) 10765 65 2 0 vR20_72 = vR20_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_66 : Dense.pack (R.drop 66) 10765 65 2 0 0 = vR20_66 :=
  Dense.suffix (start := 66) (count := 6) qR20_72 pR20_66

private noncomputable def vR20_60 : Nat :=
  sevenBlock! R 10765 65 2 0 60 6 vR20_66

private theorem pR20_60 :
    Dense.pack ((R.drop 60).take 6) 10765 65 2 0 vR20_66 = vR20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_60 : Dense.pack (R.drop 60) 10765 65 2 0 0 = vR20_60 :=
  Dense.suffix (start := 60) (count := 6) qR20_66 pR20_60

private noncomputable def vR20_54 : Nat :=
  sevenBlock! R 10765 65 2 0 54 6 vR20_60

private theorem pR20_54 :
    Dense.pack ((R.drop 54).take 6) 10765 65 2 0 vR20_60 = vR20_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_54 : Dense.pack (R.drop 54) 10765 65 2 0 0 = vR20_54 :=
  Dense.suffix (start := 54) (count := 6) qR20_60 pR20_54

private noncomputable def vR20_48 : Nat :=
  sevenBlock! R 10765 65 2 0 48 6 vR20_54

private theorem pR20_48 :
    Dense.pack ((R.drop 48).take 6) 10765 65 2 0 vR20_54 = vR20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_48 : Dense.pack (R.drop 48) 10765 65 2 0 0 = vR20_48 :=
  Dense.suffix (start := 48) (count := 6) qR20_54 pR20_48

private noncomputable def vR20_42 : Nat :=
  sevenBlock! R 10765 65 2 0 42 6 vR20_48

private theorem pR20_42 :
    Dense.pack ((R.drop 42).take 6) 10765 65 2 0 vR20_48 = vR20_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_42 : Dense.pack (R.drop 42) 10765 65 2 0 0 = vR20_42 :=
  Dense.suffix (start := 42) (count := 6) qR20_48 pR20_42

private noncomputable def vR20_36 : Nat :=
  sevenBlock! R 10765 65 2 0 36 6 vR20_42

private theorem pR20_36 :
    Dense.pack ((R.drop 36).take 6) 10765 65 2 0 vR20_42 = vR20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_36 : Dense.pack (R.drop 36) 10765 65 2 0 0 = vR20_36 :=
  Dense.suffix (start := 36) (count := 6) qR20_42 pR20_36

private noncomputable def vR20_30 : Nat :=
  sevenBlock! R 10765 65 2 0 30 6 vR20_36

private theorem pR20_30 :
    Dense.pack ((R.drop 30).take 6) 10765 65 2 0 vR20_36 = vR20_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_30 : Dense.pack (R.drop 30) 10765 65 2 0 0 = vR20_30 :=
  Dense.suffix (start := 30) (count := 6) qR20_36 pR20_30

private noncomputable def vR20_24 : Nat :=
  sevenBlock! R 10765 65 2 0 24 6 vR20_30

private theorem pR20_24 :
    Dense.pack ((R.drop 24).take 6) 10765 65 2 0 vR20_30 = vR20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_24 : Dense.pack (R.drop 24) 10765 65 2 0 0 = vR20_24 :=
  Dense.suffix (start := 24) (count := 6) qR20_30 pR20_24

private noncomputable def vR20_18 : Nat :=
  sevenBlock! R 10765 65 2 0 18 6 vR20_24

private theorem pR20_18 :
    Dense.pack ((R.drop 18).take 6) 10765 65 2 0 vR20_24 = vR20_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_18 : Dense.pack (R.drop 18) 10765 65 2 0 0 = vR20_18 :=
  Dense.suffix (start := 18) (count := 6) qR20_24 pR20_18

private noncomputable def vR20_12 : Nat :=
  sevenBlock! R 10765 65 2 0 12 6 vR20_18

private theorem pR20_12 :
    Dense.pack ((R.drop 12).take 6) 10765 65 2 0 vR20_18 = vR20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_12 : Dense.pack (R.drop 12) 10765 65 2 0 0 = vR20_12 :=
  Dense.suffix (start := 12) (count := 6) qR20_18 pR20_12

private noncomputable def vR20_6 : Nat :=
  sevenBlock! R 10765 65 2 0 6 6 vR20_12

private theorem pR20_6 :
    Dense.pack ((R.drop 6).take 6) 10765 65 2 0 vR20_12 = vR20_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_6 : Dense.pack (R.drop 6) 10765 65 2 0 0 = vR20_6 :=
  Dense.suffix (start := 6) (count := 6) qR20_12 pR20_6

private theorem pR20_0 :
    Dense.pack (R.take 6) 10765 65 2 0 vR20_6 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_0 : Dense.pack R 10765 65 2 0 0 = result20 :=
  Dense.first (count := 6) qR20_6 pR20_0

theorem verifyA20 : Dense.widePack L 10765 65 2 0 0 = Dense.widePack R 10765 65 2 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL20_0,qR20_0]

end Erdos699.Peaks.Eight.Ord0341.P194
