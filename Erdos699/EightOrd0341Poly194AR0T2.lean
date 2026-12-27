module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (0, 2) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL02_192 : Nat :=
  sevenBlock! L 10765 65 0 2 192 3 0

private theorem qL02_192 : Dense.pack (L.drop 192) 10765 65 0 2 0 = vL02_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL02_186 : Nat :=
  sevenBlock! L 10765 65 0 2 186 6 vL02_192

private theorem pL02_186 :
    Dense.pack ((L.drop 186).take 6) 10765 65 0 2 vL02_192 = vL02_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_186 : Dense.pack (L.drop 186) 10765 65 0 2 0 = vL02_186 :=
  Dense.suffix (start := 186) (count := 6) qL02_192 pL02_186

private noncomputable def vL02_180 : Nat :=
  sevenBlock! L 10765 65 0 2 180 6 vL02_186

private theorem pL02_180 :
    Dense.pack ((L.drop 180).take 6) 10765 65 0 2 vL02_186 = vL02_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_180 : Dense.pack (L.drop 180) 10765 65 0 2 0 = vL02_180 :=
  Dense.suffix (start := 180) (count := 6) qL02_186 pL02_180

private noncomputable def vL02_174 : Nat :=
  sevenBlock! L 10765 65 0 2 174 6 vL02_180

private theorem pL02_174 :
    Dense.pack ((L.drop 174).take 6) 10765 65 0 2 vL02_180 = vL02_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_174 : Dense.pack (L.drop 174) 10765 65 0 2 0 = vL02_174 :=
  Dense.suffix (start := 174) (count := 6) qL02_180 pL02_174

private noncomputable def vL02_168 : Nat :=
  sevenBlock! L 10765 65 0 2 168 6 vL02_174

private theorem pL02_168 :
    Dense.pack ((L.drop 168).take 6) 10765 65 0 2 vL02_174 = vL02_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_168 : Dense.pack (L.drop 168) 10765 65 0 2 0 = vL02_168 :=
  Dense.suffix (start := 168) (count := 6) qL02_174 pL02_168

private noncomputable def vL02_162 : Nat :=
  sevenBlock! L 10765 65 0 2 162 6 vL02_168

private theorem pL02_162 :
    Dense.pack ((L.drop 162).take 6) 10765 65 0 2 vL02_168 = vL02_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_162 : Dense.pack (L.drop 162) 10765 65 0 2 0 = vL02_162 :=
  Dense.suffix (start := 162) (count := 6) qL02_168 pL02_162

private noncomputable def vL02_156 : Nat :=
  sevenBlock! L 10765 65 0 2 156 6 vL02_162

private theorem pL02_156 :
    Dense.pack ((L.drop 156).take 6) 10765 65 0 2 vL02_162 = vL02_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_156 : Dense.pack (L.drop 156) 10765 65 0 2 0 = vL02_156 :=
  Dense.suffix (start := 156) (count := 6) qL02_162 pL02_156

private noncomputable def vL02_150 : Nat :=
  sevenBlock! L 10765 65 0 2 150 6 vL02_156

private theorem pL02_150 :
    Dense.pack ((L.drop 150).take 6) 10765 65 0 2 vL02_156 = vL02_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_150 : Dense.pack (L.drop 150) 10765 65 0 2 0 = vL02_150 :=
  Dense.suffix (start := 150) (count := 6) qL02_156 pL02_150

private noncomputable def vL02_144 : Nat :=
  sevenBlock! L 10765 65 0 2 144 6 vL02_150

private theorem pL02_144 :
    Dense.pack ((L.drop 144).take 6) 10765 65 0 2 vL02_150 = vL02_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_144 : Dense.pack (L.drop 144) 10765 65 0 2 0 = vL02_144 :=
  Dense.suffix (start := 144) (count := 6) qL02_150 pL02_144

private noncomputable def vL02_138 : Nat :=
  sevenBlock! L 10765 65 0 2 138 6 vL02_144

private theorem pL02_138 :
    Dense.pack ((L.drop 138).take 6) 10765 65 0 2 vL02_144 = vL02_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_138 : Dense.pack (L.drop 138) 10765 65 0 2 0 = vL02_138 :=
  Dense.suffix (start := 138) (count := 6) qL02_144 pL02_138

private noncomputable def vL02_132 : Nat :=
  sevenBlock! L 10765 65 0 2 132 6 vL02_138

private theorem pL02_132 :
    Dense.pack ((L.drop 132).take 6) 10765 65 0 2 vL02_138 = vL02_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_132 : Dense.pack (L.drop 132) 10765 65 0 2 0 = vL02_132 :=
  Dense.suffix (start := 132) (count := 6) qL02_138 pL02_132

private noncomputable def vL02_126 : Nat :=
  sevenBlock! L 10765 65 0 2 126 6 vL02_132

private theorem pL02_126 :
    Dense.pack ((L.drop 126).take 6) 10765 65 0 2 vL02_132 = vL02_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_126 : Dense.pack (L.drop 126) 10765 65 0 2 0 = vL02_126 :=
  Dense.suffix (start := 126) (count := 6) qL02_132 pL02_126

private noncomputable def vL02_120 : Nat :=
  sevenBlock! L 10765 65 0 2 120 6 vL02_126

private theorem pL02_120 :
    Dense.pack ((L.drop 120).take 6) 10765 65 0 2 vL02_126 = vL02_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_120 : Dense.pack (L.drop 120) 10765 65 0 2 0 = vL02_120 :=
  Dense.suffix (start := 120) (count := 6) qL02_126 pL02_120

private noncomputable def vL02_114 : Nat :=
  sevenBlock! L 10765 65 0 2 114 6 vL02_120

private theorem pL02_114 :
    Dense.pack ((L.drop 114).take 6) 10765 65 0 2 vL02_120 = vL02_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_114 : Dense.pack (L.drop 114) 10765 65 0 2 0 = vL02_114 :=
  Dense.suffix (start := 114) (count := 6) qL02_120 pL02_114

private noncomputable def vL02_108 : Nat :=
  sevenBlock! L 10765 65 0 2 108 6 vL02_114

private theorem pL02_108 :
    Dense.pack ((L.drop 108).take 6) 10765 65 0 2 vL02_114 = vL02_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_108 : Dense.pack (L.drop 108) 10765 65 0 2 0 = vL02_108 :=
  Dense.suffix (start := 108) (count := 6) qL02_114 pL02_108

private noncomputable def vL02_102 : Nat :=
  sevenBlock! L 10765 65 0 2 102 6 vL02_108

private theorem pL02_102 :
    Dense.pack ((L.drop 102).take 6) 10765 65 0 2 vL02_108 = vL02_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_102 : Dense.pack (L.drop 102) 10765 65 0 2 0 = vL02_102 :=
  Dense.suffix (start := 102) (count := 6) qL02_108 pL02_102

private noncomputable def vL02_96 : Nat :=
  sevenBlock! L 10765 65 0 2 96 6 vL02_102

private theorem pL02_96 :
    Dense.pack ((L.drop 96).take 6) 10765 65 0 2 vL02_102 = vL02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_96 : Dense.pack (L.drop 96) 10765 65 0 2 0 = vL02_96 :=
  Dense.suffix (start := 96) (count := 6) qL02_102 pL02_96

private noncomputable def vL02_90 : Nat :=
  sevenBlock! L 10765 65 0 2 90 6 vL02_96

private theorem pL02_90 :
    Dense.pack ((L.drop 90).take 6) 10765 65 0 2 vL02_96 = vL02_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_90 : Dense.pack (L.drop 90) 10765 65 0 2 0 = vL02_90 :=
  Dense.suffix (start := 90) (count := 6) qL02_96 pL02_90

private noncomputable def vL02_84 : Nat :=
  sevenBlock! L 10765 65 0 2 84 6 vL02_90

private theorem pL02_84 :
    Dense.pack ((L.drop 84).take 6) 10765 65 0 2 vL02_90 = vL02_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_84 : Dense.pack (L.drop 84) 10765 65 0 2 0 = vL02_84 :=
  Dense.suffix (start := 84) (count := 6) qL02_90 pL02_84

private noncomputable def vL02_78 : Nat :=
  sevenBlock! L 10765 65 0 2 78 6 vL02_84

private theorem pL02_78 :
    Dense.pack ((L.drop 78).take 6) 10765 65 0 2 vL02_84 = vL02_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_78 : Dense.pack (L.drop 78) 10765 65 0 2 0 = vL02_78 :=
  Dense.suffix (start := 78) (count := 6) qL02_84 pL02_78

private noncomputable def vL02_72 : Nat :=
  sevenBlock! L 10765 65 0 2 72 6 vL02_78

private theorem pL02_72 :
    Dense.pack ((L.drop 72).take 6) 10765 65 0 2 vL02_78 = vL02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_72 : Dense.pack (L.drop 72) 10765 65 0 2 0 = vL02_72 :=
  Dense.suffix (start := 72) (count := 6) qL02_78 pL02_72

private noncomputable def vL02_66 : Nat :=
  sevenBlock! L 10765 65 0 2 66 6 vL02_72

private theorem pL02_66 :
    Dense.pack ((L.drop 66).take 6) 10765 65 0 2 vL02_72 = vL02_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_66 : Dense.pack (L.drop 66) 10765 65 0 2 0 = vL02_66 :=
  Dense.suffix (start := 66) (count := 6) qL02_72 pL02_66

private noncomputable def vL02_60 : Nat :=
  sevenBlock! L 10765 65 0 2 60 6 vL02_66

private theorem pL02_60 :
    Dense.pack ((L.drop 60).take 6) 10765 65 0 2 vL02_66 = vL02_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_60 : Dense.pack (L.drop 60) 10765 65 0 2 0 = vL02_60 :=
  Dense.suffix (start := 60) (count := 6) qL02_66 pL02_60

private noncomputable def vL02_54 : Nat :=
  sevenBlock! L 10765 65 0 2 54 6 vL02_60

private theorem pL02_54 :
    Dense.pack ((L.drop 54).take 6) 10765 65 0 2 vL02_60 = vL02_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_54 : Dense.pack (L.drop 54) 10765 65 0 2 0 = vL02_54 :=
  Dense.suffix (start := 54) (count := 6) qL02_60 pL02_54

private noncomputable def vL02_48 : Nat :=
  sevenBlock! L 10765 65 0 2 48 6 vL02_54

private theorem pL02_48 :
    Dense.pack ((L.drop 48).take 6) 10765 65 0 2 vL02_54 = vL02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_48 : Dense.pack (L.drop 48) 10765 65 0 2 0 = vL02_48 :=
  Dense.suffix (start := 48) (count := 6) qL02_54 pL02_48

private noncomputable def vL02_42 : Nat :=
  sevenBlock! L 10765 65 0 2 42 6 vL02_48

private theorem pL02_42 :
    Dense.pack ((L.drop 42).take 6) 10765 65 0 2 vL02_48 = vL02_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_42 : Dense.pack (L.drop 42) 10765 65 0 2 0 = vL02_42 :=
  Dense.suffix (start := 42) (count := 6) qL02_48 pL02_42

private noncomputable def vL02_36 : Nat :=
  sevenBlock! L 10765 65 0 2 36 6 vL02_42

private theorem pL02_36 :
    Dense.pack ((L.drop 36).take 6) 10765 65 0 2 vL02_42 = vL02_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_36 : Dense.pack (L.drop 36) 10765 65 0 2 0 = vL02_36 :=
  Dense.suffix (start := 36) (count := 6) qL02_42 pL02_36

private noncomputable def vL02_30 : Nat :=
  sevenBlock! L 10765 65 0 2 30 6 vL02_36

private theorem pL02_30 :
    Dense.pack ((L.drop 30).take 6) 10765 65 0 2 vL02_36 = vL02_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_30 : Dense.pack (L.drop 30) 10765 65 0 2 0 = vL02_30 :=
  Dense.suffix (start := 30) (count := 6) qL02_36 pL02_30

private noncomputable def vL02_24 : Nat :=
  sevenBlock! L 10765 65 0 2 24 6 vL02_30

private theorem pL02_24 :
    Dense.pack ((L.drop 24).take 6) 10765 65 0 2 vL02_30 = vL02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_24 : Dense.pack (L.drop 24) 10765 65 0 2 0 = vL02_24 :=
  Dense.suffix (start := 24) (count := 6) qL02_30 pL02_24

private noncomputable def vL02_18 : Nat :=
  sevenBlock! L 10765 65 0 2 18 6 vL02_24

private theorem pL02_18 :
    Dense.pack ((L.drop 18).take 6) 10765 65 0 2 vL02_24 = vL02_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_18 : Dense.pack (L.drop 18) 10765 65 0 2 0 = vL02_18 :=
  Dense.suffix (start := 18) (count := 6) qL02_24 pL02_18

private noncomputable def vL02_12 : Nat :=
  sevenBlock! L 10765 65 0 2 12 6 vL02_18

private theorem pL02_12 :
    Dense.pack ((L.drop 12).take 6) 10765 65 0 2 vL02_18 = vL02_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_12 : Dense.pack (L.drop 12) 10765 65 0 2 0 = vL02_12 :=
  Dense.suffix (start := 12) (count := 6) qL02_18 pL02_12

private noncomputable def vL02_6 : Nat :=
  sevenBlock! L 10765 65 0 2 6 6 vL02_12

private theorem pL02_6 :
    Dense.pack ((L.drop 6).take 6) 10765 65 0 2 vL02_12 = vL02_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_6 : Dense.pack (L.drop 6) 10765 65 0 2 0 = vL02_6 :=
  Dense.suffix (start := 6) (count := 6) qL02_12 pL02_6

private noncomputable def result02 : Nat :=
  sevenBlock! L 10765 65 0 2 0 6 vL02_6

private theorem pL02_0 :
    Dense.pack (L.take 6) 10765 65 0 2 vL02_6 = result02 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_0 : Dense.pack L 10765 65 0 2 0 = result02 :=
  Dense.first (count := 6) qL02_6 pL02_0

private noncomputable def vR02_192 : Nat :=
  sevenBlock! R 10765 65 0 2 192 3 0

private theorem qR02_192 : Dense.pack (R.drop 192) 10765 65 0 2 0 = vR02_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR02_186 : Nat :=
  sevenBlock! R 10765 65 0 2 186 6 vR02_192

private theorem pR02_186 :
    Dense.pack ((R.drop 186).take 6) 10765 65 0 2 vR02_192 = vR02_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_186 : Dense.pack (R.drop 186) 10765 65 0 2 0 = vR02_186 :=
  Dense.suffix (start := 186) (count := 6) qR02_192 pR02_186

private noncomputable def vR02_180 : Nat :=
  sevenBlock! R 10765 65 0 2 180 6 vR02_186

private theorem pR02_180 :
    Dense.pack ((R.drop 180).take 6) 10765 65 0 2 vR02_186 = vR02_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_180 : Dense.pack (R.drop 180) 10765 65 0 2 0 = vR02_180 :=
  Dense.suffix (start := 180) (count := 6) qR02_186 pR02_180

private noncomputable def vR02_174 : Nat :=
  sevenBlock! R 10765 65 0 2 174 6 vR02_180

private theorem pR02_174 :
    Dense.pack ((R.drop 174).take 6) 10765 65 0 2 vR02_180 = vR02_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_174 : Dense.pack (R.drop 174) 10765 65 0 2 0 = vR02_174 :=
  Dense.suffix (start := 174) (count := 6) qR02_180 pR02_174

private noncomputable def vR02_168 : Nat :=
  sevenBlock! R 10765 65 0 2 168 6 vR02_174

private theorem pR02_168 :
    Dense.pack ((R.drop 168).take 6) 10765 65 0 2 vR02_174 = vR02_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_168 : Dense.pack (R.drop 168) 10765 65 0 2 0 = vR02_168 :=
  Dense.suffix (start := 168) (count := 6) qR02_174 pR02_168

private noncomputable def vR02_162 : Nat :=
  sevenBlock! R 10765 65 0 2 162 6 vR02_168

private theorem pR02_162 :
    Dense.pack ((R.drop 162).take 6) 10765 65 0 2 vR02_168 = vR02_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_162 : Dense.pack (R.drop 162) 10765 65 0 2 0 = vR02_162 :=
  Dense.suffix (start := 162) (count := 6) qR02_168 pR02_162

private noncomputable def vR02_156 : Nat :=
  sevenBlock! R 10765 65 0 2 156 6 vR02_162

private theorem pR02_156 :
    Dense.pack ((R.drop 156).take 6) 10765 65 0 2 vR02_162 = vR02_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_156 : Dense.pack (R.drop 156) 10765 65 0 2 0 = vR02_156 :=
  Dense.suffix (start := 156) (count := 6) qR02_162 pR02_156

private noncomputable def vR02_150 : Nat :=
  sevenBlock! R 10765 65 0 2 150 6 vR02_156

private theorem pR02_150 :
    Dense.pack ((R.drop 150).take 6) 10765 65 0 2 vR02_156 = vR02_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_150 : Dense.pack (R.drop 150) 10765 65 0 2 0 = vR02_150 :=
  Dense.suffix (start := 150) (count := 6) qR02_156 pR02_150

private noncomputable def vR02_144 : Nat :=
  sevenBlock! R 10765 65 0 2 144 6 vR02_150

private theorem pR02_144 :
    Dense.pack ((R.drop 144).take 6) 10765 65 0 2 vR02_150 = vR02_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_144 : Dense.pack (R.drop 144) 10765 65 0 2 0 = vR02_144 :=
  Dense.suffix (start := 144) (count := 6) qR02_150 pR02_144

private noncomputable def vR02_138 : Nat :=
  sevenBlock! R 10765 65 0 2 138 6 vR02_144

private theorem pR02_138 :
    Dense.pack ((R.drop 138).take 6) 10765 65 0 2 vR02_144 = vR02_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_138 : Dense.pack (R.drop 138) 10765 65 0 2 0 = vR02_138 :=
  Dense.suffix (start := 138) (count := 6) qR02_144 pR02_138

private noncomputable def vR02_132 : Nat :=
  sevenBlock! R 10765 65 0 2 132 6 vR02_138

private theorem pR02_132 :
    Dense.pack ((R.drop 132).take 6) 10765 65 0 2 vR02_138 = vR02_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_132 : Dense.pack (R.drop 132) 10765 65 0 2 0 = vR02_132 :=
  Dense.suffix (start := 132) (count := 6) qR02_138 pR02_132

private noncomputable def vR02_126 : Nat :=
  sevenBlock! R 10765 65 0 2 126 6 vR02_132

private theorem pR02_126 :
    Dense.pack ((R.drop 126).take 6) 10765 65 0 2 vR02_132 = vR02_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_126 : Dense.pack (R.drop 126) 10765 65 0 2 0 = vR02_126 :=
  Dense.suffix (start := 126) (count := 6) qR02_132 pR02_126

private noncomputable def vR02_120 : Nat :=
  sevenBlock! R 10765 65 0 2 120 6 vR02_126

private theorem pR02_120 :
    Dense.pack ((R.drop 120).take 6) 10765 65 0 2 vR02_126 = vR02_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_120 : Dense.pack (R.drop 120) 10765 65 0 2 0 = vR02_120 :=
  Dense.suffix (start := 120) (count := 6) qR02_126 pR02_120

private noncomputable def vR02_114 : Nat :=
  sevenBlock! R 10765 65 0 2 114 6 vR02_120

private theorem pR02_114 :
    Dense.pack ((R.drop 114).take 6) 10765 65 0 2 vR02_120 = vR02_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_114 : Dense.pack (R.drop 114) 10765 65 0 2 0 = vR02_114 :=
  Dense.suffix (start := 114) (count := 6) qR02_120 pR02_114

private noncomputable def vR02_108 : Nat :=
  sevenBlock! R 10765 65 0 2 108 6 vR02_114

private theorem pR02_108 :
    Dense.pack ((R.drop 108).take 6) 10765 65 0 2 vR02_114 = vR02_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_108 : Dense.pack (R.drop 108) 10765 65 0 2 0 = vR02_108 :=
  Dense.suffix (start := 108) (count := 6) qR02_114 pR02_108

private noncomputable def vR02_102 : Nat :=
  sevenBlock! R 10765 65 0 2 102 6 vR02_108

private theorem pR02_102 :
    Dense.pack ((R.drop 102).take 6) 10765 65 0 2 vR02_108 = vR02_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_102 : Dense.pack (R.drop 102) 10765 65 0 2 0 = vR02_102 :=
  Dense.suffix (start := 102) (count := 6) qR02_108 pR02_102

private noncomputable def vR02_96 : Nat :=
  sevenBlock! R 10765 65 0 2 96 6 vR02_102

private theorem pR02_96 :
    Dense.pack ((R.drop 96).take 6) 10765 65 0 2 vR02_102 = vR02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_96 : Dense.pack (R.drop 96) 10765 65 0 2 0 = vR02_96 :=
  Dense.suffix (start := 96) (count := 6) qR02_102 pR02_96

private noncomputable def vR02_90 : Nat :=
  sevenBlock! R 10765 65 0 2 90 6 vR02_96

private theorem pR02_90 :
    Dense.pack ((R.drop 90).take 6) 10765 65 0 2 vR02_96 = vR02_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_90 : Dense.pack (R.drop 90) 10765 65 0 2 0 = vR02_90 :=
  Dense.suffix (start := 90) (count := 6) qR02_96 pR02_90

private noncomputable def vR02_84 : Nat :=
  sevenBlock! R 10765 65 0 2 84 6 vR02_90

private theorem pR02_84 :
    Dense.pack ((R.drop 84).take 6) 10765 65 0 2 vR02_90 = vR02_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_84 : Dense.pack (R.drop 84) 10765 65 0 2 0 = vR02_84 :=
  Dense.suffix (start := 84) (count := 6) qR02_90 pR02_84

private noncomputable def vR02_78 : Nat :=
  sevenBlock! R 10765 65 0 2 78 6 vR02_84

private theorem pR02_78 :
    Dense.pack ((R.drop 78).take 6) 10765 65 0 2 vR02_84 = vR02_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_78 : Dense.pack (R.drop 78) 10765 65 0 2 0 = vR02_78 :=
  Dense.suffix (start := 78) (count := 6) qR02_84 pR02_78

private noncomputable def vR02_72 : Nat :=
  sevenBlock! R 10765 65 0 2 72 6 vR02_78

private theorem pR02_72 :
    Dense.pack ((R.drop 72).take 6) 10765 65 0 2 vR02_78 = vR02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_72 : Dense.pack (R.drop 72) 10765 65 0 2 0 = vR02_72 :=
  Dense.suffix (start := 72) (count := 6) qR02_78 pR02_72

private noncomputable def vR02_66 : Nat :=
  sevenBlock! R 10765 65 0 2 66 6 vR02_72

private theorem pR02_66 :
    Dense.pack ((R.drop 66).take 6) 10765 65 0 2 vR02_72 = vR02_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_66 : Dense.pack (R.drop 66) 10765 65 0 2 0 = vR02_66 :=
  Dense.suffix (start := 66) (count := 6) qR02_72 pR02_66

private noncomputable def vR02_60 : Nat :=
  sevenBlock! R 10765 65 0 2 60 6 vR02_66

private theorem pR02_60 :
    Dense.pack ((R.drop 60).take 6) 10765 65 0 2 vR02_66 = vR02_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_60 : Dense.pack (R.drop 60) 10765 65 0 2 0 = vR02_60 :=
  Dense.suffix (start := 60) (count := 6) qR02_66 pR02_60

private noncomputable def vR02_54 : Nat :=
  sevenBlock! R 10765 65 0 2 54 6 vR02_60

private theorem pR02_54 :
    Dense.pack ((R.drop 54).take 6) 10765 65 0 2 vR02_60 = vR02_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_54 : Dense.pack (R.drop 54) 10765 65 0 2 0 = vR02_54 :=
  Dense.suffix (start := 54) (count := 6) qR02_60 pR02_54

private noncomputable def vR02_48 : Nat :=
  sevenBlock! R 10765 65 0 2 48 6 vR02_54

private theorem pR02_48 :
    Dense.pack ((R.drop 48).take 6) 10765 65 0 2 vR02_54 = vR02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_48 : Dense.pack (R.drop 48) 10765 65 0 2 0 = vR02_48 :=
  Dense.suffix (start := 48) (count := 6) qR02_54 pR02_48

private noncomputable def vR02_42 : Nat :=
  sevenBlock! R 10765 65 0 2 42 6 vR02_48

private theorem pR02_42 :
    Dense.pack ((R.drop 42).take 6) 10765 65 0 2 vR02_48 = vR02_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_42 : Dense.pack (R.drop 42) 10765 65 0 2 0 = vR02_42 :=
  Dense.suffix (start := 42) (count := 6) qR02_48 pR02_42

private noncomputable def vR02_36 : Nat :=
  sevenBlock! R 10765 65 0 2 36 6 vR02_42

private theorem pR02_36 :
    Dense.pack ((R.drop 36).take 6) 10765 65 0 2 vR02_42 = vR02_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_36 : Dense.pack (R.drop 36) 10765 65 0 2 0 = vR02_36 :=
  Dense.suffix (start := 36) (count := 6) qR02_42 pR02_36

private noncomputable def vR02_30 : Nat :=
  sevenBlock! R 10765 65 0 2 30 6 vR02_36

private theorem pR02_30 :
    Dense.pack ((R.drop 30).take 6) 10765 65 0 2 vR02_36 = vR02_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_30 : Dense.pack (R.drop 30) 10765 65 0 2 0 = vR02_30 :=
  Dense.suffix (start := 30) (count := 6) qR02_36 pR02_30

private noncomputable def vR02_24 : Nat :=
  sevenBlock! R 10765 65 0 2 24 6 vR02_30

private theorem pR02_24 :
    Dense.pack ((R.drop 24).take 6) 10765 65 0 2 vR02_30 = vR02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_24 : Dense.pack (R.drop 24) 10765 65 0 2 0 = vR02_24 :=
  Dense.suffix (start := 24) (count := 6) qR02_30 pR02_24

private noncomputable def vR02_18 : Nat :=
  sevenBlock! R 10765 65 0 2 18 6 vR02_24

private theorem pR02_18 :
    Dense.pack ((R.drop 18).take 6) 10765 65 0 2 vR02_24 = vR02_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_18 : Dense.pack (R.drop 18) 10765 65 0 2 0 = vR02_18 :=
  Dense.suffix (start := 18) (count := 6) qR02_24 pR02_18

private noncomputable def vR02_12 : Nat :=
  sevenBlock! R 10765 65 0 2 12 6 vR02_18

private theorem pR02_12 :
    Dense.pack ((R.drop 12).take 6) 10765 65 0 2 vR02_18 = vR02_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_12 : Dense.pack (R.drop 12) 10765 65 0 2 0 = vR02_12 :=
  Dense.suffix (start := 12) (count := 6) qR02_18 pR02_12

private noncomputable def vR02_6 : Nat :=
  sevenBlock! R 10765 65 0 2 6 6 vR02_12

private theorem pR02_6 :
    Dense.pack ((R.drop 6).take 6) 10765 65 0 2 vR02_12 = vR02_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_6 : Dense.pack (R.drop 6) 10765 65 0 2 0 = vR02_6 :=
  Dense.suffix (start := 6) (count := 6) qR02_12 pR02_6

private theorem pR02_0 :
    Dense.pack (R.take 6) 10765 65 0 2 vR02_6 = result02 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_0 : Dense.pack R 10765 65 0 2 0 = result02 :=
  Dense.first (count := 6) qR02_6 pR02_0

theorem verifyA02 : Dense.widePack L 10765 65 0 2 0 = Dense.widePack R 10765 65 0 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL02_0,qR02_0]

end Erdos699.Peaks.Eight.Ord0341.P194
