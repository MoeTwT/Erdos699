module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (1, 1) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL11_192 : Nat :=
  sevenBlock! L 10765 63 1 1 192 3 0

private theorem qL11_192 : Dense.pack (L.drop 192) 10765 63 1 1 0 = vL11_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL11_186 : Nat :=
  sevenBlock! L 10765 63 1 1 186 6 vL11_192

private theorem pL11_186 :
    Dense.pack ((L.drop 186).take 6) 10765 63 1 1 vL11_192 = vL11_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_186 : Dense.pack (L.drop 186) 10765 63 1 1 0 = vL11_186 :=
  Dense.suffix (start := 186) (count := 6) qL11_192 pL11_186

private noncomputable def vL11_180 : Nat :=
  sevenBlock! L 10765 63 1 1 180 6 vL11_186

private theorem pL11_180 :
    Dense.pack ((L.drop 180).take 6) 10765 63 1 1 vL11_186 = vL11_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_180 : Dense.pack (L.drop 180) 10765 63 1 1 0 = vL11_180 :=
  Dense.suffix (start := 180) (count := 6) qL11_186 pL11_180

private noncomputable def vL11_174 : Nat :=
  sevenBlock! L 10765 63 1 1 174 6 vL11_180

private theorem pL11_174 :
    Dense.pack ((L.drop 174).take 6) 10765 63 1 1 vL11_180 = vL11_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_174 : Dense.pack (L.drop 174) 10765 63 1 1 0 = vL11_174 :=
  Dense.suffix (start := 174) (count := 6) qL11_180 pL11_174

private noncomputable def vL11_168 : Nat :=
  sevenBlock! L 10765 63 1 1 168 6 vL11_174

private theorem pL11_168 :
    Dense.pack ((L.drop 168).take 6) 10765 63 1 1 vL11_174 = vL11_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_168 : Dense.pack (L.drop 168) 10765 63 1 1 0 = vL11_168 :=
  Dense.suffix (start := 168) (count := 6) qL11_174 pL11_168

private noncomputable def vL11_162 : Nat :=
  sevenBlock! L 10765 63 1 1 162 6 vL11_168

private theorem pL11_162 :
    Dense.pack ((L.drop 162).take 6) 10765 63 1 1 vL11_168 = vL11_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_162 : Dense.pack (L.drop 162) 10765 63 1 1 0 = vL11_162 :=
  Dense.suffix (start := 162) (count := 6) qL11_168 pL11_162

private noncomputable def vL11_156 : Nat :=
  sevenBlock! L 10765 63 1 1 156 6 vL11_162

private theorem pL11_156 :
    Dense.pack ((L.drop 156).take 6) 10765 63 1 1 vL11_162 = vL11_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_156 : Dense.pack (L.drop 156) 10765 63 1 1 0 = vL11_156 :=
  Dense.suffix (start := 156) (count := 6) qL11_162 pL11_156

private noncomputable def vL11_150 : Nat :=
  sevenBlock! L 10765 63 1 1 150 6 vL11_156

private theorem pL11_150 :
    Dense.pack ((L.drop 150).take 6) 10765 63 1 1 vL11_156 = vL11_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_150 : Dense.pack (L.drop 150) 10765 63 1 1 0 = vL11_150 :=
  Dense.suffix (start := 150) (count := 6) qL11_156 pL11_150

private noncomputable def vL11_144 : Nat :=
  sevenBlock! L 10765 63 1 1 144 6 vL11_150

private theorem pL11_144 :
    Dense.pack ((L.drop 144).take 6) 10765 63 1 1 vL11_150 = vL11_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_144 : Dense.pack (L.drop 144) 10765 63 1 1 0 = vL11_144 :=
  Dense.suffix (start := 144) (count := 6) qL11_150 pL11_144

private noncomputable def vL11_138 : Nat :=
  sevenBlock! L 10765 63 1 1 138 6 vL11_144

private theorem pL11_138 :
    Dense.pack ((L.drop 138).take 6) 10765 63 1 1 vL11_144 = vL11_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_138 : Dense.pack (L.drop 138) 10765 63 1 1 0 = vL11_138 :=
  Dense.suffix (start := 138) (count := 6) qL11_144 pL11_138

private noncomputable def vL11_132 : Nat :=
  sevenBlock! L 10765 63 1 1 132 6 vL11_138

private theorem pL11_132 :
    Dense.pack ((L.drop 132).take 6) 10765 63 1 1 vL11_138 = vL11_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_132 : Dense.pack (L.drop 132) 10765 63 1 1 0 = vL11_132 :=
  Dense.suffix (start := 132) (count := 6) qL11_138 pL11_132

private noncomputable def vL11_126 : Nat :=
  sevenBlock! L 10765 63 1 1 126 6 vL11_132

private theorem pL11_126 :
    Dense.pack ((L.drop 126).take 6) 10765 63 1 1 vL11_132 = vL11_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_126 : Dense.pack (L.drop 126) 10765 63 1 1 0 = vL11_126 :=
  Dense.suffix (start := 126) (count := 6) qL11_132 pL11_126

private noncomputable def vL11_120 : Nat :=
  sevenBlock! L 10765 63 1 1 120 6 vL11_126

private theorem pL11_120 :
    Dense.pack ((L.drop 120).take 6) 10765 63 1 1 vL11_126 = vL11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_120 : Dense.pack (L.drop 120) 10765 63 1 1 0 = vL11_120 :=
  Dense.suffix (start := 120) (count := 6) qL11_126 pL11_120

private noncomputable def vL11_114 : Nat :=
  sevenBlock! L 10765 63 1 1 114 6 vL11_120

private theorem pL11_114 :
    Dense.pack ((L.drop 114).take 6) 10765 63 1 1 vL11_120 = vL11_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_114 : Dense.pack (L.drop 114) 10765 63 1 1 0 = vL11_114 :=
  Dense.suffix (start := 114) (count := 6) qL11_120 pL11_114

private noncomputable def vL11_108 : Nat :=
  sevenBlock! L 10765 63 1 1 108 6 vL11_114

private theorem pL11_108 :
    Dense.pack ((L.drop 108).take 6) 10765 63 1 1 vL11_114 = vL11_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_108 : Dense.pack (L.drop 108) 10765 63 1 1 0 = vL11_108 :=
  Dense.suffix (start := 108) (count := 6) qL11_114 pL11_108

private noncomputable def vL11_102 : Nat :=
  sevenBlock! L 10765 63 1 1 102 6 vL11_108

private theorem pL11_102 :
    Dense.pack ((L.drop 102).take 6) 10765 63 1 1 vL11_108 = vL11_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_102 : Dense.pack (L.drop 102) 10765 63 1 1 0 = vL11_102 :=
  Dense.suffix (start := 102) (count := 6) qL11_108 pL11_102

private noncomputable def vL11_96 : Nat :=
  sevenBlock! L 10765 63 1 1 96 6 vL11_102

private theorem pL11_96 :
    Dense.pack ((L.drop 96).take 6) 10765 63 1 1 vL11_102 = vL11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_96 : Dense.pack (L.drop 96) 10765 63 1 1 0 = vL11_96 :=
  Dense.suffix (start := 96) (count := 6) qL11_102 pL11_96

private noncomputable def vL11_90 : Nat :=
  sevenBlock! L 10765 63 1 1 90 6 vL11_96

private theorem pL11_90 :
    Dense.pack ((L.drop 90).take 6) 10765 63 1 1 vL11_96 = vL11_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_90 : Dense.pack (L.drop 90) 10765 63 1 1 0 = vL11_90 :=
  Dense.suffix (start := 90) (count := 6) qL11_96 pL11_90

private noncomputable def vL11_84 : Nat :=
  sevenBlock! L 10765 63 1 1 84 6 vL11_90

private theorem pL11_84 :
    Dense.pack ((L.drop 84).take 6) 10765 63 1 1 vL11_90 = vL11_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_84 : Dense.pack (L.drop 84) 10765 63 1 1 0 = vL11_84 :=
  Dense.suffix (start := 84) (count := 6) qL11_90 pL11_84

private noncomputable def vL11_78 : Nat :=
  sevenBlock! L 10765 63 1 1 78 6 vL11_84

private theorem pL11_78 :
    Dense.pack ((L.drop 78).take 6) 10765 63 1 1 vL11_84 = vL11_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_78 : Dense.pack (L.drop 78) 10765 63 1 1 0 = vL11_78 :=
  Dense.suffix (start := 78) (count := 6) qL11_84 pL11_78

private noncomputable def vL11_72 : Nat :=
  sevenBlock! L 10765 63 1 1 72 6 vL11_78

private theorem pL11_72 :
    Dense.pack ((L.drop 72).take 6) 10765 63 1 1 vL11_78 = vL11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_72 : Dense.pack (L.drop 72) 10765 63 1 1 0 = vL11_72 :=
  Dense.suffix (start := 72) (count := 6) qL11_78 pL11_72

private noncomputable def vL11_66 : Nat :=
  sevenBlock! L 10765 63 1 1 66 6 vL11_72

private theorem pL11_66 :
    Dense.pack ((L.drop 66).take 6) 10765 63 1 1 vL11_72 = vL11_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_66 : Dense.pack (L.drop 66) 10765 63 1 1 0 = vL11_66 :=
  Dense.suffix (start := 66) (count := 6) qL11_72 pL11_66

private noncomputable def vL11_60 : Nat :=
  sevenBlock! L 10765 63 1 1 60 6 vL11_66

private theorem pL11_60 :
    Dense.pack ((L.drop 60).take 6) 10765 63 1 1 vL11_66 = vL11_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_60 : Dense.pack (L.drop 60) 10765 63 1 1 0 = vL11_60 :=
  Dense.suffix (start := 60) (count := 6) qL11_66 pL11_60

private noncomputable def vL11_54 : Nat :=
  sevenBlock! L 10765 63 1 1 54 6 vL11_60

private theorem pL11_54 :
    Dense.pack ((L.drop 54).take 6) 10765 63 1 1 vL11_60 = vL11_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_54 : Dense.pack (L.drop 54) 10765 63 1 1 0 = vL11_54 :=
  Dense.suffix (start := 54) (count := 6) qL11_60 pL11_54

private noncomputable def vL11_48 : Nat :=
  sevenBlock! L 10765 63 1 1 48 6 vL11_54

private theorem pL11_48 :
    Dense.pack ((L.drop 48).take 6) 10765 63 1 1 vL11_54 = vL11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_48 : Dense.pack (L.drop 48) 10765 63 1 1 0 = vL11_48 :=
  Dense.suffix (start := 48) (count := 6) qL11_54 pL11_48

private noncomputable def vL11_42 : Nat :=
  sevenBlock! L 10765 63 1 1 42 6 vL11_48

private theorem pL11_42 :
    Dense.pack ((L.drop 42).take 6) 10765 63 1 1 vL11_48 = vL11_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_42 : Dense.pack (L.drop 42) 10765 63 1 1 0 = vL11_42 :=
  Dense.suffix (start := 42) (count := 6) qL11_48 pL11_42

private noncomputable def vL11_36 : Nat :=
  sevenBlock! L 10765 63 1 1 36 6 vL11_42

private theorem pL11_36 :
    Dense.pack ((L.drop 36).take 6) 10765 63 1 1 vL11_42 = vL11_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_36 : Dense.pack (L.drop 36) 10765 63 1 1 0 = vL11_36 :=
  Dense.suffix (start := 36) (count := 6) qL11_42 pL11_36

private noncomputable def vL11_30 : Nat :=
  sevenBlock! L 10765 63 1 1 30 6 vL11_36

private theorem pL11_30 :
    Dense.pack ((L.drop 30).take 6) 10765 63 1 1 vL11_36 = vL11_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_30 : Dense.pack (L.drop 30) 10765 63 1 1 0 = vL11_30 :=
  Dense.suffix (start := 30) (count := 6) qL11_36 pL11_30

private noncomputable def vL11_24 : Nat :=
  sevenBlock! L 10765 63 1 1 24 6 vL11_30

private theorem pL11_24 :
    Dense.pack ((L.drop 24).take 6) 10765 63 1 1 vL11_30 = vL11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_24 : Dense.pack (L.drop 24) 10765 63 1 1 0 = vL11_24 :=
  Dense.suffix (start := 24) (count := 6) qL11_30 pL11_24

private noncomputable def vL11_18 : Nat :=
  sevenBlock! L 10765 63 1 1 18 6 vL11_24

private theorem pL11_18 :
    Dense.pack ((L.drop 18).take 6) 10765 63 1 1 vL11_24 = vL11_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_18 : Dense.pack (L.drop 18) 10765 63 1 1 0 = vL11_18 :=
  Dense.suffix (start := 18) (count := 6) qL11_24 pL11_18

private noncomputable def vL11_12 : Nat :=
  sevenBlock! L 10765 63 1 1 12 6 vL11_18

private theorem pL11_12 :
    Dense.pack ((L.drop 12).take 6) 10765 63 1 1 vL11_18 = vL11_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_12 : Dense.pack (L.drop 12) 10765 63 1 1 0 = vL11_12 :=
  Dense.suffix (start := 12) (count := 6) qL11_18 pL11_12

private noncomputable def vL11_6 : Nat :=
  sevenBlock! L 10765 63 1 1 6 6 vL11_12

private theorem pL11_6 :
    Dense.pack ((L.drop 6).take 6) 10765 63 1 1 vL11_12 = vL11_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_6 : Dense.pack (L.drop 6) 10765 63 1 1 0 = vL11_6 :=
  Dense.suffix (start := 6) (count := 6) qL11_12 pL11_6

private noncomputable def result11 : Nat :=
  sevenBlock! L 10765 63 1 1 0 6 vL11_6

private theorem pL11_0 :
    Dense.pack (L.take 6) 10765 63 1 1 vL11_6 = result11 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_0 : Dense.pack L 10765 63 1 1 0 = result11 :=
  Dense.first (count := 6) qL11_6 pL11_0

private noncomputable def vR11_192 : Nat :=
  sevenBlock! R 10765 63 1 1 192 3 0

private theorem qR11_192 : Dense.pack (R.drop 192) 10765 63 1 1 0 = vR11_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR11_186 : Nat :=
  sevenBlock! R 10765 63 1 1 186 6 vR11_192

private theorem pR11_186 :
    Dense.pack ((R.drop 186).take 6) 10765 63 1 1 vR11_192 = vR11_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_186 : Dense.pack (R.drop 186) 10765 63 1 1 0 = vR11_186 :=
  Dense.suffix (start := 186) (count := 6) qR11_192 pR11_186

private noncomputable def vR11_180 : Nat :=
  sevenBlock! R 10765 63 1 1 180 6 vR11_186

private theorem pR11_180 :
    Dense.pack ((R.drop 180).take 6) 10765 63 1 1 vR11_186 = vR11_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_180 : Dense.pack (R.drop 180) 10765 63 1 1 0 = vR11_180 :=
  Dense.suffix (start := 180) (count := 6) qR11_186 pR11_180

private noncomputable def vR11_174 : Nat :=
  sevenBlock! R 10765 63 1 1 174 6 vR11_180

private theorem pR11_174 :
    Dense.pack ((R.drop 174).take 6) 10765 63 1 1 vR11_180 = vR11_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_174 : Dense.pack (R.drop 174) 10765 63 1 1 0 = vR11_174 :=
  Dense.suffix (start := 174) (count := 6) qR11_180 pR11_174

private noncomputable def vR11_168 : Nat :=
  sevenBlock! R 10765 63 1 1 168 6 vR11_174

private theorem pR11_168 :
    Dense.pack ((R.drop 168).take 6) 10765 63 1 1 vR11_174 = vR11_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_168 : Dense.pack (R.drop 168) 10765 63 1 1 0 = vR11_168 :=
  Dense.suffix (start := 168) (count := 6) qR11_174 pR11_168

private noncomputable def vR11_162 : Nat :=
  sevenBlock! R 10765 63 1 1 162 6 vR11_168

private theorem pR11_162 :
    Dense.pack ((R.drop 162).take 6) 10765 63 1 1 vR11_168 = vR11_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_162 : Dense.pack (R.drop 162) 10765 63 1 1 0 = vR11_162 :=
  Dense.suffix (start := 162) (count := 6) qR11_168 pR11_162

private noncomputable def vR11_156 : Nat :=
  sevenBlock! R 10765 63 1 1 156 6 vR11_162

private theorem pR11_156 :
    Dense.pack ((R.drop 156).take 6) 10765 63 1 1 vR11_162 = vR11_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_156 : Dense.pack (R.drop 156) 10765 63 1 1 0 = vR11_156 :=
  Dense.suffix (start := 156) (count := 6) qR11_162 pR11_156

private noncomputable def vR11_150 : Nat :=
  sevenBlock! R 10765 63 1 1 150 6 vR11_156

private theorem pR11_150 :
    Dense.pack ((R.drop 150).take 6) 10765 63 1 1 vR11_156 = vR11_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_150 : Dense.pack (R.drop 150) 10765 63 1 1 0 = vR11_150 :=
  Dense.suffix (start := 150) (count := 6) qR11_156 pR11_150

private noncomputable def vR11_144 : Nat :=
  sevenBlock! R 10765 63 1 1 144 6 vR11_150

private theorem pR11_144 :
    Dense.pack ((R.drop 144).take 6) 10765 63 1 1 vR11_150 = vR11_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_144 : Dense.pack (R.drop 144) 10765 63 1 1 0 = vR11_144 :=
  Dense.suffix (start := 144) (count := 6) qR11_150 pR11_144

private noncomputable def vR11_138 : Nat :=
  sevenBlock! R 10765 63 1 1 138 6 vR11_144

private theorem pR11_138 :
    Dense.pack ((R.drop 138).take 6) 10765 63 1 1 vR11_144 = vR11_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_138 : Dense.pack (R.drop 138) 10765 63 1 1 0 = vR11_138 :=
  Dense.suffix (start := 138) (count := 6) qR11_144 pR11_138

private noncomputable def vR11_132 : Nat :=
  sevenBlock! R 10765 63 1 1 132 6 vR11_138

private theorem pR11_132 :
    Dense.pack ((R.drop 132).take 6) 10765 63 1 1 vR11_138 = vR11_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_132 : Dense.pack (R.drop 132) 10765 63 1 1 0 = vR11_132 :=
  Dense.suffix (start := 132) (count := 6) qR11_138 pR11_132

private noncomputable def vR11_126 : Nat :=
  sevenBlock! R 10765 63 1 1 126 6 vR11_132

private theorem pR11_126 :
    Dense.pack ((R.drop 126).take 6) 10765 63 1 1 vR11_132 = vR11_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_126 : Dense.pack (R.drop 126) 10765 63 1 1 0 = vR11_126 :=
  Dense.suffix (start := 126) (count := 6) qR11_132 pR11_126

private noncomputable def vR11_120 : Nat :=
  sevenBlock! R 10765 63 1 1 120 6 vR11_126

private theorem pR11_120 :
    Dense.pack ((R.drop 120).take 6) 10765 63 1 1 vR11_126 = vR11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_120 : Dense.pack (R.drop 120) 10765 63 1 1 0 = vR11_120 :=
  Dense.suffix (start := 120) (count := 6) qR11_126 pR11_120

private noncomputable def vR11_114 : Nat :=
  sevenBlock! R 10765 63 1 1 114 6 vR11_120

private theorem pR11_114 :
    Dense.pack ((R.drop 114).take 6) 10765 63 1 1 vR11_120 = vR11_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_114 : Dense.pack (R.drop 114) 10765 63 1 1 0 = vR11_114 :=
  Dense.suffix (start := 114) (count := 6) qR11_120 pR11_114

private noncomputable def vR11_108 : Nat :=
  sevenBlock! R 10765 63 1 1 108 6 vR11_114

private theorem pR11_108 :
    Dense.pack ((R.drop 108).take 6) 10765 63 1 1 vR11_114 = vR11_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_108 : Dense.pack (R.drop 108) 10765 63 1 1 0 = vR11_108 :=
  Dense.suffix (start := 108) (count := 6) qR11_114 pR11_108

private noncomputable def vR11_102 : Nat :=
  sevenBlock! R 10765 63 1 1 102 6 vR11_108

private theorem pR11_102 :
    Dense.pack ((R.drop 102).take 6) 10765 63 1 1 vR11_108 = vR11_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_102 : Dense.pack (R.drop 102) 10765 63 1 1 0 = vR11_102 :=
  Dense.suffix (start := 102) (count := 6) qR11_108 pR11_102

private noncomputable def vR11_96 : Nat :=
  sevenBlock! R 10765 63 1 1 96 6 vR11_102

private theorem pR11_96 :
    Dense.pack ((R.drop 96).take 6) 10765 63 1 1 vR11_102 = vR11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_96 : Dense.pack (R.drop 96) 10765 63 1 1 0 = vR11_96 :=
  Dense.suffix (start := 96) (count := 6) qR11_102 pR11_96

private noncomputable def vR11_90 : Nat :=
  sevenBlock! R 10765 63 1 1 90 6 vR11_96

private theorem pR11_90 :
    Dense.pack ((R.drop 90).take 6) 10765 63 1 1 vR11_96 = vR11_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_90 : Dense.pack (R.drop 90) 10765 63 1 1 0 = vR11_90 :=
  Dense.suffix (start := 90) (count := 6) qR11_96 pR11_90

private noncomputable def vR11_84 : Nat :=
  sevenBlock! R 10765 63 1 1 84 6 vR11_90

private theorem pR11_84 :
    Dense.pack ((R.drop 84).take 6) 10765 63 1 1 vR11_90 = vR11_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_84 : Dense.pack (R.drop 84) 10765 63 1 1 0 = vR11_84 :=
  Dense.suffix (start := 84) (count := 6) qR11_90 pR11_84

private noncomputable def vR11_78 : Nat :=
  sevenBlock! R 10765 63 1 1 78 6 vR11_84

private theorem pR11_78 :
    Dense.pack ((R.drop 78).take 6) 10765 63 1 1 vR11_84 = vR11_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_78 : Dense.pack (R.drop 78) 10765 63 1 1 0 = vR11_78 :=
  Dense.suffix (start := 78) (count := 6) qR11_84 pR11_78

private noncomputable def vR11_72 : Nat :=
  sevenBlock! R 10765 63 1 1 72 6 vR11_78

private theorem pR11_72 :
    Dense.pack ((R.drop 72).take 6) 10765 63 1 1 vR11_78 = vR11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_72 : Dense.pack (R.drop 72) 10765 63 1 1 0 = vR11_72 :=
  Dense.suffix (start := 72) (count := 6) qR11_78 pR11_72

private noncomputable def vR11_66 : Nat :=
  sevenBlock! R 10765 63 1 1 66 6 vR11_72

private theorem pR11_66 :
    Dense.pack ((R.drop 66).take 6) 10765 63 1 1 vR11_72 = vR11_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_66 : Dense.pack (R.drop 66) 10765 63 1 1 0 = vR11_66 :=
  Dense.suffix (start := 66) (count := 6) qR11_72 pR11_66

private noncomputable def vR11_60 : Nat :=
  sevenBlock! R 10765 63 1 1 60 6 vR11_66

private theorem pR11_60 :
    Dense.pack ((R.drop 60).take 6) 10765 63 1 1 vR11_66 = vR11_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_60 : Dense.pack (R.drop 60) 10765 63 1 1 0 = vR11_60 :=
  Dense.suffix (start := 60) (count := 6) qR11_66 pR11_60

private noncomputable def vR11_54 : Nat :=
  sevenBlock! R 10765 63 1 1 54 6 vR11_60

private theorem pR11_54 :
    Dense.pack ((R.drop 54).take 6) 10765 63 1 1 vR11_60 = vR11_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_54 : Dense.pack (R.drop 54) 10765 63 1 1 0 = vR11_54 :=
  Dense.suffix (start := 54) (count := 6) qR11_60 pR11_54

private noncomputable def vR11_48 : Nat :=
  sevenBlock! R 10765 63 1 1 48 6 vR11_54

private theorem pR11_48 :
    Dense.pack ((R.drop 48).take 6) 10765 63 1 1 vR11_54 = vR11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_48 : Dense.pack (R.drop 48) 10765 63 1 1 0 = vR11_48 :=
  Dense.suffix (start := 48) (count := 6) qR11_54 pR11_48

private noncomputable def vR11_42 : Nat :=
  sevenBlock! R 10765 63 1 1 42 6 vR11_48

private theorem pR11_42 :
    Dense.pack ((R.drop 42).take 6) 10765 63 1 1 vR11_48 = vR11_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_42 : Dense.pack (R.drop 42) 10765 63 1 1 0 = vR11_42 :=
  Dense.suffix (start := 42) (count := 6) qR11_48 pR11_42

private noncomputable def vR11_36 : Nat :=
  sevenBlock! R 10765 63 1 1 36 6 vR11_42

private theorem pR11_36 :
    Dense.pack ((R.drop 36).take 6) 10765 63 1 1 vR11_42 = vR11_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_36 : Dense.pack (R.drop 36) 10765 63 1 1 0 = vR11_36 :=
  Dense.suffix (start := 36) (count := 6) qR11_42 pR11_36

private noncomputable def vR11_30 : Nat :=
  sevenBlock! R 10765 63 1 1 30 6 vR11_36

private theorem pR11_30 :
    Dense.pack ((R.drop 30).take 6) 10765 63 1 1 vR11_36 = vR11_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_30 : Dense.pack (R.drop 30) 10765 63 1 1 0 = vR11_30 :=
  Dense.suffix (start := 30) (count := 6) qR11_36 pR11_30

private noncomputable def vR11_24 : Nat :=
  sevenBlock! R 10765 63 1 1 24 6 vR11_30

private theorem pR11_24 :
    Dense.pack ((R.drop 24).take 6) 10765 63 1 1 vR11_30 = vR11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_24 : Dense.pack (R.drop 24) 10765 63 1 1 0 = vR11_24 :=
  Dense.suffix (start := 24) (count := 6) qR11_30 pR11_24

private noncomputable def vR11_18 : Nat :=
  sevenBlock! R 10765 63 1 1 18 6 vR11_24

private theorem pR11_18 :
    Dense.pack ((R.drop 18).take 6) 10765 63 1 1 vR11_24 = vR11_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_18 : Dense.pack (R.drop 18) 10765 63 1 1 0 = vR11_18 :=
  Dense.suffix (start := 18) (count := 6) qR11_24 pR11_18

private noncomputable def vR11_12 : Nat :=
  sevenBlock! R 10765 63 1 1 12 6 vR11_18

private theorem pR11_12 :
    Dense.pack ((R.drop 12).take 6) 10765 63 1 1 vR11_18 = vR11_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_12 : Dense.pack (R.drop 12) 10765 63 1 1 0 = vR11_12 :=
  Dense.suffix (start := 12) (count := 6) qR11_18 pR11_12

private noncomputable def vR11_6 : Nat :=
  sevenBlock! R 10765 63 1 1 6 6 vR11_12

private theorem pR11_6 :
    Dense.pack ((R.drop 6).take 6) 10765 63 1 1 vR11_12 = vR11_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_6 : Dense.pack (R.drop 6) 10765 63 1 1 0 = vR11_6 :=
  Dense.suffix (start := 6) (count := 6) qR11_12 pR11_6

private theorem pR11_0 :
    Dense.pack (R.take 6) 10765 63 1 1 vR11_6 = result11 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_0 : Dense.pack R 10765 63 1 1 0 = result11 :=
  Dense.first (count := 6) qR11_6 pR11_0

theorem verifyA11 : Dense.widePack L 10765 63 1 1 0 = Dense.widePack R 10765 63 1 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL11_0,qR11_0]

end Erdos699.Peaks.Eight.Ord0341.P194
