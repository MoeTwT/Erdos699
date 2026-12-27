module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (2, 0) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP20_192 : Nat :=
  sevenBlock! P 10765 65 2 0 192 3 0

private theorem qP20_192 : Dense.pack (P.drop 192) 10765 65 2 0 0 = vP20_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP20_186 : Nat :=
  sevenBlock! P 10765 65 2 0 186 6 vP20_192

private theorem pP20_186 :
    Dense.pack ((P.drop 186).take 6) 10765 65 2 0 vP20_192 = vP20_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_186 : Dense.pack (P.drop 186) 10765 65 2 0 0 = vP20_186 :=
  Dense.suffix (start := 186) (count := 6) qP20_192 pP20_186

private noncomputable def vP20_180 : Nat :=
  sevenBlock! P 10765 65 2 0 180 6 vP20_186

private theorem pP20_180 :
    Dense.pack ((P.drop 180).take 6) 10765 65 2 0 vP20_186 = vP20_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_180 : Dense.pack (P.drop 180) 10765 65 2 0 0 = vP20_180 :=
  Dense.suffix (start := 180) (count := 6) qP20_186 pP20_180

private noncomputable def vP20_174 : Nat :=
  sevenBlock! P 10765 65 2 0 174 6 vP20_180

private theorem pP20_174 :
    Dense.pack ((P.drop 174).take 6) 10765 65 2 0 vP20_180 = vP20_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_174 : Dense.pack (P.drop 174) 10765 65 2 0 0 = vP20_174 :=
  Dense.suffix (start := 174) (count := 6) qP20_180 pP20_174

private noncomputable def vP20_168 : Nat :=
  sevenBlock! P 10765 65 2 0 168 6 vP20_174

private theorem pP20_168 :
    Dense.pack ((P.drop 168).take 6) 10765 65 2 0 vP20_174 = vP20_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_168 : Dense.pack (P.drop 168) 10765 65 2 0 0 = vP20_168 :=
  Dense.suffix (start := 168) (count := 6) qP20_174 pP20_168

private noncomputable def vP20_162 : Nat :=
  sevenBlock! P 10765 65 2 0 162 6 vP20_168

private theorem pP20_162 :
    Dense.pack ((P.drop 162).take 6) 10765 65 2 0 vP20_168 = vP20_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_162 : Dense.pack (P.drop 162) 10765 65 2 0 0 = vP20_162 :=
  Dense.suffix (start := 162) (count := 6) qP20_168 pP20_162

private noncomputable def vP20_156 : Nat :=
  sevenBlock! P 10765 65 2 0 156 6 vP20_162

private theorem pP20_156 :
    Dense.pack ((P.drop 156).take 6) 10765 65 2 0 vP20_162 = vP20_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_156 : Dense.pack (P.drop 156) 10765 65 2 0 0 = vP20_156 :=
  Dense.suffix (start := 156) (count := 6) qP20_162 pP20_156

private noncomputable def vP20_150 : Nat :=
  sevenBlock! P 10765 65 2 0 150 6 vP20_156

private theorem pP20_150 :
    Dense.pack ((P.drop 150).take 6) 10765 65 2 0 vP20_156 = vP20_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_150 : Dense.pack (P.drop 150) 10765 65 2 0 0 = vP20_150 :=
  Dense.suffix (start := 150) (count := 6) qP20_156 pP20_150

private noncomputable def vP20_144 : Nat :=
  sevenBlock! P 10765 65 2 0 144 6 vP20_150

private theorem pP20_144 :
    Dense.pack ((P.drop 144).take 6) 10765 65 2 0 vP20_150 = vP20_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_144 : Dense.pack (P.drop 144) 10765 65 2 0 0 = vP20_144 :=
  Dense.suffix (start := 144) (count := 6) qP20_150 pP20_144

private noncomputable def vP20_138 : Nat :=
  sevenBlock! P 10765 65 2 0 138 6 vP20_144

private theorem pP20_138 :
    Dense.pack ((P.drop 138).take 6) 10765 65 2 0 vP20_144 = vP20_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_138 : Dense.pack (P.drop 138) 10765 65 2 0 0 = vP20_138 :=
  Dense.suffix (start := 138) (count := 6) qP20_144 pP20_138

private noncomputable def vP20_132 : Nat :=
  sevenBlock! P 10765 65 2 0 132 6 vP20_138

private theorem pP20_132 :
    Dense.pack ((P.drop 132).take 6) 10765 65 2 0 vP20_138 = vP20_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_132 : Dense.pack (P.drop 132) 10765 65 2 0 0 = vP20_132 :=
  Dense.suffix (start := 132) (count := 6) qP20_138 pP20_132

private noncomputable def vP20_126 : Nat :=
  sevenBlock! P 10765 65 2 0 126 6 vP20_132

private theorem pP20_126 :
    Dense.pack ((P.drop 126).take 6) 10765 65 2 0 vP20_132 = vP20_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_126 : Dense.pack (P.drop 126) 10765 65 2 0 0 = vP20_126 :=
  Dense.suffix (start := 126) (count := 6) qP20_132 pP20_126

private noncomputable def vP20_120 : Nat :=
  sevenBlock! P 10765 65 2 0 120 6 vP20_126

private theorem pP20_120 :
    Dense.pack ((P.drop 120).take 6) 10765 65 2 0 vP20_126 = vP20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_120 : Dense.pack (P.drop 120) 10765 65 2 0 0 = vP20_120 :=
  Dense.suffix (start := 120) (count := 6) qP20_126 pP20_120

private noncomputable def vP20_114 : Nat :=
  sevenBlock! P 10765 65 2 0 114 6 vP20_120

private theorem pP20_114 :
    Dense.pack ((P.drop 114).take 6) 10765 65 2 0 vP20_120 = vP20_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_114 : Dense.pack (P.drop 114) 10765 65 2 0 0 = vP20_114 :=
  Dense.suffix (start := 114) (count := 6) qP20_120 pP20_114

private noncomputable def vP20_108 : Nat :=
  sevenBlock! P 10765 65 2 0 108 6 vP20_114

private theorem pP20_108 :
    Dense.pack ((P.drop 108).take 6) 10765 65 2 0 vP20_114 = vP20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_108 : Dense.pack (P.drop 108) 10765 65 2 0 0 = vP20_108 :=
  Dense.suffix (start := 108) (count := 6) qP20_114 pP20_108

private noncomputable def vP20_102 : Nat :=
  sevenBlock! P 10765 65 2 0 102 6 vP20_108

private theorem pP20_102 :
    Dense.pack ((P.drop 102).take 6) 10765 65 2 0 vP20_108 = vP20_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_102 : Dense.pack (P.drop 102) 10765 65 2 0 0 = vP20_102 :=
  Dense.suffix (start := 102) (count := 6) qP20_108 pP20_102

private noncomputable def vP20_96 : Nat :=
  sevenBlock! P 10765 65 2 0 96 6 vP20_102

private theorem pP20_96 :
    Dense.pack ((P.drop 96).take 6) 10765 65 2 0 vP20_102 = vP20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_96 : Dense.pack (P.drop 96) 10765 65 2 0 0 = vP20_96 :=
  Dense.suffix (start := 96) (count := 6) qP20_102 pP20_96

private noncomputable def vP20_90 : Nat :=
  sevenBlock! P 10765 65 2 0 90 6 vP20_96

private theorem pP20_90 :
    Dense.pack ((P.drop 90).take 6) 10765 65 2 0 vP20_96 = vP20_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_90 : Dense.pack (P.drop 90) 10765 65 2 0 0 = vP20_90 :=
  Dense.suffix (start := 90) (count := 6) qP20_96 pP20_90

private noncomputable def vP20_84 : Nat :=
  sevenBlock! P 10765 65 2 0 84 6 vP20_90

private theorem pP20_84 :
    Dense.pack ((P.drop 84).take 6) 10765 65 2 0 vP20_90 = vP20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_84 : Dense.pack (P.drop 84) 10765 65 2 0 0 = vP20_84 :=
  Dense.suffix (start := 84) (count := 6) qP20_90 pP20_84

private noncomputable def vP20_78 : Nat :=
  sevenBlock! P 10765 65 2 0 78 6 vP20_84

private theorem pP20_78 :
    Dense.pack ((P.drop 78).take 6) 10765 65 2 0 vP20_84 = vP20_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_78 : Dense.pack (P.drop 78) 10765 65 2 0 0 = vP20_78 :=
  Dense.suffix (start := 78) (count := 6) qP20_84 pP20_78

private noncomputable def vP20_72 : Nat :=
  sevenBlock! P 10765 65 2 0 72 6 vP20_78

private theorem pP20_72 :
    Dense.pack ((P.drop 72).take 6) 10765 65 2 0 vP20_78 = vP20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_72 : Dense.pack (P.drop 72) 10765 65 2 0 0 = vP20_72 :=
  Dense.suffix (start := 72) (count := 6) qP20_78 pP20_72

private noncomputable def vP20_66 : Nat :=
  sevenBlock! P 10765 65 2 0 66 6 vP20_72

private theorem pP20_66 :
    Dense.pack ((P.drop 66).take 6) 10765 65 2 0 vP20_72 = vP20_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_66 : Dense.pack (P.drop 66) 10765 65 2 0 0 = vP20_66 :=
  Dense.suffix (start := 66) (count := 6) qP20_72 pP20_66

private noncomputable def vP20_60 : Nat :=
  sevenBlock! P 10765 65 2 0 60 6 vP20_66

private theorem pP20_60 :
    Dense.pack ((P.drop 60).take 6) 10765 65 2 0 vP20_66 = vP20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_60 : Dense.pack (P.drop 60) 10765 65 2 0 0 = vP20_60 :=
  Dense.suffix (start := 60) (count := 6) qP20_66 pP20_60

private noncomputable def vP20_54 : Nat :=
  sevenBlock! P 10765 65 2 0 54 6 vP20_60

private theorem pP20_54 :
    Dense.pack ((P.drop 54).take 6) 10765 65 2 0 vP20_60 = vP20_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_54 : Dense.pack (P.drop 54) 10765 65 2 0 0 = vP20_54 :=
  Dense.suffix (start := 54) (count := 6) qP20_60 pP20_54

private noncomputable def vP20_48 : Nat :=
  sevenBlock! P 10765 65 2 0 48 6 vP20_54

private theorem pP20_48 :
    Dense.pack ((P.drop 48).take 6) 10765 65 2 0 vP20_54 = vP20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_48 : Dense.pack (P.drop 48) 10765 65 2 0 0 = vP20_48 :=
  Dense.suffix (start := 48) (count := 6) qP20_54 pP20_48

private noncomputable def vP20_42 : Nat :=
  sevenBlock! P 10765 65 2 0 42 6 vP20_48

private theorem pP20_42 :
    Dense.pack ((P.drop 42).take 6) 10765 65 2 0 vP20_48 = vP20_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_42 : Dense.pack (P.drop 42) 10765 65 2 0 0 = vP20_42 :=
  Dense.suffix (start := 42) (count := 6) qP20_48 pP20_42

private noncomputable def vP20_36 : Nat :=
  sevenBlock! P 10765 65 2 0 36 6 vP20_42

private theorem pP20_36 :
    Dense.pack ((P.drop 36).take 6) 10765 65 2 0 vP20_42 = vP20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_36 : Dense.pack (P.drop 36) 10765 65 2 0 0 = vP20_36 :=
  Dense.suffix (start := 36) (count := 6) qP20_42 pP20_36

private noncomputable def vP20_30 : Nat :=
  sevenBlock! P 10765 65 2 0 30 6 vP20_36

private theorem pP20_30 :
    Dense.pack ((P.drop 30).take 6) 10765 65 2 0 vP20_36 = vP20_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_30 : Dense.pack (P.drop 30) 10765 65 2 0 0 = vP20_30 :=
  Dense.suffix (start := 30) (count := 6) qP20_36 pP20_30

private noncomputable def vP20_24 : Nat :=
  sevenBlock! P 10765 65 2 0 24 6 vP20_30

private theorem pP20_24 :
    Dense.pack ((P.drop 24).take 6) 10765 65 2 0 vP20_30 = vP20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_24 : Dense.pack (P.drop 24) 10765 65 2 0 0 = vP20_24 :=
  Dense.suffix (start := 24) (count := 6) qP20_30 pP20_24

private noncomputable def vP20_18 : Nat :=
  sevenBlock! P 10765 65 2 0 18 6 vP20_24

private theorem pP20_18 :
    Dense.pack ((P.drop 18).take 6) 10765 65 2 0 vP20_24 = vP20_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_18 : Dense.pack (P.drop 18) 10765 65 2 0 0 = vP20_18 :=
  Dense.suffix (start := 18) (count := 6) qP20_24 pP20_18

private noncomputable def vP20_12 : Nat :=
  sevenBlock! P 10765 65 2 0 12 6 vP20_18

private theorem pP20_12 :
    Dense.pack ((P.drop 12).take 6) 10765 65 2 0 vP20_18 = vP20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_12 : Dense.pack (P.drop 12) 10765 65 2 0 0 = vP20_12 :=
  Dense.suffix (start := 12) (count := 6) qP20_18 pP20_12

private noncomputable def vP20_6 : Nat :=
  sevenBlock! P 10765 65 2 0 6 6 vP20_12

private theorem pP20_6 :
    Dense.pack ((P.drop 6).take 6) 10765 65 2 0 vP20_12 = vP20_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_6 : Dense.pack (P.drop 6) 10765 65 2 0 0 = vP20_6 :=
  Dense.suffix (start := 6) (count := 6) qP20_12 pP20_6

private noncomputable def result20 : Nat :=
  sevenBlock! P 10765 65 2 0 0 6 vP20_6

private theorem pP20_0 :
    Dense.pack (P.take 6) 10765 65 2 0 vP20_6 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_0 : Dense.pack P 10765 65 2 0 0 = result20 :=
  Dense.first (count := 6) qP20_6 pP20_0

private noncomputable def vQ20_192 : Nat :=
  sevenBlock! Q 10765 65 2 0 192 3 0

private theorem qQ20_192 : Dense.pack (Q.drop 192) 10765 65 2 0 0 = vQ20_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ20_186 : Nat :=
  sevenBlock! Q 10765 65 2 0 186 6 vQ20_192

private theorem pQ20_186 :
    Dense.pack ((Q.drop 186).take 6) 10765 65 2 0 vQ20_192 = vQ20_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_186 : Dense.pack (Q.drop 186) 10765 65 2 0 0 = vQ20_186 :=
  Dense.suffix (start := 186) (count := 6) qQ20_192 pQ20_186

private noncomputable def vQ20_180 : Nat :=
  sevenBlock! Q 10765 65 2 0 180 6 vQ20_186

private theorem pQ20_180 :
    Dense.pack ((Q.drop 180).take 6) 10765 65 2 0 vQ20_186 = vQ20_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_180 : Dense.pack (Q.drop 180) 10765 65 2 0 0 = vQ20_180 :=
  Dense.suffix (start := 180) (count := 6) qQ20_186 pQ20_180

private noncomputable def vQ20_174 : Nat :=
  sevenBlock! Q 10765 65 2 0 174 6 vQ20_180

private theorem pQ20_174 :
    Dense.pack ((Q.drop 174).take 6) 10765 65 2 0 vQ20_180 = vQ20_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_174 : Dense.pack (Q.drop 174) 10765 65 2 0 0 = vQ20_174 :=
  Dense.suffix (start := 174) (count := 6) qQ20_180 pQ20_174

private noncomputable def vQ20_168 : Nat :=
  sevenBlock! Q 10765 65 2 0 168 6 vQ20_174

private theorem pQ20_168 :
    Dense.pack ((Q.drop 168).take 6) 10765 65 2 0 vQ20_174 = vQ20_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_168 : Dense.pack (Q.drop 168) 10765 65 2 0 0 = vQ20_168 :=
  Dense.suffix (start := 168) (count := 6) qQ20_174 pQ20_168

private noncomputable def vQ20_162 : Nat :=
  sevenBlock! Q 10765 65 2 0 162 6 vQ20_168

private theorem pQ20_162 :
    Dense.pack ((Q.drop 162).take 6) 10765 65 2 0 vQ20_168 = vQ20_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_162 : Dense.pack (Q.drop 162) 10765 65 2 0 0 = vQ20_162 :=
  Dense.suffix (start := 162) (count := 6) qQ20_168 pQ20_162

private noncomputable def vQ20_156 : Nat :=
  sevenBlock! Q 10765 65 2 0 156 6 vQ20_162

private theorem pQ20_156 :
    Dense.pack ((Q.drop 156).take 6) 10765 65 2 0 vQ20_162 = vQ20_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_156 : Dense.pack (Q.drop 156) 10765 65 2 0 0 = vQ20_156 :=
  Dense.suffix (start := 156) (count := 6) qQ20_162 pQ20_156

private noncomputable def vQ20_150 : Nat :=
  sevenBlock! Q 10765 65 2 0 150 6 vQ20_156

private theorem pQ20_150 :
    Dense.pack ((Q.drop 150).take 6) 10765 65 2 0 vQ20_156 = vQ20_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_150 : Dense.pack (Q.drop 150) 10765 65 2 0 0 = vQ20_150 :=
  Dense.suffix (start := 150) (count := 6) qQ20_156 pQ20_150

private noncomputable def vQ20_144 : Nat :=
  sevenBlock! Q 10765 65 2 0 144 6 vQ20_150

private theorem pQ20_144 :
    Dense.pack ((Q.drop 144).take 6) 10765 65 2 0 vQ20_150 = vQ20_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_144 : Dense.pack (Q.drop 144) 10765 65 2 0 0 = vQ20_144 :=
  Dense.suffix (start := 144) (count := 6) qQ20_150 pQ20_144

private noncomputable def vQ20_138 : Nat :=
  sevenBlock! Q 10765 65 2 0 138 6 vQ20_144

private theorem pQ20_138 :
    Dense.pack ((Q.drop 138).take 6) 10765 65 2 0 vQ20_144 = vQ20_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_138 : Dense.pack (Q.drop 138) 10765 65 2 0 0 = vQ20_138 :=
  Dense.suffix (start := 138) (count := 6) qQ20_144 pQ20_138

private noncomputable def vQ20_132 : Nat :=
  sevenBlock! Q 10765 65 2 0 132 6 vQ20_138

private theorem pQ20_132 :
    Dense.pack ((Q.drop 132).take 6) 10765 65 2 0 vQ20_138 = vQ20_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_132 : Dense.pack (Q.drop 132) 10765 65 2 0 0 = vQ20_132 :=
  Dense.suffix (start := 132) (count := 6) qQ20_138 pQ20_132

private noncomputable def vQ20_126 : Nat :=
  sevenBlock! Q 10765 65 2 0 126 6 vQ20_132

private theorem pQ20_126 :
    Dense.pack ((Q.drop 126).take 6) 10765 65 2 0 vQ20_132 = vQ20_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_126 : Dense.pack (Q.drop 126) 10765 65 2 0 0 = vQ20_126 :=
  Dense.suffix (start := 126) (count := 6) qQ20_132 pQ20_126

private noncomputable def vQ20_120 : Nat :=
  sevenBlock! Q 10765 65 2 0 120 6 vQ20_126

private theorem pQ20_120 :
    Dense.pack ((Q.drop 120).take 6) 10765 65 2 0 vQ20_126 = vQ20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_120 : Dense.pack (Q.drop 120) 10765 65 2 0 0 = vQ20_120 :=
  Dense.suffix (start := 120) (count := 6) qQ20_126 pQ20_120

private noncomputable def vQ20_114 : Nat :=
  sevenBlock! Q 10765 65 2 0 114 6 vQ20_120

private theorem pQ20_114 :
    Dense.pack ((Q.drop 114).take 6) 10765 65 2 0 vQ20_120 = vQ20_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_114 : Dense.pack (Q.drop 114) 10765 65 2 0 0 = vQ20_114 :=
  Dense.suffix (start := 114) (count := 6) qQ20_120 pQ20_114

private noncomputable def vQ20_108 : Nat :=
  sevenBlock! Q 10765 65 2 0 108 6 vQ20_114

private theorem pQ20_108 :
    Dense.pack ((Q.drop 108).take 6) 10765 65 2 0 vQ20_114 = vQ20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_108 : Dense.pack (Q.drop 108) 10765 65 2 0 0 = vQ20_108 :=
  Dense.suffix (start := 108) (count := 6) qQ20_114 pQ20_108

private noncomputable def vQ20_102 : Nat :=
  sevenBlock! Q 10765 65 2 0 102 6 vQ20_108

private theorem pQ20_102 :
    Dense.pack ((Q.drop 102).take 6) 10765 65 2 0 vQ20_108 = vQ20_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_102 : Dense.pack (Q.drop 102) 10765 65 2 0 0 = vQ20_102 :=
  Dense.suffix (start := 102) (count := 6) qQ20_108 pQ20_102

private noncomputable def vQ20_96 : Nat :=
  sevenBlock! Q 10765 65 2 0 96 6 vQ20_102

private theorem pQ20_96 :
    Dense.pack ((Q.drop 96).take 6) 10765 65 2 0 vQ20_102 = vQ20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_96 : Dense.pack (Q.drop 96) 10765 65 2 0 0 = vQ20_96 :=
  Dense.suffix (start := 96) (count := 6) qQ20_102 pQ20_96

private noncomputable def vQ20_90 : Nat :=
  sevenBlock! Q 10765 65 2 0 90 6 vQ20_96

private theorem pQ20_90 :
    Dense.pack ((Q.drop 90).take 6) 10765 65 2 0 vQ20_96 = vQ20_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_90 : Dense.pack (Q.drop 90) 10765 65 2 0 0 = vQ20_90 :=
  Dense.suffix (start := 90) (count := 6) qQ20_96 pQ20_90

private noncomputable def vQ20_84 : Nat :=
  sevenBlock! Q 10765 65 2 0 84 6 vQ20_90

private theorem pQ20_84 :
    Dense.pack ((Q.drop 84).take 6) 10765 65 2 0 vQ20_90 = vQ20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_84 : Dense.pack (Q.drop 84) 10765 65 2 0 0 = vQ20_84 :=
  Dense.suffix (start := 84) (count := 6) qQ20_90 pQ20_84

private noncomputable def vQ20_78 : Nat :=
  sevenBlock! Q 10765 65 2 0 78 6 vQ20_84

private theorem pQ20_78 :
    Dense.pack ((Q.drop 78).take 6) 10765 65 2 0 vQ20_84 = vQ20_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_78 : Dense.pack (Q.drop 78) 10765 65 2 0 0 = vQ20_78 :=
  Dense.suffix (start := 78) (count := 6) qQ20_84 pQ20_78

private noncomputable def vQ20_72 : Nat :=
  sevenBlock! Q 10765 65 2 0 72 6 vQ20_78

private theorem pQ20_72 :
    Dense.pack ((Q.drop 72).take 6) 10765 65 2 0 vQ20_78 = vQ20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_72 : Dense.pack (Q.drop 72) 10765 65 2 0 0 = vQ20_72 :=
  Dense.suffix (start := 72) (count := 6) qQ20_78 pQ20_72

private noncomputable def vQ20_66 : Nat :=
  sevenBlock! Q 10765 65 2 0 66 6 vQ20_72

private theorem pQ20_66 :
    Dense.pack ((Q.drop 66).take 6) 10765 65 2 0 vQ20_72 = vQ20_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_66 : Dense.pack (Q.drop 66) 10765 65 2 0 0 = vQ20_66 :=
  Dense.suffix (start := 66) (count := 6) qQ20_72 pQ20_66

private noncomputable def vQ20_60 : Nat :=
  sevenBlock! Q 10765 65 2 0 60 6 vQ20_66

private theorem pQ20_60 :
    Dense.pack ((Q.drop 60).take 6) 10765 65 2 0 vQ20_66 = vQ20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_60 : Dense.pack (Q.drop 60) 10765 65 2 0 0 = vQ20_60 :=
  Dense.suffix (start := 60) (count := 6) qQ20_66 pQ20_60

private noncomputable def vQ20_54 : Nat :=
  sevenBlock! Q 10765 65 2 0 54 6 vQ20_60

private theorem pQ20_54 :
    Dense.pack ((Q.drop 54).take 6) 10765 65 2 0 vQ20_60 = vQ20_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_54 : Dense.pack (Q.drop 54) 10765 65 2 0 0 = vQ20_54 :=
  Dense.suffix (start := 54) (count := 6) qQ20_60 pQ20_54

private noncomputable def vQ20_48 : Nat :=
  sevenBlock! Q 10765 65 2 0 48 6 vQ20_54

private theorem pQ20_48 :
    Dense.pack ((Q.drop 48).take 6) 10765 65 2 0 vQ20_54 = vQ20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_48 : Dense.pack (Q.drop 48) 10765 65 2 0 0 = vQ20_48 :=
  Dense.suffix (start := 48) (count := 6) qQ20_54 pQ20_48

private noncomputable def vQ20_42 : Nat :=
  sevenBlock! Q 10765 65 2 0 42 6 vQ20_48

private theorem pQ20_42 :
    Dense.pack ((Q.drop 42).take 6) 10765 65 2 0 vQ20_48 = vQ20_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_42 : Dense.pack (Q.drop 42) 10765 65 2 0 0 = vQ20_42 :=
  Dense.suffix (start := 42) (count := 6) qQ20_48 pQ20_42

private noncomputable def vQ20_36 : Nat :=
  sevenBlock! Q 10765 65 2 0 36 6 vQ20_42

private theorem pQ20_36 :
    Dense.pack ((Q.drop 36).take 6) 10765 65 2 0 vQ20_42 = vQ20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_36 : Dense.pack (Q.drop 36) 10765 65 2 0 0 = vQ20_36 :=
  Dense.suffix (start := 36) (count := 6) qQ20_42 pQ20_36

private noncomputable def vQ20_30 : Nat :=
  sevenBlock! Q 10765 65 2 0 30 6 vQ20_36

private theorem pQ20_30 :
    Dense.pack ((Q.drop 30).take 6) 10765 65 2 0 vQ20_36 = vQ20_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_30 : Dense.pack (Q.drop 30) 10765 65 2 0 0 = vQ20_30 :=
  Dense.suffix (start := 30) (count := 6) qQ20_36 pQ20_30

private noncomputable def vQ20_24 : Nat :=
  sevenBlock! Q 10765 65 2 0 24 6 vQ20_30

private theorem pQ20_24 :
    Dense.pack ((Q.drop 24).take 6) 10765 65 2 0 vQ20_30 = vQ20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_24 : Dense.pack (Q.drop 24) 10765 65 2 0 0 = vQ20_24 :=
  Dense.suffix (start := 24) (count := 6) qQ20_30 pQ20_24

private noncomputable def vQ20_18 : Nat :=
  sevenBlock! Q 10765 65 2 0 18 6 vQ20_24

private theorem pQ20_18 :
    Dense.pack ((Q.drop 18).take 6) 10765 65 2 0 vQ20_24 = vQ20_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_18 : Dense.pack (Q.drop 18) 10765 65 2 0 0 = vQ20_18 :=
  Dense.suffix (start := 18) (count := 6) qQ20_24 pQ20_18

private noncomputable def vQ20_12 : Nat :=
  sevenBlock! Q 10765 65 2 0 12 6 vQ20_18

private theorem pQ20_12 :
    Dense.pack ((Q.drop 12).take 6) 10765 65 2 0 vQ20_18 = vQ20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_12 : Dense.pack (Q.drop 12) 10765 65 2 0 0 = vQ20_12 :=
  Dense.suffix (start := 12) (count := 6) qQ20_18 pQ20_12

private noncomputable def vQ20_6 : Nat :=
  sevenBlock! Q 10765 65 2 0 6 6 vQ20_12

private theorem pQ20_6 :
    Dense.pack ((Q.drop 6).take 6) 10765 65 2 0 vQ20_12 = vQ20_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_6 : Dense.pack (Q.drop 6) 10765 65 2 0 0 = vQ20_6 :=
  Dense.suffix (start := 6) (count := 6) qQ20_12 pQ20_6

private theorem pQ20_0 :
    Dense.pack (Q.take 6) 10765 65 2 0 vQ20_6 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_0 : Dense.pack Q 10765 65 2 0 0 = result20 :=
  Dense.first (count := 6) qQ20_6 pQ20_0

theorem verifyB20 : Dense.widePack P 10765 65 2 0 0 = Dense.widePack Q 10765 65 2 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP20_0,qQ20_0]

end Erdos699.Peaks.Eight.Ord0341.P194
