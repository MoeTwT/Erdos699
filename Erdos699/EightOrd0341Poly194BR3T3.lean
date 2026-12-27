module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (3, 3) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP33_192 : Nat :=
  sevenBlock! P 10765 56 3 3 192 3 0

private theorem qP33_192 : Dense.pack (P.drop 192) 10765 56 3 3 0 = vP33_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP33_186 : Nat :=
  sevenBlock! P 10765 56 3 3 186 6 vP33_192

private theorem pP33_186 :
    Dense.pack ((P.drop 186).take 6) 10765 56 3 3 vP33_192 = vP33_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_186 : Dense.pack (P.drop 186) 10765 56 3 3 0 = vP33_186 :=
  Dense.suffix (start := 186) (count := 6) qP33_192 pP33_186

private noncomputable def vP33_180 : Nat :=
  sevenBlock! P 10765 56 3 3 180 6 vP33_186

private theorem pP33_180 :
    Dense.pack ((P.drop 180).take 6) 10765 56 3 3 vP33_186 = vP33_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_180 : Dense.pack (P.drop 180) 10765 56 3 3 0 = vP33_180 :=
  Dense.suffix (start := 180) (count := 6) qP33_186 pP33_180

private noncomputable def vP33_174 : Nat :=
  sevenBlock! P 10765 56 3 3 174 6 vP33_180

private theorem pP33_174 :
    Dense.pack ((P.drop 174).take 6) 10765 56 3 3 vP33_180 = vP33_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_174 : Dense.pack (P.drop 174) 10765 56 3 3 0 = vP33_174 :=
  Dense.suffix (start := 174) (count := 6) qP33_180 pP33_174

private noncomputable def vP33_168 : Nat :=
  sevenBlock! P 10765 56 3 3 168 6 vP33_174

private theorem pP33_168 :
    Dense.pack ((P.drop 168).take 6) 10765 56 3 3 vP33_174 = vP33_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_168 : Dense.pack (P.drop 168) 10765 56 3 3 0 = vP33_168 :=
  Dense.suffix (start := 168) (count := 6) qP33_174 pP33_168

private noncomputable def vP33_162 : Nat :=
  sevenBlock! P 10765 56 3 3 162 6 vP33_168

private theorem pP33_162 :
    Dense.pack ((P.drop 162).take 6) 10765 56 3 3 vP33_168 = vP33_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_162 : Dense.pack (P.drop 162) 10765 56 3 3 0 = vP33_162 :=
  Dense.suffix (start := 162) (count := 6) qP33_168 pP33_162

private noncomputable def vP33_156 : Nat :=
  sevenBlock! P 10765 56 3 3 156 6 vP33_162

private theorem pP33_156 :
    Dense.pack ((P.drop 156).take 6) 10765 56 3 3 vP33_162 = vP33_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_156 : Dense.pack (P.drop 156) 10765 56 3 3 0 = vP33_156 :=
  Dense.suffix (start := 156) (count := 6) qP33_162 pP33_156

private noncomputable def vP33_150 : Nat :=
  sevenBlock! P 10765 56 3 3 150 6 vP33_156

private theorem pP33_150 :
    Dense.pack ((P.drop 150).take 6) 10765 56 3 3 vP33_156 = vP33_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_150 : Dense.pack (P.drop 150) 10765 56 3 3 0 = vP33_150 :=
  Dense.suffix (start := 150) (count := 6) qP33_156 pP33_150

private noncomputable def vP33_144 : Nat :=
  sevenBlock! P 10765 56 3 3 144 6 vP33_150

private theorem pP33_144 :
    Dense.pack ((P.drop 144).take 6) 10765 56 3 3 vP33_150 = vP33_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_144 : Dense.pack (P.drop 144) 10765 56 3 3 0 = vP33_144 :=
  Dense.suffix (start := 144) (count := 6) qP33_150 pP33_144

private noncomputable def vP33_138 : Nat :=
  sevenBlock! P 10765 56 3 3 138 6 vP33_144

private theorem pP33_138 :
    Dense.pack ((P.drop 138).take 6) 10765 56 3 3 vP33_144 = vP33_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_138 : Dense.pack (P.drop 138) 10765 56 3 3 0 = vP33_138 :=
  Dense.suffix (start := 138) (count := 6) qP33_144 pP33_138

private noncomputable def vP33_132 : Nat :=
  sevenBlock! P 10765 56 3 3 132 6 vP33_138

private theorem pP33_132 :
    Dense.pack ((P.drop 132).take 6) 10765 56 3 3 vP33_138 = vP33_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_132 : Dense.pack (P.drop 132) 10765 56 3 3 0 = vP33_132 :=
  Dense.suffix (start := 132) (count := 6) qP33_138 pP33_132

private noncomputable def vP33_126 : Nat :=
  sevenBlock! P 10765 56 3 3 126 6 vP33_132

private theorem pP33_126 :
    Dense.pack ((P.drop 126).take 6) 10765 56 3 3 vP33_132 = vP33_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_126 : Dense.pack (P.drop 126) 10765 56 3 3 0 = vP33_126 :=
  Dense.suffix (start := 126) (count := 6) qP33_132 pP33_126

private noncomputable def vP33_120 : Nat :=
  sevenBlock! P 10765 56 3 3 120 6 vP33_126

private theorem pP33_120 :
    Dense.pack ((P.drop 120).take 6) 10765 56 3 3 vP33_126 = vP33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_120 : Dense.pack (P.drop 120) 10765 56 3 3 0 = vP33_120 :=
  Dense.suffix (start := 120) (count := 6) qP33_126 pP33_120

private noncomputable def vP33_114 : Nat :=
  sevenBlock! P 10765 56 3 3 114 6 vP33_120

private theorem pP33_114 :
    Dense.pack ((P.drop 114).take 6) 10765 56 3 3 vP33_120 = vP33_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_114 : Dense.pack (P.drop 114) 10765 56 3 3 0 = vP33_114 :=
  Dense.suffix (start := 114) (count := 6) qP33_120 pP33_114

private noncomputable def vP33_108 : Nat :=
  sevenBlock! P 10765 56 3 3 108 6 vP33_114

private theorem pP33_108 :
    Dense.pack ((P.drop 108).take 6) 10765 56 3 3 vP33_114 = vP33_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_108 : Dense.pack (P.drop 108) 10765 56 3 3 0 = vP33_108 :=
  Dense.suffix (start := 108) (count := 6) qP33_114 pP33_108

private noncomputable def vP33_102 : Nat :=
  sevenBlock! P 10765 56 3 3 102 6 vP33_108

private theorem pP33_102 :
    Dense.pack ((P.drop 102).take 6) 10765 56 3 3 vP33_108 = vP33_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_102 : Dense.pack (P.drop 102) 10765 56 3 3 0 = vP33_102 :=
  Dense.suffix (start := 102) (count := 6) qP33_108 pP33_102

private noncomputable def vP33_96 : Nat :=
  sevenBlock! P 10765 56 3 3 96 6 vP33_102

private theorem pP33_96 :
    Dense.pack ((P.drop 96).take 6) 10765 56 3 3 vP33_102 = vP33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_96 : Dense.pack (P.drop 96) 10765 56 3 3 0 = vP33_96 :=
  Dense.suffix (start := 96) (count := 6) qP33_102 pP33_96

private noncomputable def vP33_90 : Nat :=
  sevenBlock! P 10765 56 3 3 90 6 vP33_96

private theorem pP33_90 :
    Dense.pack ((P.drop 90).take 6) 10765 56 3 3 vP33_96 = vP33_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_90 : Dense.pack (P.drop 90) 10765 56 3 3 0 = vP33_90 :=
  Dense.suffix (start := 90) (count := 6) qP33_96 pP33_90

private noncomputable def vP33_84 : Nat :=
  sevenBlock! P 10765 56 3 3 84 6 vP33_90

private theorem pP33_84 :
    Dense.pack ((P.drop 84).take 6) 10765 56 3 3 vP33_90 = vP33_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_84 : Dense.pack (P.drop 84) 10765 56 3 3 0 = vP33_84 :=
  Dense.suffix (start := 84) (count := 6) qP33_90 pP33_84

private noncomputable def vP33_78 : Nat :=
  sevenBlock! P 10765 56 3 3 78 6 vP33_84

private theorem pP33_78 :
    Dense.pack ((P.drop 78).take 6) 10765 56 3 3 vP33_84 = vP33_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_78 : Dense.pack (P.drop 78) 10765 56 3 3 0 = vP33_78 :=
  Dense.suffix (start := 78) (count := 6) qP33_84 pP33_78

private noncomputable def vP33_72 : Nat :=
  sevenBlock! P 10765 56 3 3 72 6 vP33_78

private theorem pP33_72 :
    Dense.pack ((P.drop 72).take 6) 10765 56 3 3 vP33_78 = vP33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_72 : Dense.pack (P.drop 72) 10765 56 3 3 0 = vP33_72 :=
  Dense.suffix (start := 72) (count := 6) qP33_78 pP33_72

private noncomputable def vP33_66 : Nat :=
  sevenBlock! P 10765 56 3 3 66 6 vP33_72

private theorem pP33_66 :
    Dense.pack ((P.drop 66).take 6) 10765 56 3 3 vP33_72 = vP33_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_66 : Dense.pack (P.drop 66) 10765 56 3 3 0 = vP33_66 :=
  Dense.suffix (start := 66) (count := 6) qP33_72 pP33_66

private noncomputable def vP33_60 : Nat :=
  sevenBlock! P 10765 56 3 3 60 6 vP33_66

private theorem pP33_60 :
    Dense.pack ((P.drop 60).take 6) 10765 56 3 3 vP33_66 = vP33_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_60 : Dense.pack (P.drop 60) 10765 56 3 3 0 = vP33_60 :=
  Dense.suffix (start := 60) (count := 6) qP33_66 pP33_60

private noncomputable def vP33_54 : Nat :=
  sevenBlock! P 10765 56 3 3 54 6 vP33_60

private theorem pP33_54 :
    Dense.pack ((P.drop 54).take 6) 10765 56 3 3 vP33_60 = vP33_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_54 : Dense.pack (P.drop 54) 10765 56 3 3 0 = vP33_54 :=
  Dense.suffix (start := 54) (count := 6) qP33_60 pP33_54

private noncomputable def vP33_48 : Nat :=
  sevenBlock! P 10765 56 3 3 48 6 vP33_54

private theorem pP33_48 :
    Dense.pack ((P.drop 48).take 6) 10765 56 3 3 vP33_54 = vP33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_48 : Dense.pack (P.drop 48) 10765 56 3 3 0 = vP33_48 :=
  Dense.suffix (start := 48) (count := 6) qP33_54 pP33_48

private noncomputable def vP33_42 : Nat :=
  sevenBlock! P 10765 56 3 3 42 6 vP33_48

private theorem pP33_42 :
    Dense.pack ((P.drop 42).take 6) 10765 56 3 3 vP33_48 = vP33_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_42 : Dense.pack (P.drop 42) 10765 56 3 3 0 = vP33_42 :=
  Dense.suffix (start := 42) (count := 6) qP33_48 pP33_42

private noncomputable def vP33_36 : Nat :=
  sevenBlock! P 10765 56 3 3 36 6 vP33_42

private theorem pP33_36 :
    Dense.pack ((P.drop 36).take 6) 10765 56 3 3 vP33_42 = vP33_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_36 : Dense.pack (P.drop 36) 10765 56 3 3 0 = vP33_36 :=
  Dense.suffix (start := 36) (count := 6) qP33_42 pP33_36

private noncomputable def vP33_30 : Nat :=
  sevenBlock! P 10765 56 3 3 30 6 vP33_36

private theorem pP33_30 :
    Dense.pack ((P.drop 30).take 6) 10765 56 3 3 vP33_36 = vP33_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_30 : Dense.pack (P.drop 30) 10765 56 3 3 0 = vP33_30 :=
  Dense.suffix (start := 30) (count := 6) qP33_36 pP33_30

private noncomputable def vP33_24 : Nat :=
  sevenBlock! P 10765 56 3 3 24 6 vP33_30

private theorem pP33_24 :
    Dense.pack ((P.drop 24).take 6) 10765 56 3 3 vP33_30 = vP33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_24 : Dense.pack (P.drop 24) 10765 56 3 3 0 = vP33_24 :=
  Dense.suffix (start := 24) (count := 6) qP33_30 pP33_24

private noncomputable def vP33_18 : Nat :=
  sevenBlock! P 10765 56 3 3 18 6 vP33_24

private theorem pP33_18 :
    Dense.pack ((P.drop 18).take 6) 10765 56 3 3 vP33_24 = vP33_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_18 : Dense.pack (P.drop 18) 10765 56 3 3 0 = vP33_18 :=
  Dense.suffix (start := 18) (count := 6) qP33_24 pP33_18

private noncomputable def vP33_12 : Nat :=
  sevenBlock! P 10765 56 3 3 12 6 vP33_18

private theorem pP33_12 :
    Dense.pack ((P.drop 12).take 6) 10765 56 3 3 vP33_18 = vP33_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_12 : Dense.pack (P.drop 12) 10765 56 3 3 0 = vP33_12 :=
  Dense.suffix (start := 12) (count := 6) qP33_18 pP33_12

private noncomputable def vP33_6 : Nat :=
  sevenBlock! P 10765 56 3 3 6 6 vP33_12

private theorem pP33_6 :
    Dense.pack ((P.drop 6).take 6) 10765 56 3 3 vP33_12 = vP33_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_6 : Dense.pack (P.drop 6) 10765 56 3 3 0 = vP33_6 :=
  Dense.suffix (start := 6) (count := 6) qP33_12 pP33_6

private noncomputable def result33 : Nat :=
  sevenBlock! P 10765 56 3 3 0 6 vP33_6

private theorem pP33_0 :
    Dense.pack (P.take 6) 10765 56 3 3 vP33_6 = result33 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_0 : Dense.pack P 10765 56 3 3 0 = result33 :=
  Dense.first (count := 6) qP33_6 pP33_0

private noncomputable def vQ33_192 : Nat :=
  sevenBlock! Q 10765 56 3 3 192 3 0

private theorem qQ33_192 : Dense.pack (Q.drop 192) 10765 56 3 3 0 = vQ33_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ33_186 : Nat :=
  sevenBlock! Q 10765 56 3 3 186 6 vQ33_192

private theorem pQ33_186 :
    Dense.pack ((Q.drop 186).take 6) 10765 56 3 3 vQ33_192 = vQ33_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_186 : Dense.pack (Q.drop 186) 10765 56 3 3 0 = vQ33_186 :=
  Dense.suffix (start := 186) (count := 6) qQ33_192 pQ33_186

private noncomputable def vQ33_180 : Nat :=
  sevenBlock! Q 10765 56 3 3 180 6 vQ33_186

private theorem pQ33_180 :
    Dense.pack ((Q.drop 180).take 6) 10765 56 3 3 vQ33_186 = vQ33_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_180 : Dense.pack (Q.drop 180) 10765 56 3 3 0 = vQ33_180 :=
  Dense.suffix (start := 180) (count := 6) qQ33_186 pQ33_180

private noncomputable def vQ33_174 : Nat :=
  sevenBlock! Q 10765 56 3 3 174 6 vQ33_180

private theorem pQ33_174 :
    Dense.pack ((Q.drop 174).take 6) 10765 56 3 3 vQ33_180 = vQ33_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_174 : Dense.pack (Q.drop 174) 10765 56 3 3 0 = vQ33_174 :=
  Dense.suffix (start := 174) (count := 6) qQ33_180 pQ33_174

private noncomputable def vQ33_168 : Nat :=
  sevenBlock! Q 10765 56 3 3 168 6 vQ33_174

private theorem pQ33_168 :
    Dense.pack ((Q.drop 168).take 6) 10765 56 3 3 vQ33_174 = vQ33_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_168 : Dense.pack (Q.drop 168) 10765 56 3 3 0 = vQ33_168 :=
  Dense.suffix (start := 168) (count := 6) qQ33_174 pQ33_168

private noncomputable def vQ33_162 : Nat :=
  sevenBlock! Q 10765 56 3 3 162 6 vQ33_168

private theorem pQ33_162 :
    Dense.pack ((Q.drop 162).take 6) 10765 56 3 3 vQ33_168 = vQ33_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_162 : Dense.pack (Q.drop 162) 10765 56 3 3 0 = vQ33_162 :=
  Dense.suffix (start := 162) (count := 6) qQ33_168 pQ33_162

private noncomputable def vQ33_156 : Nat :=
  sevenBlock! Q 10765 56 3 3 156 6 vQ33_162

private theorem pQ33_156 :
    Dense.pack ((Q.drop 156).take 6) 10765 56 3 3 vQ33_162 = vQ33_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_156 : Dense.pack (Q.drop 156) 10765 56 3 3 0 = vQ33_156 :=
  Dense.suffix (start := 156) (count := 6) qQ33_162 pQ33_156

private noncomputable def vQ33_150 : Nat :=
  sevenBlock! Q 10765 56 3 3 150 6 vQ33_156

private theorem pQ33_150 :
    Dense.pack ((Q.drop 150).take 6) 10765 56 3 3 vQ33_156 = vQ33_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_150 : Dense.pack (Q.drop 150) 10765 56 3 3 0 = vQ33_150 :=
  Dense.suffix (start := 150) (count := 6) qQ33_156 pQ33_150

private noncomputable def vQ33_144 : Nat :=
  sevenBlock! Q 10765 56 3 3 144 6 vQ33_150

private theorem pQ33_144 :
    Dense.pack ((Q.drop 144).take 6) 10765 56 3 3 vQ33_150 = vQ33_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_144 : Dense.pack (Q.drop 144) 10765 56 3 3 0 = vQ33_144 :=
  Dense.suffix (start := 144) (count := 6) qQ33_150 pQ33_144

private noncomputable def vQ33_138 : Nat :=
  sevenBlock! Q 10765 56 3 3 138 6 vQ33_144

private theorem pQ33_138 :
    Dense.pack ((Q.drop 138).take 6) 10765 56 3 3 vQ33_144 = vQ33_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_138 : Dense.pack (Q.drop 138) 10765 56 3 3 0 = vQ33_138 :=
  Dense.suffix (start := 138) (count := 6) qQ33_144 pQ33_138

private noncomputable def vQ33_132 : Nat :=
  sevenBlock! Q 10765 56 3 3 132 6 vQ33_138

private theorem pQ33_132 :
    Dense.pack ((Q.drop 132).take 6) 10765 56 3 3 vQ33_138 = vQ33_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_132 : Dense.pack (Q.drop 132) 10765 56 3 3 0 = vQ33_132 :=
  Dense.suffix (start := 132) (count := 6) qQ33_138 pQ33_132

private noncomputable def vQ33_126 : Nat :=
  sevenBlock! Q 10765 56 3 3 126 6 vQ33_132

private theorem pQ33_126 :
    Dense.pack ((Q.drop 126).take 6) 10765 56 3 3 vQ33_132 = vQ33_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_126 : Dense.pack (Q.drop 126) 10765 56 3 3 0 = vQ33_126 :=
  Dense.suffix (start := 126) (count := 6) qQ33_132 pQ33_126

private noncomputable def vQ33_120 : Nat :=
  sevenBlock! Q 10765 56 3 3 120 6 vQ33_126

private theorem pQ33_120 :
    Dense.pack ((Q.drop 120).take 6) 10765 56 3 3 vQ33_126 = vQ33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_120 : Dense.pack (Q.drop 120) 10765 56 3 3 0 = vQ33_120 :=
  Dense.suffix (start := 120) (count := 6) qQ33_126 pQ33_120

private noncomputable def vQ33_114 : Nat :=
  sevenBlock! Q 10765 56 3 3 114 6 vQ33_120

private theorem pQ33_114 :
    Dense.pack ((Q.drop 114).take 6) 10765 56 3 3 vQ33_120 = vQ33_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_114 : Dense.pack (Q.drop 114) 10765 56 3 3 0 = vQ33_114 :=
  Dense.suffix (start := 114) (count := 6) qQ33_120 pQ33_114

private noncomputable def vQ33_108 : Nat :=
  sevenBlock! Q 10765 56 3 3 108 6 vQ33_114

private theorem pQ33_108 :
    Dense.pack ((Q.drop 108).take 6) 10765 56 3 3 vQ33_114 = vQ33_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_108 : Dense.pack (Q.drop 108) 10765 56 3 3 0 = vQ33_108 :=
  Dense.suffix (start := 108) (count := 6) qQ33_114 pQ33_108

private noncomputable def vQ33_102 : Nat :=
  sevenBlock! Q 10765 56 3 3 102 6 vQ33_108

private theorem pQ33_102 :
    Dense.pack ((Q.drop 102).take 6) 10765 56 3 3 vQ33_108 = vQ33_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_102 : Dense.pack (Q.drop 102) 10765 56 3 3 0 = vQ33_102 :=
  Dense.suffix (start := 102) (count := 6) qQ33_108 pQ33_102

private noncomputable def vQ33_96 : Nat :=
  sevenBlock! Q 10765 56 3 3 96 6 vQ33_102

private theorem pQ33_96 :
    Dense.pack ((Q.drop 96).take 6) 10765 56 3 3 vQ33_102 = vQ33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_96 : Dense.pack (Q.drop 96) 10765 56 3 3 0 = vQ33_96 :=
  Dense.suffix (start := 96) (count := 6) qQ33_102 pQ33_96

private noncomputable def vQ33_90 : Nat :=
  sevenBlock! Q 10765 56 3 3 90 6 vQ33_96

private theorem pQ33_90 :
    Dense.pack ((Q.drop 90).take 6) 10765 56 3 3 vQ33_96 = vQ33_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_90 : Dense.pack (Q.drop 90) 10765 56 3 3 0 = vQ33_90 :=
  Dense.suffix (start := 90) (count := 6) qQ33_96 pQ33_90

private noncomputable def vQ33_84 : Nat :=
  sevenBlock! Q 10765 56 3 3 84 6 vQ33_90

private theorem pQ33_84 :
    Dense.pack ((Q.drop 84).take 6) 10765 56 3 3 vQ33_90 = vQ33_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_84 : Dense.pack (Q.drop 84) 10765 56 3 3 0 = vQ33_84 :=
  Dense.suffix (start := 84) (count := 6) qQ33_90 pQ33_84

private noncomputable def vQ33_78 : Nat :=
  sevenBlock! Q 10765 56 3 3 78 6 vQ33_84

private theorem pQ33_78 :
    Dense.pack ((Q.drop 78).take 6) 10765 56 3 3 vQ33_84 = vQ33_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_78 : Dense.pack (Q.drop 78) 10765 56 3 3 0 = vQ33_78 :=
  Dense.suffix (start := 78) (count := 6) qQ33_84 pQ33_78

private noncomputable def vQ33_72 : Nat :=
  sevenBlock! Q 10765 56 3 3 72 6 vQ33_78

private theorem pQ33_72 :
    Dense.pack ((Q.drop 72).take 6) 10765 56 3 3 vQ33_78 = vQ33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_72 : Dense.pack (Q.drop 72) 10765 56 3 3 0 = vQ33_72 :=
  Dense.suffix (start := 72) (count := 6) qQ33_78 pQ33_72

private noncomputable def vQ33_66 : Nat :=
  sevenBlock! Q 10765 56 3 3 66 6 vQ33_72

private theorem pQ33_66 :
    Dense.pack ((Q.drop 66).take 6) 10765 56 3 3 vQ33_72 = vQ33_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_66 : Dense.pack (Q.drop 66) 10765 56 3 3 0 = vQ33_66 :=
  Dense.suffix (start := 66) (count := 6) qQ33_72 pQ33_66

private noncomputable def vQ33_60 : Nat :=
  sevenBlock! Q 10765 56 3 3 60 6 vQ33_66

private theorem pQ33_60 :
    Dense.pack ((Q.drop 60).take 6) 10765 56 3 3 vQ33_66 = vQ33_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_60 : Dense.pack (Q.drop 60) 10765 56 3 3 0 = vQ33_60 :=
  Dense.suffix (start := 60) (count := 6) qQ33_66 pQ33_60

private noncomputable def vQ33_54 : Nat :=
  sevenBlock! Q 10765 56 3 3 54 6 vQ33_60

private theorem pQ33_54 :
    Dense.pack ((Q.drop 54).take 6) 10765 56 3 3 vQ33_60 = vQ33_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_54 : Dense.pack (Q.drop 54) 10765 56 3 3 0 = vQ33_54 :=
  Dense.suffix (start := 54) (count := 6) qQ33_60 pQ33_54

private noncomputable def vQ33_48 : Nat :=
  sevenBlock! Q 10765 56 3 3 48 6 vQ33_54

private theorem pQ33_48 :
    Dense.pack ((Q.drop 48).take 6) 10765 56 3 3 vQ33_54 = vQ33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_48 : Dense.pack (Q.drop 48) 10765 56 3 3 0 = vQ33_48 :=
  Dense.suffix (start := 48) (count := 6) qQ33_54 pQ33_48

private noncomputable def vQ33_42 : Nat :=
  sevenBlock! Q 10765 56 3 3 42 6 vQ33_48

private theorem pQ33_42 :
    Dense.pack ((Q.drop 42).take 6) 10765 56 3 3 vQ33_48 = vQ33_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_42 : Dense.pack (Q.drop 42) 10765 56 3 3 0 = vQ33_42 :=
  Dense.suffix (start := 42) (count := 6) qQ33_48 pQ33_42

private noncomputable def vQ33_36 : Nat :=
  sevenBlock! Q 10765 56 3 3 36 6 vQ33_42

private theorem pQ33_36 :
    Dense.pack ((Q.drop 36).take 6) 10765 56 3 3 vQ33_42 = vQ33_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_36 : Dense.pack (Q.drop 36) 10765 56 3 3 0 = vQ33_36 :=
  Dense.suffix (start := 36) (count := 6) qQ33_42 pQ33_36

private noncomputable def vQ33_30 : Nat :=
  sevenBlock! Q 10765 56 3 3 30 6 vQ33_36

private theorem pQ33_30 :
    Dense.pack ((Q.drop 30).take 6) 10765 56 3 3 vQ33_36 = vQ33_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_30 : Dense.pack (Q.drop 30) 10765 56 3 3 0 = vQ33_30 :=
  Dense.suffix (start := 30) (count := 6) qQ33_36 pQ33_30

private noncomputable def vQ33_24 : Nat :=
  sevenBlock! Q 10765 56 3 3 24 6 vQ33_30

private theorem pQ33_24 :
    Dense.pack ((Q.drop 24).take 6) 10765 56 3 3 vQ33_30 = vQ33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_24 : Dense.pack (Q.drop 24) 10765 56 3 3 0 = vQ33_24 :=
  Dense.suffix (start := 24) (count := 6) qQ33_30 pQ33_24

private noncomputable def vQ33_18 : Nat :=
  sevenBlock! Q 10765 56 3 3 18 6 vQ33_24

private theorem pQ33_18 :
    Dense.pack ((Q.drop 18).take 6) 10765 56 3 3 vQ33_24 = vQ33_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_18 : Dense.pack (Q.drop 18) 10765 56 3 3 0 = vQ33_18 :=
  Dense.suffix (start := 18) (count := 6) qQ33_24 pQ33_18

private noncomputable def vQ33_12 : Nat :=
  sevenBlock! Q 10765 56 3 3 12 6 vQ33_18

private theorem pQ33_12 :
    Dense.pack ((Q.drop 12).take 6) 10765 56 3 3 vQ33_18 = vQ33_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_12 : Dense.pack (Q.drop 12) 10765 56 3 3 0 = vQ33_12 :=
  Dense.suffix (start := 12) (count := 6) qQ33_18 pQ33_12

private noncomputable def vQ33_6 : Nat :=
  sevenBlock! Q 10765 56 3 3 6 6 vQ33_12

private theorem pQ33_6 :
    Dense.pack ((Q.drop 6).take 6) 10765 56 3 3 vQ33_12 = vQ33_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_6 : Dense.pack (Q.drop 6) 10765 56 3 3 0 = vQ33_6 :=
  Dense.suffix (start := 6) (count := 6) qQ33_12 pQ33_6

private theorem pQ33_0 :
    Dense.pack (Q.take 6) 10765 56 3 3 vQ33_6 = result33 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_0 : Dense.pack Q 10765 56 3 3 0 = result33 :=
  Dense.first (count := 6) qQ33_6 pQ33_0

theorem verifyB33 : Dense.widePack P 10765 56 3 3 0 = Dense.widePack Q 10765 56 3 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP33_0,qQ33_0]

end Erdos699.Peaks.Eight.Ord0341.P194
