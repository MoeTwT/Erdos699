module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (0, 2) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP02_192 : Nat :=
  sevenBlock! P 10765 65 0 2 192 3 0

private theorem qP02_192 : Dense.pack (P.drop 192) 10765 65 0 2 0 = vP02_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP02_186 : Nat :=
  sevenBlock! P 10765 65 0 2 186 6 vP02_192

private theorem pP02_186 :
    Dense.pack ((P.drop 186).take 6) 10765 65 0 2 vP02_192 = vP02_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_186 : Dense.pack (P.drop 186) 10765 65 0 2 0 = vP02_186 :=
  Dense.suffix (start := 186) (count := 6) qP02_192 pP02_186

private noncomputable def vP02_180 : Nat :=
  sevenBlock! P 10765 65 0 2 180 6 vP02_186

private theorem pP02_180 :
    Dense.pack ((P.drop 180).take 6) 10765 65 0 2 vP02_186 = vP02_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_180 : Dense.pack (P.drop 180) 10765 65 0 2 0 = vP02_180 :=
  Dense.suffix (start := 180) (count := 6) qP02_186 pP02_180

private noncomputable def vP02_174 : Nat :=
  sevenBlock! P 10765 65 0 2 174 6 vP02_180

private theorem pP02_174 :
    Dense.pack ((P.drop 174).take 6) 10765 65 0 2 vP02_180 = vP02_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_174 : Dense.pack (P.drop 174) 10765 65 0 2 0 = vP02_174 :=
  Dense.suffix (start := 174) (count := 6) qP02_180 pP02_174

private noncomputable def vP02_168 : Nat :=
  sevenBlock! P 10765 65 0 2 168 6 vP02_174

private theorem pP02_168 :
    Dense.pack ((P.drop 168).take 6) 10765 65 0 2 vP02_174 = vP02_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_168 : Dense.pack (P.drop 168) 10765 65 0 2 0 = vP02_168 :=
  Dense.suffix (start := 168) (count := 6) qP02_174 pP02_168

private noncomputable def vP02_162 : Nat :=
  sevenBlock! P 10765 65 0 2 162 6 vP02_168

private theorem pP02_162 :
    Dense.pack ((P.drop 162).take 6) 10765 65 0 2 vP02_168 = vP02_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_162 : Dense.pack (P.drop 162) 10765 65 0 2 0 = vP02_162 :=
  Dense.suffix (start := 162) (count := 6) qP02_168 pP02_162

private noncomputable def vP02_156 : Nat :=
  sevenBlock! P 10765 65 0 2 156 6 vP02_162

private theorem pP02_156 :
    Dense.pack ((P.drop 156).take 6) 10765 65 0 2 vP02_162 = vP02_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_156 : Dense.pack (P.drop 156) 10765 65 0 2 0 = vP02_156 :=
  Dense.suffix (start := 156) (count := 6) qP02_162 pP02_156

private noncomputable def vP02_150 : Nat :=
  sevenBlock! P 10765 65 0 2 150 6 vP02_156

private theorem pP02_150 :
    Dense.pack ((P.drop 150).take 6) 10765 65 0 2 vP02_156 = vP02_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_150 : Dense.pack (P.drop 150) 10765 65 0 2 0 = vP02_150 :=
  Dense.suffix (start := 150) (count := 6) qP02_156 pP02_150

private noncomputable def vP02_144 : Nat :=
  sevenBlock! P 10765 65 0 2 144 6 vP02_150

private theorem pP02_144 :
    Dense.pack ((P.drop 144).take 6) 10765 65 0 2 vP02_150 = vP02_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_144 : Dense.pack (P.drop 144) 10765 65 0 2 0 = vP02_144 :=
  Dense.suffix (start := 144) (count := 6) qP02_150 pP02_144

private noncomputable def vP02_138 : Nat :=
  sevenBlock! P 10765 65 0 2 138 6 vP02_144

private theorem pP02_138 :
    Dense.pack ((P.drop 138).take 6) 10765 65 0 2 vP02_144 = vP02_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_138 : Dense.pack (P.drop 138) 10765 65 0 2 0 = vP02_138 :=
  Dense.suffix (start := 138) (count := 6) qP02_144 pP02_138

private noncomputable def vP02_132 : Nat :=
  sevenBlock! P 10765 65 0 2 132 6 vP02_138

private theorem pP02_132 :
    Dense.pack ((P.drop 132).take 6) 10765 65 0 2 vP02_138 = vP02_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_132 : Dense.pack (P.drop 132) 10765 65 0 2 0 = vP02_132 :=
  Dense.suffix (start := 132) (count := 6) qP02_138 pP02_132

private noncomputable def vP02_126 : Nat :=
  sevenBlock! P 10765 65 0 2 126 6 vP02_132

private theorem pP02_126 :
    Dense.pack ((P.drop 126).take 6) 10765 65 0 2 vP02_132 = vP02_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_126 : Dense.pack (P.drop 126) 10765 65 0 2 0 = vP02_126 :=
  Dense.suffix (start := 126) (count := 6) qP02_132 pP02_126

private noncomputable def vP02_120 : Nat :=
  sevenBlock! P 10765 65 0 2 120 6 vP02_126

private theorem pP02_120 :
    Dense.pack ((P.drop 120).take 6) 10765 65 0 2 vP02_126 = vP02_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_120 : Dense.pack (P.drop 120) 10765 65 0 2 0 = vP02_120 :=
  Dense.suffix (start := 120) (count := 6) qP02_126 pP02_120

private noncomputable def vP02_114 : Nat :=
  sevenBlock! P 10765 65 0 2 114 6 vP02_120

private theorem pP02_114 :
    Dense.pack ((P.drop 114).take 6) 10765 65 0 2 vP02_120 = vP02_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_114 : Dense.pack (P.drop 114) 10765 65 0 2 0 = vP02_114 :=
  Dense.suffix (start := 114) (count := 6) qP02_120 pP02_114

private noncomputable def vP02_108 : Nat :=
  sevenBlock! P 10765 65 0 2 108 6 vP02_114

private theorem pP02_108 :
    Dense.pack ((P.drop 108).take 6) 10765 65 0 2 vP02_114 = vP02_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_108 : Dense.pack (P.drop 108) 10765 65 0 2 0 = vP02_108 :=
  Dense.suffix (start := 108) (count := 6) qP02_114 pP02_108

private noncomputable def vP02_102 : Nat :=
  sevenBlock! P 10765 65 0 2 102 6 vP02_108

private theorem pP02_102 :
    Dense.pack ((P.drop 102).take 6) 10765 65 0 2 vP02_108 = vP02_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_102 : Dense.pack (P.drop 102) 10765 65 0 2 0 = vP02_102 :=
  Dense.suffix (start := 102) (count := 6) qP02_108 pP02_102

private noncomputable def vP02_96 : Nat :=
  sevenBlock! P 10765 65 0 2 96 6 vP02_102

private theorem pP02_96 :
    Dense.pack ((P.drop 96).take 6) 10765 65 0 2 vP02_102 = vP02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_96 : Dense.pack (P.drop 96) 10765 65 0 2 0 = vP02_96 :=
  Dense.suffix (start := 96) (count := 6) qP02_102 pP02_96

private noncomputable def vP02_90 : Nat :=
  sevenBlock! P 10765 65 0 2 90 6 vP02_96

private theorem pP02_90 :
    Dense.pack ((P.drop 90).take 6) 10765 65 0 2 vP02_96 = vP02_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_90 : Dense.pack (P.drop 90) 10765 65 0 2 0 = vP02_90 :=
  Dense.suffix (start := 90) (count := 6) qP02_96 pP02_90

private noncomputable def vP02_84 : Nat :=
  sevenBlock! P 10765 65 0 2 84 6 vP02_90

private theorem pP02_84 :
    Dense.pack ((P.drop 84).take 6) 10765 65 0 2 vP02_90 = vP02_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_84 : Dense.pack (P.drop 84) 10765 65 0 2 0 = vP02_84 :=
  Dense.suffix (start := 84) (count := 6) qP02_90 pP02_84

private noncomputable def vP02_78 : Nat :=
  sevenBlock! P 10765 65 0 2 78 6 vP02_84

private theorem pP02_78 :
    Dense.pack ((P.drop 78).take 6) 10765 65 0 2 vP02_84 = vP02_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_78 : Dense.pack (P.drop 78) 10765 65 0 2 0 = vP02_78 :=
  Dense.suffix (start := 78) (count := 6) qP02_84 pP02_78

private noncomputable def vP02_72 : Nat :=
  sevenBlock! P 10765 65 0 2 72 6 vP02_78

private theorem pP02_72 :
    Dense.pack ((P.drop 72).take 6) 10765 65 0 2 vP02_78 = vP02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_72 : Dense.pack (P.drop 72) 10765 65 0 2 0 = vP02_72 :=
  Dense.suffix (start := 72) (count := 6) qP02_78 pP02_72

private noncomputable def vP02_66 : Nat :=
  sevenBlock! P 10765 65 0 2 66 6 vP02_72

private theorem pP02_66 :
    Dense.pack ((P.drop 66).take 6) 10765 65 0 2 vP02_72 = vP02_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_66 : Dense.pack (P.drop 66) 10765 65 0 2 0 = vP02_66 :=
  Dense.suffix (start := 66) (count := 6) qP02_72 pP02_66

private noncomputable def vP02_60 : Nat :=
  sevenBlock! P 10765 65 0 2 60 6 vP02_66

private theorem pP02_60 :
    Dense.pack ((P.drop 60).take 6) 10765 65 0 2 vP02_66 = vP02_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_60 : Dense.pack (P.drop 60) 10765 65 0 2 0 = vP02_60 :=
  Dense.suffix (start := 60) (count := 6) qP02_66 pP02_60

private noncomputable def vP02_54 : Nat :=
  sevenBlock! P 10765 65 0 2 54 6 vP02_60

private theorem pP02_54 :
    Dense.pack ((P.drop 54).take 6) 10765 65 0 2 vP02_60 = vP02_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_54 : Dense.pack (P.drop 54) 10765 65 0 2 0 = vP02_54 :=
  Dense.suffix (start := 54) (count := 6) qP02_60 pP02_54

private noncomputable def vP02_48 : Nat :=
  sevenBlock! P 10765 65 0 2 48 6 vP02_54

private theorem pP02_48 :
    Dense.pack ((P.drop 48).take 6) 10765 65 0 2 vP02_54 = vP02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_48 : Dense.pack (P.drop 48) 10765 65 0 2 0 = vP02_48 :=
  Dense.suffix (start := 48) (count := 6) qP02_54 pP02_48

private noncomputable def vP02_42 : Nat :=
  sevenBlock! P 10765 65 0 2 42 6 vP02_48

private theorem pP02_42 :
    Dense.pack ((P.drop 42).take 6) 10765 65 0 2 vP02_48 = vP02_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_42 : Dense.pack (P.drop 42) 10765 65 0 2 0 = vP02_42 :=
  Dense.suffix (start := 42) (count := 6) qP02_48 pP02_42

private noncomputable def vP02_36 : Nat :=
  sevenBlock! P 10765 65 0 2 36 6 vP02_42

private theorem pP02_36 :
    Dense.pack ((P.drop 36).take 6) 10765 65 0 2 vP02_42 = vP02_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_36 : Dense.pack (P.drop 36) 10765 65 0 2 0 = vP02_36 :=
  Dense.suffix (start := 36) (count := 6) qP02_42 pP02_36

private noncomputable def vP02_30 : Nat :=
  sevenBlock! P 10765 65 0 2 30 6 vP02_36

private theorem pP02_30 :
    Dense.pack ((P.drop 30).take 6) 10765 65 0 2 vP02_36 = vP02_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_30 : Dense.pack (P.drop 30) 10765 65 0 2 0 = vP02_30 :=
  Dense.suffix (start := 30) (count := 6) qP02_36 pP02_30

private noncomputable def vP02_24 : Nat :=
  sevenBlock! P 10765 65 0 2 24 6 vP02_30

private theorem pP02_24 :
    Dense.pack ((P.drop 24).take 6) 10765 65 0 2 vP02_30 = vP02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_24 : Dense.pack (P.drop 24) 10765 65 0 2 0 = vP02_24 :=
  Dense.suffix (start := 24) (count := 6) qP02_30 pP02_24

private noncomputable def vP02_18 : Nat :=
  sevenBlock! P 10765 65 0 2 18 6 vP02_24

private theorem pP02_18 :
    Dense.pack ((P.drop 18).take 6) 10765 65 0 2 vP02_24 = vP02_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_18 : Dense.pack (P.drop 18) 10765 65 0 2 0 = vP02_18 :=
  Dense.suffix (start := 18) (count := 6) qP02_24 pP02_18

private noncomputable def vP02_12 : Nat :=
  sevenBlock! P 10765 65 0 2 12 6 vP02_18

private theorem pP02_12 :
    Dense.pack ((P.drop 12).take 6) 10765 65 0 2 vP02_18 = vP02_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_12 : Dense.pack (P.drop 12) 10765 65 0 2 0 = vP02_12 :=
  Dense.suffix (start := 12) (count := 6) qP02_18 pP02_12

private noncomputable def vP02_6 : Nat :=
  sevenBlock! P 10765 65 0 2 6 6 vP02_12

private theorem pP02_6 :
    Dense.pack ((P.drop 6).take 6) 10765 65 0 2 vP02_12 = vP02_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_6 : Dense.pack (P.drop 6) 10765 65 0 2 0 = vP02_6 :=
  Dense.suffix (start := 6) (count := 6) qP02_12 pP02_6

private noncomputable def result02 : Nat :=
  sevenBlock! P 10765 65 0 2 0 6 vP02_6

private theorem pP02_0 :
    Dense.pack (P.take 6) 10765 65 0 2 vP02_6 = result02 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_0 : Dense.pack P 10765 65 0 2 0 = result02 :=
  Dense.first (count := 6) qP02_6 pP02_0

private noncomputable def vQ02_192 : Nat :=
  sevenBlock! Q 10765 65 0 2 192 3 0

private theorem qQ02_192 : Dense.pack (Q.drop 192) 10765 65 0 2 0 = vQ02_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ02_186 : Nat :=
  sevenBlock! Q 10765 65 0 2 186 6 vQ02_192

private theorem pQ02_186 :
    Dense.pack ((Q.drop 186).take 6) 10765 65 0 2 vQ02_192 = vQ02_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_186 : Dense.pack (Q.drop 186) 10765 65 0 2 0 = vQ02_186 :=
  Dense.suffix (start := 186) (count := 6) qQ02_192 pQ02_186

private noncomputable def vQ02_180 : Nat :=
  sevenBlock! Q 10765 65 0 2 180 6 vQ02_186

private theorem pQ02_180 :
    Dense.pack ((Q.drop 180).take 6) 10765 65 0 2 vQ02_186 = vQ02_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_180 : Dense.pack (Q.drop 180) 10765 65 0 2 0 = vQ02_180 :=
  Dense.suffix (start := 180) (count := 6) qQ02_186 pQ02_180

private noncomputable def vQ02_174 : Nat :=
  sevenBlock! Q 10765 65 0 2 174 6 vQ02_180

private theorem pQ02_174 :
    Dense.pack ((Q.drop 174).take 6) 10765 65 0 2 vQ02_180 = vQ02_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_174 : Dense.pack (Q.drop 174) 10765 65 0 2 0 = vQ02_174 :=
  Dense.suffix (start := 174) (count := 6) qQ02_180 pQ02_174

private noncomputable def vQ02_168 : Nat :=
  sevenBlock! Q 10765 65 0 2 168 6 vQ02_174

private theorem pQ02_168 :
    Dense.pack ((Q.drop 168).take 6) 10765 65 0 2 vQ02_174 = vQ02_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_168 : Dense.pack (Q.drop 168) 10765 65 0 2 0 = vQ02_168 :=
  Dense.suffix (start := 168) (count := 6) qQ02_174 pQ02_168

private noncomputable def vQ02_162 : Nat :=
  sevenBlock! Q 10765 65 0 2 162 6 vQ02_168

private theorem pQ02_162 :
    Dense.pack ((Q.drop 162).take 6) 10765 65 0 2 vQ02_168 = vQ02_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_162 : Dense.pack (Q.drop 162) 10765 65 0 2 0 = vQ02_162 :=
  Dense.suffix (start := 162) (count := 6) qQ02_168 pQ02_162

private noncomputable def vQ02_156 : Nat :=
  sevenBlock! Q 10765 65 0 2 156 6 vQ02_162

private theorem pQ02_156 :
    Dense.pack ((Q.drop 156).take 6) 10765 65 0 2 vQ02_162 = vQ02_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_156 : Dense.pack (Q.drop 156) 10765 65 0 2 0 = vQ02_156 :=
  Dense.suffix (start := 156) (count := 6) qQ02_162 pQ02_156

private noncomputable def vQ02_150 : Nat :=
  sevenBlock! Q 10765 65 0 2 150 6 vQ02_156

private theorem pQ02_150 :
    Dense.pack ((Q.drop 150).take 6) 10765 65 0 2 vQ02_156 = vQ02_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_150 : Dense.pack (Q.drop 150) 10765 65 0 2 0 = vQ02_150 :=
  Dense.suffix (start := 150) (count := 6) qQ02_156 pQ02_150

private noncomputable def vQ02_144 : Nat :=
  sevenBlock! Q 10765 65 0 2 144 6 vQ02_150

private theorem pQ02_144 :
    Dense.pack ((Q.drop 144).take 6) 10765 65 0 2 vQ02_150 = vQ02_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_144 : Dense.pack (Q.drop 144) 10765 65 0 2 0 = vQ02_144 :=
  Dense.suffix (start := 144) (count := 6) qQ02_150 pQ02_144

private noncomputable def vQ02_138 : Nat :=
  sevenBlock! Q 10765 65 0 2 138 6 vQ02_144

private theorem pQ02_138 :
    Dense.pack ((Q.drop 138).take 6) 10765 65 0 2 vQ02_144 = vQ02_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_138 : Dense.pack (Q.drop 138) 10765 65 0 2 0 = vQ02_138 :=
  Dense.suffix (start := 138) (count := 6) qQ02_144 pQ02_138

private noncomputable def vQ02_132 : Nat :=
  sevenBlock! Q 10765 65 0 2 132 6 vQ02_138

private theorem pQ02_132 :
    Dense.pack ((Q.drop 132).take 6) 10765 65 0 2 vQ02_138 = vQ02_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_132 : Dense.pack (Q.drop 132) 10765 65 0 2 0 = vQ02_132 :=
  Dense.suffix (start := 132) (count := 6) qQ02_138 pQ02_132

private noncomputable def vQ02_126 : Nat :=
  sevenBlock! Q 10765 65 0 2 126 6 vQ02_132

private theorem pQ02_126 :
    Dense.pack ((Q.drop 126).take 6) 10765 65 0 2 vQ02_132 = vQ02_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_126 : Dense.pack (Q.drop 126) 10765 65 0 2 0 = vQ02_126 :=
  Dense.suffix (start := 126) (count := 6) qQ02_132 pQ02_126

private noncomputable def vQ02_120 : Nat :=
  sevenBlock! Q 10765 65 0 2 120 6 vQ02_126

private theorem pQ02_120 :
    Dense.pack ((Q.drop 120).take 6) 10765 65 0 2 vQ02_126 = vQ02_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_120 : Dense.pack (Q.drop 120) 10765 65 0 2 0 = vQ02_120 :=
  Dense.suffix (start := 120) (count := 6) qQ02_126 pQ02_120

private noncomputable def vQ02_114 : Nat :=
  sevenBlock! Q 10765 65 0 2 114 6 vQ02_120

private theorem pQ02_114 :
    Dense.pack ((Q.drop 114).take 6) 10765 65 0 2 vQ02_120 = vQ02_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_114 : Dense.pack (Q.drop 114) 10765 65 0 2 0 = vQ02_114 :=
  Dense.suffix (start := 114) (count := 6) qQ02_120 pQ02_114

private noncomputable def vQ02_108 : Nat :=
  sevenBlock! Q 10765 65 0 2 108 6 vQ02_114

private theorem pQ02_108 :
    Dense.pack ((Q.drop 108).take 6) 10765 65 0 2 vQ02_114 = vQ02_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_108 : Dense.pack (Q.drop 108) 10765 65 0 2 0 = vQ02_108 :=
  Dense.suffix (start := 108) (count := 6) qQ02_114 pQ02_108

private noncomputable def vQ02_102 : Nat :=
  sevenBlock! Q 10765 65 0 2 102 6 vQ02_108

private theorem pQ02_102 :
    Dense.pack ((Q.drop 102).take 6) 10765 65 0 2 vQ02_108 = vQ02_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_102 : Dense.pack (Q.drop 102) 10765 65 0 2 0 = vQ02_102 :=
  Dense.suffix (start := 102) (count := 6) qQ02_108 pQ02_102

private noncomputable def vQ02_96 : Nat :=
  sevenBlock! Q 10765 65 0 2 96 6 vQ02_102

private theorem pQ02_96 :
    Dense.pack ((Q.drop 96).take 6) 10765 65 0 2 vQ02_102 = vQ02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_96 : Dense.pack (Q.drop 96) 10765 65 0 2 0 = vQ02_96 :=
  Dense.suffix (start := 96) (count := 6) qQ02_102 pQ02_96

private noncomputable def vQ02_90 : Nat :=
  sevenBlock! Q 10765 65 0 2 90 6 vQ02_96

private theorem pQ02_90 :
    Dense.pack ((Q.drop 90).take 6) 10765 65 0 2 vQ02_96 = vQ02_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_90 : Dense.pack (Q.drop 90) 10765 65 0 2 0 = vQ02_90 :=
  Dense.suffix (start := 90) (count := 6) qQ02_96 pQ02_90

private noncomputable def vQ02_84 : Nat :=
  sevenBlock! Q 10765 65 0 2 84 6 vQ02_90

private theorem pQ02_84 :
    Dense.pack ((Q.drop 84).take 6) 10765 65 0 2 vQ02_90 = vQ02_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_84 : Dense.pack (Q.drop 84) 10765 65 0 2 0 = vQ02_84 :=
  Dense.suffix (start := 84) (count := 6) qQ02_90 pQ02_84

private noncomputable def vQ02_78 : Nat :=
  sevenBlock! Q 10765 65 0 2 78 6 vQ02_84

private theorem pQ02_78 :
    Dense.pack ((Q.drop 78).take 6) 10765 65 0 2 vQ02_84 = vQ02_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_78 : Dense.pack (Q.drop 78) 10765 65 0 2 0 = vQ02_78 :=
  Dense.suffix (start := 78) (count := 6) qQ02_84 pQ02_78

private noncomputable def vQ02_72 : Nat :=
  sevenBlock! Q 10765 65 0 2 72 6 vQ02_78

private theorem pQ02_72 :
    Dense.pack ((Q.drop 72).take 6) 10765 65 0 2 vQ02_78 = vQ02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_72 : Dense.pack (Q.drop 72) 10765 65 0 2 0 = vQ02_72 :=
  Dense.suffix (start := 72) (count := 6) qQ02_78 pQ02_72

private noncomputable def vQ02_66 : Nat :=
  sevenBlock! Q 10765 65 0 2 66 6 vQ02_72

private theorem pQ02_66 :
    Dense.pack ((Q.drop 66).take 6) 10765 65 0 2 vQ02_72 = vQ02_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_66 : Dense.pack (Q.drop 66) 10765 65 0 2 0 = vQ02_66 :=
  Dense.suffix (start := 66) (count := 6) qQ02_72 pQ02_66

private noncomputable def vQ02_60 : Nat :=
  sevenBlock! Q 10765 65 0 2 60 6 vQ02_66

private theorem pQ02_60 :
    Dense.pack ((Q.drop 60).take 6) 10765 65 0 2 vQ02_66 = vQ02_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_60 : Dense.pack (Q.drop 60) 10765 65 0 2 0 = vQ02_60 :=
  Dense.suffix (start := 60) (count := 6) qQ02_66 pQ02_60

private noncomputable def vQ02_54 : Nat :=
  sevenBlock! Q 10765 65 0 2 54 6 vQ02_60

private theorem pQ02_54 :
    Dense.pack ((Q.drop 54).take 6) 10765 65 0 2 vQ02_60 = vQ02_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_54 : Dense.pack (Q.drop 54) 10765 65 0 2 0 = vQ02_54 :=
  Dense.suffix (start := 54) (count := 6) qQ02_60 pQ02_54

private noncomputable def vQ02_48 : Nat :=
  sevenBlock! Q 10765 65 0 2 48 6 vQ02_54

private theorem pQ02_48 :
    Dense.pack ((Q.drop 48).take 6) 10765 65 0 2 vQ02_54 = vQ02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_48 : Dense.pack (Q.drop 48) 10765 65 0 2 0 = vQ02_48 :=
  Dense.suffix (start := 48) (count := 6) qQ02_54 pQ02_48

private noncomputable def vQ02_42 : Nat :=
  sevenBlock! Q 10765 65 0 2 42 6 vQ02_48

private theorem pQ02_42 :
    Dense.pack ((Q.drop 42).take 6) 10765 65 0 2 vQ02_48 = vQ02_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_42 : Dense.pack (Q.drop 42) 10765 65 0 2 0 = vQ02_42 :=
  Dense.suffix (start := 42) (count := 6) qQ02_48 pQ02_42

private noncomputable def vQ02_36 : Nat :=
  sevenBlock! Q 10765 65 0 2 36 6 vQ02_42

private theorem pQ02_36 :
    Dense.pack ((Q.drop 36).take 6) 10765 65 0 2 vQ02_42 = vQ02_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_36 : Dense.pack (Q.drop 36) 10765 65 0 2 0 = vQ02_36 :=
  Dense.suffix (start := 36) (count := 6) qQ02_42 pQ02_36

private noncomputable def vQ02_30 : Nat :=
  sevenBlock! Q 10765 65 0 2 30 6 vQ02_36

private theorem pQ02_30 :
    Dense.pack ((Q.drop 30).take 6) 10765 65 0 2 vQ02_36 = vQ02_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_30 : Dense.pack (Q.drop 30) 10765 65 0 2 0 = vQ02_30 :=
  Dense.suffix (start := 30) (count := 6) qQ02_36 pQ02_30

private noncomputable def vQ02_24 : Nat :=
  sevenBlock! Q 10765 65 0 2 24 6 vQ02_30

private theorem pQ02_24 :
    Dense.pack ((Q.drop 24).take 6) 10765 65 0 2 vQ02_30 = vQ02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_24 : Dense.pack (Q.drop 24) 10765 65 0 2 0 = vQ02_24 :=
  Dense.suffix (start := 24) (count := 6) qQ02_30 pQ02_24

private noncomputable def vQ02_18 : Nat :=
  sevenBlock! Q 10765 65 0 2 18 6 vQ02_24

private theorem pQ02_18 :
    Dense.pack ((Q.drop 18).take 6) 10765 65 0 2 vQ02_24 = vQ02_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_18 : Dense.pack (Q.drop 18) 10765 65 0 2 0 = vQ02_18 :=
  Dense.suffix (start := 18) (count := 6) qQ02_24 pQ02_18

private noncomputable def vQ02_12 : Nat :=
  sevenBlock! Q 10765 65 0 2 12 6 vQ02_18

private theorem pQ02_12 :
    Dense.pack ((Q.drop 12).take 6) 10765 65 0 2 vQ02_18 = vQ02_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_12 : Dense.pack (Q.drop 12) 10765 65 0 2 0 = vQ02_12 :=
  Dense.suffix (start := 12) (count := 6) qQ02_18 pQ02_12

private noncomputable def vQ02_6 : Nat :=
  sevenBlock! Q 10765 65 0 2 6 6 vQ02_12

private theorem pQ02_6 :
    Dense.pack ((Q.drop 6).take 6) 10765 65 0 2 vQ02_12 = vQ02_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_6 : Dense.pack (Q.drop 6) 10765 65 0 2 0 = vQ02_6 :=
  Dense.suffix (start := 6) (count := 6) qQ02_12 pQ02_6

private theorem pQ02_0 :
    Dense.pack (Q.take 6) 10765 65 0 2 vQ02_6 = result02 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_0 : Dense.pack Q 10765 65 0 2 0 = result02 :=
  Dense.first (count := 6) qQ02_6 pQ02_0

theorem verifyB02 : Dense.widePack P 10765 65 0 2 0 = Dense.widePack Q 10765 65 0 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP02_0,qQ02_0]

end Erdos699.Peaks.Eight.Ord0341.P194
