module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (4, 3) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP43_192 : Nat :=
  sevenBlock! P 10765 49 4 3 192 3 0

private theorem qP43_192 : Dense.pack (P.drop 192) 10765 49 4 3 0 = vP43_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP43_186 : Nat :=
  sevenBlock! P 10765 49 4 3 186 6 vP43_192

private theorem pP43_186 :
    Dense.pack ((P.drop 186).take 6) 10765 49 4 3 vP43_192 = vP43_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_186 : Dense.pack (P.drop 186) 10765 49 4 3 0 = vP43_186 :=
  Dense.suffix (start := 186) (count := 6) qP43_192 pP43_186

private noncomputable def vP43_180 : Nat :=
  sevenBlock! P 10765 49 4 3 180 6 vP43_186

private theorem pP43_180 :
    Dense.pack ((P.drop 180).take 6) 10765 49 4 3 vP43_186 = vP43_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_180 : Dense.pack (P.drop 180) 10765 49 4 3 0 = vP43_180 :=
  Dense.suffix (start := 180) (count := 6) qP43_186 pP43_180

private noncomputable def vP43_174 : Nat :=
  sevenBlock! P 10765 49 4 3 174 6 vP43_180

private theorem pP43_174 :
    Dense.pack ((P.drop 174).take 6) 10765 49 4 3 vP43_180 = vP43_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_174 : Dense.pack (P.drop 174) 10765 49 4 3 0 = vP43_174 :=
  Dense.suffix (start := 174) (count := 6) qP43_180 pP43_174

private noncomputable def vP43_168 : Nat :=
  sevenBlock! P 10765 49 4 3 168 6 vP43_174

private theorem pP43_168 :
    Dense.pack ((P.drop 168).take 6) 10765 49 4 3 vP43_174 = vP43_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_168 : Dense.pack (P.drop 168) 10765 49 4 3 0 = vP43_168 :=
  Dense.suffix (start := 168) (count := 6) qP43_174 pP43_168

private noncomputable def vP43_162 : Nat :=
  sevenBlock! P 10765 49 4 3 162 6 vP43_168

private theorem pP43_162 :
    Dense.pack ((P.drop 162).take 6) 10765 49 4 3 vP43_168 = vP43_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_162 : Dense.pack (P.drop 162) 10765 49 4 3 0 = vP43_162 :=
  Dense.suffix (start := 162) (count := 6) qP43_168 pP43_162

private noncomputable def vP43_156 : Nat :=
  sevenBlock! P 10765 49 4 3 156 6 vP43_162

private theorem pP43_156 :
    Dense.pack ((P.drop 156).take 6) 10765 49 4 3 vP43_162 = vP43_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_156 : Dense.pack (P.drop 156) 10765 49 4 3 0 = vP43_156 :=
  Dense.suffix (start := 156) (count := 6) qP43_162 pP43_156

private noncomputable def vP43_150 : Nat :=
  sevenBlock! P 10765 49 4 3 150 6 vP43_156

private theorem pP43_150 :
    Dense.pack ((P.drop 150).take 6) 10765 49 4 3 vP43_156 = vP43_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_150 : Dense.pack (P.drop 150) 10765 49 4 3 0 = vP43_150 :=
  Dense.suffix (start := 150) (count := 6) qP43_156 pP43_150

private noncomputable def vP43_144 : Nat :=
  sevenBlock! P 10765 49 4 3 144 6 vP43_150

private theorem pP43_144 :
    Dense.pack ((P.drop 144).take 6) 10765 49 4 3 vP43_150 = vP43_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_144 : Dense.pack (P.drop 144) 10765 49 4 3 0 = vP43_144 :=
  Dense.suffix (start := 144) (count := 6) qP43_150 pP43_144

private noncomputable def vP43_138 : Nat :=
  sevenBlock! P 10765 49 4 3 138 6 vP43_144

private theorem pP43_138 :
    Dense.pack ((P.drop 138).take 6) 10765 49 4 3 vP43_144 = vP43_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_138 : Dense.pack (P.drop 138) 10765 49 4 3 0 = vP43_138 :=
  Dense.suffix (start := 138) (count := 6) qP43_144 pP43_138

private noncomputable def vP43_132 : Nat :=
  sevenBlock! P 10765 49 4 3 132 6 vP43_138

private theorem pP43_132 :
    Dense.pack ((P.drop 132).take 6) 10765 49 4 3 vP43_138 = vP43_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_132 : Dense.pack (P.drop 132) 10765 49 4 3 0 = vP43_132 :=
  Dense.suffix (start := 132) (count := 6) qP43_138 pP43_132

private noncomputable def vP43_126 : Nat :=
  sevenBlock! P 10765 49 4 3 126 6 vP43_132

private theorem pP43_126 :
    Dense.pack ((P.drop 126).take 6) 10765 49 4 3 vP43_132 = vP43_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_126 : Dense.pack (P.drop 126) 10765 49 4 3 0 = vP43_126 :=
  Dense.suffix (start := 126) (count := 6) qP43_132 pP43_126

private noncomputable def vP43_120 : Nat :=
  sevenBlock! P 10765 49 4 3 120 6 vP43_126

private theorem pP43_120 :
    Dense.pack ((P.drop 120).take 6) 10765 49 4 3 vP43_126 = vP43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_120 : Dense.pack (P.drop 120) 10765 49 4 3 0 = vP43_120 :=
  Dense.suffix (start := 120) (count := 6) qP43_126 pP43_120

private noncomputable def vP43_114 : Nat :=
  sevenBlock! P 10765 49 4 3 114 6 vP43_120

private theorem pP43_114 :
    Dense.pack ((P.drop 114).take 6) 10765 49 4 3 vP43_120 = vP43_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_114 : Dense.pack (P.drop 114) 10765 49 4 3 0 = vP43_114 :=
  Dense.suffix (start := 114) (count := 6) qP43_120 pP43_114

private noncomputable def vP43_108 : Nat :=
  sevenBlock! P 10765 49 4 3 108 6 vP43_114

private theorem pP43_108 :
    Dense.pack ((P.drop 108).take 6) 10765 49 4 3 vP43_114 = vP43_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_108 : Dense.pack (P.drop 108) 10765 49 4 3 0 = vP43_108 :=
  Dense.suffix (start := 108) (count := 6) qP43_114 pP43_108

private noncomputable def vP43_102 : Nat :=
  sevenBlock! P 10765 49 4 3 102 6 vP43_108

private theorem pP43_102 :
    Dense.pack ((P.drop 102).take 6) 10765 49 4 3 vP43_108 = vP43_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_102 : Dense.pack (P.drop 102) 10765 49 4 3 0 = vP43_102 :=
  Dense.suffix (start := 102) (count := 6) qP43_108 pP43_102

private noncomputable def vP43_96 : Nat :=
  sevenBlock! P 10765 49 4 3 96 6 vP43_102

private theorem pP43_96 :
    Dense.pack ((P.drop 96).take 6) 10765 49 4 3 vP43_102 = vP43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_96 : Dense.pack (P.drop 96) 10765 49 4 3 0 = vP43_96 :=
  Dense.suffix (start := 96) (count := 6) qP43_102 pP43_96

private noncomputable def vP43_90 : Nat :=
  sevenBlock! P 10765 49 4 3 90 6 vP43_96

private theorem pP43_90 :
    Dense.pack ((P.drop 90).take 6) 10765 49 4 3 vP43_96 = vP43_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_90 : Dense.pack (P.drop 90) 10765 49 4 3 0 = vP43_90 :=
  Dense.suffix (start := 90) (count := 6) qP43_96 pP43_90

private noncomputable def vP43_84 : Nat :=
  sevenBlock! P 10765 49 4 3 84 6 vP43_90

private theorem pP43_84 :
    Dense.pack ((P.drop 84).take 6) 10765 49 4 3 vP43_90 = vP43_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_84 : Dense.pack (P.drop 84) 10765 49 4 3 0 = vP43_84 :=
  Dense.suffix (start := 84) (count := 6) qP43_90 pP43_84

private noncomputable def vP43_78 : Nat :=
  sevenBlock! P 10765 49 4 3 78 6 vP43_84

private theorem pP43_78 :
    Dense.pack ((P.drop 78).take 6) 10765 49 4 3 vP43_84 = vP43_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_78 : Dense.pack (P.drop 78) 10765 49 4 3 0 = vP43_78 :=
  Dense.suffix (start := 78) (count := 6) qP43_84 pP43_78

private noncomputable def vP43_72 : Nat :=
  sevenBlock! P 10765 49 4 3 72 6 vP43_78

private theorem pP43_72 :
    Dense.pack ((P.drop 72).take 6) 10765 49 4 3 vP43_78 = vP43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_72 : Dense.pack (P.drop 72) 10765 49 4 3 0 = vP43_72 :=
  Dense.suffix (start := 72) (count := 6) qP43_78 pP43_72

private noncomputable def vP43_66 : Nat :=
  sevenBlock! P 10765 49 4 3 66 6 vP43_72

private theorem pP43_66 :
    Dense.pack ((P.drop 66).take 6) 10765 49 4 3 vP43_72 = vP43_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_66 : Dense.pack (P.drop 66) 10765 49 4 3 0 = vP43_66 :=
  Dense.suffix (start := 66) (count := 6) qP43_72 pP43_66

private noncomputable def vP43_60 : Nat :=
  sevenBlock! P 10765 49 4 3 60 6 vP43_66

private theorem pP43_60 :
    Dense.pack ((P.drop 60).take 6) 10765 49 4 3 vP43_66 = vP43_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_60 : Dense.pack (P.drop 60) 10765 49 4 3 0 = vP43_60 :=
  Dense.suffix (start := 60) (count := 6) qP43_66 pP43_60

private noncomputable def vP43_54 : Nat :=
  sevenBlock! P 10765 49 4 3 54 6 vP43_60

private theorem pP43_54 :
    Dense.pack ((P.drop 54).take 6) 10765 49 4 3 vP43_60 = vP43_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_54 : Dense.pack (P.drop 54) 10765 49 4 3 0 = vP43_54 :=
  Dense.suffix (start := 54) (count := 6) qP43_60 pP43_54

private noncomputable def vP43_48 : Nat :=
  sevenBlock! P 10765 49 4 3 48 6 vP43_54

private theorem pP43_48 :
    Dense.pack ((P.drop 48).take 6) 10765 49 4 3 vP43_54 = vP43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_48 : Dense.pack (P.drop 48) 10765 49 4 3 0 = vP43_48 :=
  Dense.suffix (start := 48) (count := 6) qP43_54 pP43_48

private noncomputable def vP43_42 : Nat :=
  sevenBlock! P 10765 49 4 3 42 6 vP43_48

private theorem pP43_42 :
    Dense.pack ((P.drop 42).take 6) 10765 49 4 3 vP43_48 = vP43_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_42 : Dense.pack (P.drop 42) 10765 49 4 3 0 = vP43_42 :=
  Dense.suffix (start := 42) (count := 6) qP43_48 pP43_42

private noncomputable def vP43_36 : Nat :=
  sevenBlock! P 10765 49 4 3 36 6 vP43_42

private theorem pP43_36 :
    Dense.pack ((P.drop 36).take 6) 10765 49 4 3 vP43_42 = vP43_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_36 : Dense.pack (P.drop 36) 10765 49 4 3 0 = vP43_36 :=
  Dense.suffix (start := 36) (count := 6) qP43_42 pP43_36

private noncomputable def vP43_30 : Nat :=
  sevenBlock! P 10765 49 4 3 30 6 vP43_36

private theorem pP43_30 :
    Dense.pack ((P.drop 30).take 6) 10765 49 4 3 vP43_36 = vP43_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_30 : Dense.pack (P.drop 30) 10765 49 4 3 0 = vP43_30 :=
  Dense.suffix (start := 30) (count := 6) qP43_36 pP43_30

private noncomputable def vP43_24 : Nat :=
  sevenBlock! P 10765 49 4 3 24 6 vP43_30

private theorem pP43_24 :
    Dense.pack ((P.drop 24).take 6) 10765 49 4 3 vP43_30 = vP43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_24 : Dense.pack (P.drop 24) 10765 49 4 3 0 = vP43_24 :=
  Dense.suffix (start := 24) (count := 6) qP43_30 pP43_24

private noncomputable def vP43_18 : Nat :=
  sevenBlock! P 10765 49 4 3 18 6 vP43_24

private theorem pP43_18 :
    Dense.pack ((P.drop 18).take 6) 10765 49 4 3 vP43_24 = vP43_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_18 : Dense.pack (P.drop 18) 10765 49 4 3 0 = vP43_18 :=
  Dense.suffix (start := 18) (count := 6) qP43_24 pP43_18

private noncomputable def vP43_12 : Nat :=
  sevenBlock! P 10765 49 4 3 12 6 vP43_18

private theorem pP43_12 :
    Dense.pack ((P.drop 12).take 6) 10765 49 4 3 vP43_18 = vP43_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_12 : Dense.pack (P.drop 12) 10765 49 4 3 0 = vP43_12 :=
  Dense.suffix (start := 12) (count := 6) qP43_18 pP43_12

private noncomputable def vP43_6 : Nat :=
  sevenBlock! P 10765 49 4 3 6 6 vP43_12

private theorem pP43_6 :
    Dense.pack ((P.drop 6).take 6) 10765 49 4 3 vP43_12 = vP43_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_6 : Dense.pack (P.drop 6) 10765 49 4 3 0 = vP43_6 :=
  Dense.suffix (start := 6) (count := 6) qP43_12 pP43_6

private noncomputable def result43 : Nat :=
  sevenBlock! P 10765 49 4 3 0 6 vP43_6

private theorem pP43_0 :
    Dense.pack (P.take 6) 10765 49 4 3 vP43_6 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_0 : Dense.pack P 10765 49 4 3 0 = result43 :=
  Dense.first (count := 6) qP43_6 pP43_0

private noncomputable def vQ43_192 : Nat :=
  sevenBlock! Q 10765 49 4 3 192 3 0

private theorem qQ43_192 : Dense.pack (Q.drop 192) 10765 49 4 3 0 = vQ43_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ43_186 : Nat :=
  sevenBlock! Q 10765 49 4 3 186 6 vQ43_192

private theorem pQ43_186 :
    Dense.pack ((Q.drop 186).take 6) 10765 49 4 3 vQ43_192 = vQ43_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_186 : Dense.pack (Q.drop 186) 10765 49 4 3 0 = vQ43_186 :=
  Dense.suffix (start := 186) (count := 6) qQ43_192 pQ43_186

private noncomputable def vQ43_180 : Nat :=
  sevenBlock! Q 10765 49 4 3 180 6 vQ43_186

private theorem pQ43_180 :
    Dense.pack ((Q.drop 180).take 6) 10765 49 4 3 vQ43_186 = vQ43_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_180 : Dense.pack (Q.drop 180) 10765 49 4 3 0 = vQ43_180 :=
  Dense.suffix (start := 180) (count := 6) qQ43_186 pQ43_180

private noncomputable def vQ43_174 : Nat :=
  sevenBlock! Q 10765 49 4 3 174 6 vQ43_180

private theorem pQ43_174 :
    Dense.pack ((Q.drop 174).take 6) 10765 49 4 3 vQ43_180 = vQ43_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_174 : Dense.pack (Q.drop 174) 10765 49 4 3 0 = vQ43_174 :=
  Dense.suffix (start := 174) (count := 6) qQ43_180 pQ43_174

private noncomputable def vQ43_168 : Nat :=
  sevenBlock! Q 10765 49 4 3 168 6 vQ43_174

private theorem pQ43_168 :
    Dense.pack ((Q.drop 168).take 6) 10765 49 4 3 vQ43_174 = vQ43_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_168 : Dense.pack (Q.drop 168) 10765 49 4 3 0 = vQ43_168 :=
  Dense.suffix (start := 168) (count := 6) qQ43_174 pQ43_168

private noncomputable def vQ43_162 : Nat :=
  sevenBlock! Q 10765 49 4 3 162 6 vQ43_168

private theorem pQ43_162 :
    Dense.pack ((Q.drop 162).take 6) 10765 49 4 3 vQ43_168 = vQ43_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_162 : Dense.pack (Q.drop 162) 10765 49 4 3 0 = vQ43_162 :=
  Dense.suffix (start := 162) (count := 6) qQ43_168 pQ43_162

private noncomputable def vQ43_156 : Nat :=
  sevenBlock! Q 10765 49 4 3 156 6 vQ43_162

private theorem pQ43_156 :
    Dense.pack ((Q.drop 156).take 6) 10765 49 4 3 vQ43_162 = vQ43_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_156 : Dense.pack (Q.drop 156) 10765 49 4 3 0 = vQ43_156 :=
  Dense.suffix (start := 156) (count := 6) qQ43_162 pQ43_156

private noncomputable def vQ43_150 : Nat :=
  sevenBlock! Q 10765 49 4 3 150 6 vQ43_156

private theorem pQ43_150 :
    Dense.pack ((Q.drop 150).take 6) 10765 49 4 3 vQ43_156 = vQ43_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_150 : Dense.pack (Q.drop 150) 10765 49 4 3 0 = vQ43_150 :=
  Dense.suffix (start := 150) (count := 6) qQ43_156 pQ43_150

private noncomputable def vQ43_144 : Nat :=
  sevenBlock! Q 10765 49 4 3 144 6 vQ43_150

private theorem pQ43_144 :
    Dense.pack ((Q.drop 144).take 6) 10765 49 4 3 vQ43_150 = vQ43_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_144 : Dense.pack (Q.drop 144) 10765 49 4 3 0 = vQ43_144 :=
  Dense.suffix (start := 144) (count := 6) qQ43_150 pQ43_144

private noncomputable def vQ43_138 : Nat :=
  sevenBlock! Q 10765 49 4 3 138 6 vQ43_144

private theorem pQ43_138 :
    Dense.pack ((Q.drop 138).take 6) 10765 49 4 3 vQ43_144 = vQ43_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_138 : Dense.pack (Q.drop 138) 10765 49 4 3 0 = vQ43_138 :=
  Dense.suffix (start := 138) (count := 6) qQ43_144 pQ43_138

private noncomputable def vQ43_132 : Nat :=
  sevenBlock! Q 10765 49 4 3 132 6 vQ43_138

private theorem pQ43_132 :
    Dense.pack ((Q.drop 132).take 6) 10765 49 4 3 vQ43_138 = vQ43_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_132 : Dense.pack (Q.drop 132) 10765 49 4 3 0 = vQ43_132 :=
  Dense.suffix (start := 132) (count := 6) qQ43_138 pQ43_132

private noncomputable def vQ43_126 : Nat :=
  sevenBlock! Q 10765 49 4 3 126 6 vQ43_132

private theorem pQ43_126 :
    Dense.pack ((Q.drop 126).take 6) 10765 49 4 3 vQ43_132 = vQ43_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_126 : Dense.pack (Q.drop 126) 10765 49 4 3 0 = vQ43_126 :=
  Dense.suffix (start := 126) (count := 6) qQ43_132 pQ43_126

private noncomputable def vQ43_120 : Nat :=
  sevenBlock! Q 10765 49 4 3 120 6 vQ43_126

private theorem pQ43_120 :
    Dense.pack ((Q.drop 120).take 6) 10765 49 4 3 vQ43_126 = vQ43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_120 : Dense.pack (Q.drop 120) 10765 49 4 3 0 = vQ43_120 :=
  Dense.suffix (start := 120) (count := 6) qQ43_126 pQ43_120

private noncomputable def vQ43_114 : Nat :=
  sevenBlock! Q 10765 49 4 3 114 6 vQ43_120

private theorem pQ43_114 :
    Dense.pack ((Q.drop 114).take 6) 10765 49 4 3 vQ43_120 = vQ43_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_114 : Dense.pack (Q.drop 114) 10765 49 4 3 0 = vQ43_114 :=
  Dense.suffix (start := 114) (count := 6) qQ43_120 pQ43_114

private noncomputable def vQ43_108 : Nat :=
  sevenBlock! Q 10765 49 4 3 108 6 vQ43_114

private theorem pQ43_108 :
    Dense.pack ((Q.drop 108).take 6) 10765 49 4 3 vQ43_114 = vQ43_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_108 : Dense.pack (Q.drop 108) 10765 49 4 3 0 = vQ43_108 :=
  Dense.suffix (start := 108) (count := 6) qQ43_114 pQ43_108

private noncomputable def vQ43_102 : Nat :=
  sevenBlock! Q 10765 49 4 3 102 6 vQ43_108

private theorem pQ43_102 :
    Dense.pack ((Q.drop 102).take 6) 10765 49 4 3 vQ43_108 = vQ43_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_102 : Dense.pack (Q.drop 102) 10765 49 4 3 0 = vQ43_102 :=
  Dense.suffix (start := 102) (count := 6) qQ43_108 pQ43_102

private noncomputable def vQ43_96 : Nat :=
  sevenBlock! Q 10765 49 4 3 96 6 vQ43_102

private theorem pQ43_96 :
    Dense.pack ((Q.drop 96).take 6) 10765 49 4 3 vQ43_102 = vQ43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_96 : Dense.pack (Q.drop 96) 10765 49 4 3 0 = vQ43_96 :=
  Dense.suffix (start := 96) (count := 6) qQ43_102 pQ43_96

private noncomputable def vQ43_90 : Nat :=
  sevenBlock! Q 10765 49 4 3 90 6 vQ43_96

private theorem pQ43_90 :
    Dense.pack ((Q.drop 90).take 6) 10765 49 4 3 vQ43_96 = vQ43_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_90 : Dense.pack (Q.drop 90) 10765 49 4 3 0 = vQ43_90 :=
  Dense.suffix (start := 90) (count := 6) qQ43_96 pQ43_90

private noncomputable def vQ43_84 : Nat :=
  sevenBlock! Q 10765 49 4 3 84 6 vQ43_90

private theorem pQ43_84 :
    Dense.pack ((Q.drop 84).take 6) 10765 49 4 3 vQ43_90 = vQ43_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_84 : Dense.pack (Q.drop 84) 10765 49 4 3 0 = vQ43_84 :=
  Dense.suffix (start := 84) (count := 6) qQ43_90 pQ43_84

private noncomputable def vQ43_78 : Nat :=
  sevenBlock! Q 10765 49 4 3 78 6 vQ43_84

private theorem pQ43_78 :
    Dense.pack ((Q.drop 78).take 6) 10765 49 4 3 vQ43_84 = vQ43_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_78 : Dense.pack (Q.drop 78) 10765 49 4 3 0 = vQ43_78 :=
  Dense.suffix (start := 78) (count := 6) qQ43_84 pQ43_78

private noncomputable def vQ43_72 : Nat :=
  sevenBlock! Q 10765 49 4 3 72 6 vQ43_78

private theorem pQ43_72 :
    Dense.pack ((Q.drop 72).take 6) 10765 49 4 3 vQ43_78 = vQ43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_72 : Dense.pack (Q.drop 72) 10765 49 4 3 0 = vQ43_72 :=
  Dense.suffix (start := 72) (count := 6) qQ43_78 pQ43_72

private noncomputable def vQ43_66 : Nat :=
  sevenBlock! Q 10765 49 4 3 66 6 vQ43_72

private theorem pQ43_66 :
    Dense.pack ((Q.drop 66).take 6) 10765 49 4 3 vQ43_72 = vQ43_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_66 : Dense.pack (Q.drop 66) 10765 49 4 3 0 = vQ43_66 :=
  Dense.suffix (start := 66) (count := 6) qQ43_72 pQ43_66

private noncomputable def vQ43_60 : Nat :=
  sevenBlock! Q 10765 49 4 3 60 6 vQ43_66

private theorem pQ43_60 :
    Dense.pack ((Q.drop 60).take 6) 10765 49 4 3 vQ43_66 = vQ43_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_60 : Dense.pack (Q.drop 60) 10765 49 4 3 0 = vQ43_60 :=
  Dense.suffix (start := 60) (count := 6) qQ43_66 pQ43_60

private noncomputable def vQ43_54 : Nat :=
  sevenBlock! Q 10765 49 4 3 54 6 vQ43_60

private theorem pQ43_54 :
    Dense.pack ((Q.drop 54).take 6) 10765 49 4 3 vQ43_60 = vQ43_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_54 : Dense.pack (Q.drop 54) 10765 49 4 3 0 = vQ43_54 :=
  Dense.suffix (start := 54) (count := 6) qQ43_60 pQ43_54

private noncomputable def vQ43_48 : Nat :=
  sevenBlock! Q 10765 49 4 3 48 6 vQ43_54

private theorem pQ43_48 :
    Dense.pack ((Q.drop 48).take 6) 10765 49 4 3 vQ43_54 = vQ43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_48 : Dense.pack (Q.drop 48) 10765 49 4 3 0 = vQ43_48 :=
  Dense.suffix (start := 48) (count := 6) qQ43_54 pQ43_48

private noncomputable def vQ43_42 : Nat :=
  sevenBlock! Q 10765 49 4 3 42 6 vQ43_48

private theorem pQ43_42 :
    Dense.pack ((Q.drop 42).take 6) 10765 49 4 3 vQ43_48 = vQ43_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_42 : Dense.pack (Q.drop 42) 10765 49 4 3 0 = vQ43_42 :=
  Dense.suffix (start := 42) (count := 6) qQ43_48 pQ43_42

private noncomputable def vQ43_36 : Nat :=
  sevenBlock! Q 10765 49 4 3 36 6 vQ43_42

private theorem pQ43_36 :
    Dense.pack ((Q.drop 36).take 6) 10765 49 4 3 vQ43_42 = vQ43_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_36 : Dense.pack (Q.drop 36) 10765 49 4 3 0 = vQ43_36 :=
  Dense.suffix (start := 36) (count := 6) qQ43_42 pQ43_36

private noncomputable def vQ43_30 : Nat :=
  sevenBlock! Q 10765 49 4 3 30 6 vQ43_36

private theorem pQ43_30 :
    Dense.pack ((Q.drop 30).take 6) 10765 49 4 3 vQ43_36 = vQ43_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_30 : Dense.pack (Q.drop 30) 10765 49 4 3 0 = vQ43_30 :=
  Dense.suffix (start := 30) (count := 6) qQ43_36 pQ43_30

private noncomputable def vQ43_24 : Nat :=
  sevenBlock! Q 10765 49 4 3 24 6 vQ43_30

private theorem pQ43_24 :
    Dense.pack ((Q.drop 24).take 6) 10765 49 4 3 vQ43_30 = vQ43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_24 : Dense.pack (Q.drop 24) 10765 49 4 3 0 = vQ43_24 :=
  Dense.suffix (start := 24) (count := 6) qQ43_30 pQ43_24

private noncomputable def vQ43_18 : Nat :=
  sevenBlock! Q 10765 49 4 3 18 6 vQ43_24

private theorem pQ43_18 :
    Dense.pack ((Q.drop 18).take 6) 10765 49 4 3 vQ43_24 = vQ43_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_18 : Dense.pack (Q.drop 18) 10765 49 4 3 0 = vQ43_18 :=
  Dense.suffix (start := 18) (count := 6) qQ43_24 pQ43_18

private noncomputable def vQ43_12 : Nat :=
  sevenBlock! Q 10765 49 4 3 12 6 vQ43_18

private theorem pQ43_12 :
    Dense.pack ((Q.drop 12).take 6) 10765 49 4 3 vQ43_18 = vQ43_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_12 : Dense.pack (Q.drop 12) 10765 49 4 3 0 = vQ43_12 :=
  Dense.suffix (start := 12) (count := 6) qQ43_18 pQ43_12

private noncomputable def vQ43_6 : Nat :=
  sevenBlock! Q 10765 49 4 3 6 6 vQ43_12

private theorem pQ43_6 :
    Dense.pack ((Q.drop 6).take 6) 10765 49 4 3 vQ43_12 = vQ43_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_6 : Dense.pack (Q.drop 6) 10765 49 4 3 0 = vQ43_6 :=
  Dense.suffix (start := 6) (count := 6) qQ43_12 pQ43_6

private theorem pQ43_0 :
    Dense.pack (Q.take 6) 10765 49 4 3 vQ43_6 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_0 : Dense.pack Q 10765 49 4 3 0 = result43 :=
  Dense.first (count := 6) qQ43_6 pQ43_0

theorem verifyB43 : Dense.widePack P 10765 49 4 3 0 = Dense.widePack Q 10765 49 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP43_0,qQ43_0]

end Erdos699.Peaks.Eight.Ord0341.P194
