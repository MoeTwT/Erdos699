module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (3, 4) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP34_192 : Nat :=
  sevenBlock! P 10765 49 3 4 192 3 0

private theorem qP34_192 : Dense.pack (P.drop 192) 10765 49 3 4 0 = vP34_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP34_186 : Nat :=
  sevenBlock! P 10765 49 3 4 186 6 vP34_192

private theorem pP34_186 :
    Dense.pack ((P.drop 186).take 6) 10765 49 3 4 vP34_192 = vP34_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_186 : Dense.pack (P.drop 186) 10765 49 3 4 0 = vP34_186 :=
  Dense.suffix (start := 186) (count := 6) qP34_192 pP34_186

private noncomputable def vP34_180 : Nat :=
  sevenBlock! P 10765 49 3 4 180 6 vP34_186

private theorem pP34_180 :
    Dense.pack ((P.drop 180).take 6) 10765 49 3 4 vP34_186 = vP34_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_180 : Dense.pack (P.drop 180) 10765 49 3 4 0 = vP34_180 :=
  Dense.suffix (start := 180) (count := 6) qP34_186 pP34_180

private noncomputable def vP34_174 : Nat :=
  sevenBlock! P 10765 49 3 4 174 6 vP34_180

private theorem pP34_174 :
    Dense.pack ((P.drop 174).take 6) 10765 49 3 4 vP34_180 = vP34_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_174 : Dense.pack (P.drop 174) 10765 49 3 4 0 = vP34_174 :=
  Dense.suffix (start := 174) (count := 6) qP34_180 pP34_174

private noncomputable def vP34_168 : Nat :=
  sevenBlock! P 10765 49 3 4 168 6 vP34_174

private theorem pP34_168 :
    Dense.pack ((P.drop 168).take 6) 10765 49 3 4 vP34_174 = vP34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_168 : Dense.pack (P.drop 168) 10765 49 3 4 0 = vP34_168 :=
  Dense.suffix (start := 168) (count := 6) qP34_174 pP34_168

private noncomputable def vP34_162 : Nat :=
  sevenBlock! P 10765 49 3 4 162 6 vP34_168

private theorem pP34_162 :
    Dense.pack ((P.drop 162).take 6) 10765 49 3 4 vP34_168 = vP34_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_162 : Dense.pack (P.drop 162) 10765 49 3 4 0 = vP34_162 :=
  Dense.suffix (start := 162) (count := 6) qP34_168 pP34_162

private noncomputable def vP34_156 : Nat :=
  sevenBlock! P 10765 49 3 4 156 6 vP34_162

private theorem pP34_156 :
    Dense.pack ((P.drop 156).take 6) 10765 49 3 4 vP34_162 = vP34_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_156 : Dense.pack (P.drop 156) 10765 49 3 4 0 = vP34_156 :=
  Dense.suffix (start := 156) (count := 6) qP34_162 pP34_156

private noncomputable def vP34_150 : Nat :=
  sevenBlock! P 10765 49 3 4 150 6 vP34_156

private theorem pP34_150 :
    Dense.pack ((P.drop 150).take 6) 10765 49 3 4 vP34_156 = vP34_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_150 : Dense.pack (P.drop 150) 10765 49 3 4 0 = vP34_150 :=
  Dense.suffix (start := 150) (count := 6) qP34_156 pP34_150

private noncomputable def vP34_144 : Nat :=
  sevenBlock! P 10765 49 3 4 144 6 vP34_150

private theorem pP34_144 :
    Dense.pack ((P.drop 144).take 6) 10765 49 3 4 vP34_150 = vP34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_144 : Dense.pack (P.drop 144) 10765 49 3 4 0 = vP34_144 :=
  Dense.suffix (start := 144) (count := 6) qP34_150 pP34_144

private noncomputable def vP34_138 : Nat :=
  sevenBlock! P 10765 49 3 4 138 6 vP34_144

private theorem pP34_138 :
    Dense.pack ((P.drop 138).take 6) 10765 49 3 4 vP34_144 = vP34_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_138 : Dense.pack (P.drop 138) 10765 49 3 4 0 = vP34_138 :=
  Dense.suffix (start := 138) (count := 6) qP34_144 pP34_138

private noncomputable def vP34_132 : Nat :=
  sevenBlock! P 10765 49 3 4 132 6 vP34_138

private theorem pP34_132 :
    Dense.pack ((P.drop 132).take 6) 10765 49 3 4 vP34_138 = vP34_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_132 : Dense.pack (P.drop 132) 10765 49 3 4 0 = vP34_132 :=
  Dense.suffix (start := 132) (count := 6) qP34_138 pP34_132

private noncomputable def vP34_126 : Nat :=
  sevenBlock! P 10765 49 3 4 126 6 vP34_132

private theorem pP34_126 :
    Dense.pack ((P.drop 126).take 6) 10765 49 3 4 vP34_132 = vP34_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_126 : Dense.pack (P.drop 126) 10765 49 3 4 0 = vP34_126 :=
  Dense.suffix (start := 126) (count := 6) qP34_132 pP34_126

private noncomputable def vP34_120 : Nat :=
  sevenBlock! P 10765 49 3 4 120 6 vP34_126

private theorem pP34_120 :
    Dense.pack ((P.drop 120).take 6) 10765 49 3 4 vP34_126 = vP34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_120 : Dense.pack (P.drop 120) 10765 49 3 4 0 = vP34_120 :=
  Dense.suffix (start := 120) (count := 6) qP34_126 pP34_120

private noncomputable def vP34_114 : Nat :=
  sevenBlock! P 10765 49 3 4 114 6 vP34_120

private theorem pP34_114 :
    Dense.pack ((P.drop 114).take 6) 10765 49 3 4 vP34_120 = vP34_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_114 : Dense.pack (P.drop 114) 10765 49 3 4 0 = vP34_114 :=
  Dense.suffix (start := 114) (count := 6) qP34_120 pP34_114

private noncomputable def vP34_108 : Nat :=
  sevenBlock! P 10765 49 3 4 108 6 vP34_114

private theorem pP34_108 :
    Dense.pack ((P.drop 108).take 6) 10765 49 3 4 vP34_114 = vP34_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_108 : Dense.pack (P.drop 108) 10765 49 3 4 0 = vP34_108 :=
  Dense.suffix (start := 108) (count := 6) qP34_114 pP34_108

private noncomputable def vP34_102 : Nat :=
  sevenBlock! P 10765 49 3 4 102 6 vP34_108

private theorem pP34_102 :
    Dense.pack ((P.drop 102).take 6) 10765 49 3 4 vP34_108 = vP34_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_102 : Dense.pack (P.drop 102) 10765 49 3 4 0 = vP34_102 :=
  Dense.suffix (start := 102) (count := 6) qP34_108 pP34_102

private noncomputable def vP34_96 : Nat :=
  sevenBlock! P 10765 49 3 4 96 6 vP34_102

private theorem pP34_96 :
    Dense.pack ((P.drop 96).take 6) 10765 49 3 4 vP34_102 = vP34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_96 : Dense.pack (P.drop 96) 10765 49 3 4 0 = vP34_96 :=
  Dense.suffix (start := 96) (count := 6) qP34_102 pP34_96

private noncomputable def vP34_90 : Nat :=
  sevenBlock! P 10765 49 3 4 90 6 vP34_96

private theorem pP34_90 :
    Dense.pack ((P.drop 90).take 6) 10765 49 3 4 vP34_96 = vP34_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_90 : Dense.pack (P.drop 90) 10765 49 3 4 0 = vP34_90 :=
  Dense.suffix (start := 90) (count := 6) qP34_96 pP34_90

private noncomputable def vP34_84 : Nat :=
  sevenBlock! P 10765 49 3 4 84 6 vP34_90

private theorem pP34_84 :
    Dense.pack ((P.drop 84).take 6) 10765 49 3 4 vP34_90 = vP34_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_84 : Dense.pack (P.drop 84) 10765 49 3 4 0 = vP34_84 :=
  Dense.suffix (start := 84) (count := 6) qP34_90 pP34_84

private noncomputable def vP34_78 : Nat :=
  sevenBlock! P 10765 49 3 4 78 6 vP34_84

private theorem pP34_78 :
    Dense.pack ((P.drop 78).take 6) 10765 49 3 4 vP34_84 = vP34_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_78 : Dense.pack (P.drop 78) 10765 49 3 4 0 = vP34_78 :=
  Dense.suffix (start := 78) (count := 6) qP34_84 pP34_78

private noncomputable def vP34_72 : Nat :=
  sevenBlock! P 10765 49 3 4 72 6 vP34_78

private theorem pP34_72 :
    Dense.pack ((P.drop 72).take 6) 10765 49 3 4 vP34_78 = vP34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_72 : Dense.pack (P.drop 72) 10765 49 3 4 0 = vP34_72 :=
  Dense.suffix (start := 72) (count := 6) qP34_78 pP34_72

private noncomputable def vP34_66 : Nat :=
  sevenBlock! P 10765 49 3 4 66 6 vP34_72

private theorem pP34_66 :
    Dense.pack ((P.drop 66).take 6) 10765 49 3 4 vP34_72 = vP34_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_66 : Dense.pack (P.drop 66) 10765 49 3 4 0 = vP34_66 :=
  Dense.suffix (start := 66) (count := 6) qP34_72 pP34_66

private noncomputable def vP34_60 : Nat :=
  sevenBlock! P 10765 49 3 4 60 6 vP34_66

private theorem pP34_60 :
    Dense.pack ((P.drop 60).take 6) 10765 49 3 4 vP34_66 = vP34_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_60 : Dense.pack (P.drop 60) 10765 49 3 4 0 = vP34_60 :=
  Dense.suffix (start := 60) (count := 6) qP34_66 pP34_60

private noncomputable def vP34_54 : Nat :=
  sevenBlock! P 10765 49 3 4 54 6 vP34_60

private theorem pP34_54 :
    Dense.pack ((P.drop 54).take 6) 10765 49 3 4 vP34_60 = vP34_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_54 : Dense.pack (P.drop 54) 10765 49 3 4 0 = vP34_54 :=
  Dense.suffix (start := 54) (count := 6) qP34_60 pP34_54

private noncomputable def vP34_48 : Nat :=
  sevenBlock! P 10765 49 3 4 48 6 vP34_54

private theorem pP34_48 :
    Dense.pack ((P.drop 48).take 6) 10765 49 3 4 vP34_54 = vP34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_48 : Dense.pack (P.drop 48) 10765 49 3 4 0 = vP34_48 :=
  Dense.suffix (start := 48) (count := 6) qP34_54 pP34_48

private noncomputable def vP34_42 : Nat :=
  sevenBlock! P 10765 49 3 4 42 6 vP34_48

private theorem pP34_42 :
    Dense.pack ((P.drop 42).take 6) 10765 49 3 4 vP34_48 = vP34_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_42 : Dense.pack (P.drop 42) 10765 49 3 4 0 = vP34_42 :=
  Dense.suffix (start := 42) (count := 6) qP34_48 pP34_42

private noncomputable def vP34_36 : Nat :=
  sevenBlock! P 10765 49 3 4 36 6 vP34_42

private theorem pP34_36 :
    Dense.pack ((P.drop 36).take 6) 10765 49 3 4 vP34_42 = vP34_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_36 : Dense.pack (P.drop 36) 10765 49 3 4 0 = vP34_36 :=
  Dense.suffix (start := 36) (count := 6) qP34_42 pP34_36

private noncomputable def vP34_30 : Nat :=
  sevenBlock! P 10765 49 3 4 30 6 vP34_36

private theorem pP34_30 :
    Dense.pack ((P.drop 30).take 6) 10765 49 3 4 vP34_36 = vP34_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_30 : Dense.pack (P.drop 30) 10765 49 3 4 0 = vP34_30 :=
  Dense.suffix (start := 30) (count := 6) qP34_36 pP34_30

private noncomputable def vP34_24 : Nat :=
  sevenBlock! P 10765 49 3 4 24 6 vP34_30

private theorem pP34_24 :
    Dense.pack ((P.drop 24).take 6) 10765 49 3 4 vP34_30 = vP34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_24 : Dense.pack (P.drop 24) 10765 49 3 4 0 = vP34_24 :=
  Dense.suffix (start := 24) (count := 6) qP34_30 pP34_24

private noncomputable def vP34_18 : Nat :=
  sevenBlock! P 10765 49 3 4 18 6 vP34_24

private theorem pP34_18 :
    Dense.pack ((P.drop 18).take 6) 10765 49 3 4 vP34_24 = vP34_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_18 : Dense.pack (P.drop 18) 10765 49 3 4 0 = vP34_18 :=
  Dense.suffix (start := 18) (count := 6) qP34_24 pP34_18

private noncomputable def vP34_12 : Nat :=
  sevenBlock! P 10765 49 3 4 12 6 vP34_18

private theorem pP34_12 :
    Dense.pack ((P.drop 12).take 6) 10765 49 3 4 vP34_18 = vP34_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_12 : Dense.pack (P.drop 12) 10765 49 3 4 0 = vP34_12 :=
  Dense.suffix (start := 12) (count := 6) qP34_18 pP34_12

private noncomputable def vP34_6 : Nat :=
  sevenBlock! P 10765 49 3 4 6 6 vP34_12

private theorem pP34_6 :
    Dense.pack ((P.drop 6).take 6) 10765 49 3 4 vP34_12 = vP34_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_6 : Dense.pack (P.drop 6) 10765 49 3 4 0 = vP34_6 :=
  Dense.suffix (start := 6) (count := 6) qP34_12 pP34_6

private noncomputable def result34 : Nat :=
  sevenBlock! P 10765 49 3 4 0 6 vP34_6

private theorem pP34_0 :
    Dense.pack (P.take 6) 10765 49 3 4 vP34_6 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_0 : Dense.pack P 10765 49 3 4 0 = result34 :=
  Dense.first (count := 6) qP34_6 pP34_0

private noncomputable def vQ34_192 : Nat :=
  sevenBlock! Q 10765 49 3 4 192 3 0

private theorem qQ34_192 : Dense.pack (Q.drop 192) 10765 49 3 4 0 = vQ34_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ34_186 : Nat :=
  sevenBlock! Q 10765 49 3 4 186 6 vQ34_192

private theorem pQ34_186 :
    Dense.pack ((Q.drop 186).take 6) 10765 49 3 4 vQ34_192 = vQ34_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_186 : Dense.pack (Q.drop 186) 10765 49 3 4 0 = vQ34_186 :=
  Dense.suffix (start := 186) (count := 6) qQ34_192 pQ34_186

private noncomputable def vQ34_180 : Nat :=
  sevenBlock! Q 10765 49 3 4 180 6 vQ34_186

private theorem pQ34_180 :
    Dense.pack ((Q.drop 180).take 6) 10765 49 3 4 vQ34_186 = vQ34_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_180 : Dense.pack (Q.drop 180) 10765 49 3 4 0 = vQ34_180 :=
  Dense.suffix (start := 180) (count := 6) qQ34_186 pQ34_180

private noncomputable def vQ34_174 : Nat :=
  sevenBlock! Q 10765 49 3 4 174 6 vQ34_180

private theorem pQ34_174 :
    Dense.pack ((Q.drop 174).take 6) 10765 49 3 4 vQ34_180 = vQ34_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_174 : Dense.pack (Q.drop 174) 10765 49 3 4 0 = vQ34_174 :=
  Dense.suffix (start := 174) (count := 6) qQ34_180 pQ34_174

private noncomputable def vQ34_168 : Nat :=
  sevenBlock! Q 10765 49 3 4 168 6 vQ34_174

private theorem pQ34_168 :
    Dense.pack ((Q.drop 168).take 6) 10765 49 3 4 vQ34_174 = vQ34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_168 : Dense.pack (Q.drop 168) 10765 49 3 4 0 = vQ34_168 :=
  Dense.suffix (start := 168) (count := 6) qQ34_174 pQ34_168

private noncomputable def vQ34_162 : Nat :=
  sevenBlock! Q 10765 49 3 4 162 6 vQ34_168

private theorem pQ34_162 :
    Dense.pack ((Q.drop 162).take 6) 10765 49 3 4 vQ34_168 = vQ34_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_162 : Dense.pack (Q.drop 162) 10765 49 3 4 0 = vQ34_162 :=
  Dense.suffix (start := 162) (count := 6) qQ34_168 pQ34_162

private noncomputable def vQ34_156 : Nat :=
  sevenBlock! Q 10765 49 3 4 156 6 vQ34_162

private theorem pQ34_156 :
    Dense.pack ((Q.drop 156).take 6) 10765 49 3 4 vQ34_162 = vQ34_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_156 : Dense.pack (Q.drop 156) 10765 49 3 4 0 = vQ34_156 :=
  Dense.suffix (start := 156) (count := 6) qQ34_162 pQ34_156

private noncomputable def vQ34_150 : Nat :=
  sevenBlock! Q 10765 49 3 4 150 6 vQ34_156

private theorem pQ34_150 :
    Dense.pack ((Q.drop 150).take 6) 10765 49 3 4 vQ34_156 = vQ34_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_150 : Dense.pack (Q.drop 150) 10765 49 3 4 0 = vQ34_150 :=
  Dense.suffix (start := 150) (count := 6) qQ34_156 pQ34_150

private noncomputable def vQ34_144 : Nat :=
  sevenBlock! Q 10765 49 3 4 144 6 vQ34_150

private theorem pQ34_144 :
    Dense.pack ((Q.drop 144).take 6) 10765 49 3 4 vQ34_150 = vQ34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_144 : Dense.pack (Q.drop 144) 10765 49 3 4 0 = vQ34_144 :=
  Dense.suffix (start := 144) (count := 6) qQ34_150 pQ34_144

private noncomputable def vQ34_138 : Nat :=
  sevenBlock! Q 10765 49 3 4 138 6 vQ34_144

private theorem pQ34_138 :
    Dense.pack ((Q.drop 138).take 6) 10765 49 3 4 vQ34_144 = vQ34_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_138 : Dense.pack (Q.drop 138) 10765 49 3 4 0 = vQ34_138 :=
  Dense.suffix (start := 138) (count := 6) qQ34_144 pQ34_138

private noncomputable def vQ34_132 : Nat :=
  sevenBlock! Q 10765 49 3 4 132 6 vQ34_138

private theorem pQ34_132 :
    Dense.pack ((Q.drop 132).take 6) 10765 49 3 4 vQ34_138 = vQ34_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_132 : Dense.pack (Q.drop 132) 10765 49 3 4 0 = vQ34_132 :=
  Dense.suffix (start := 132) (count := 6) qQ34_138 pQ34_132

private noncomputable def vQ34_126 : Nat :=
  sevenBlock! Q 10765 49 3 4 126 6 vQ34_132

private theorem pQ34_126 :
    Dense.pack ((Q.drop 126).take 6) 10765 49 3 4 vQ34_132 = vQ34_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_126 : Dense.pack (Q.drop 126) 10765 49 3 4 0 = vQ34_126 :=
  Dense.suffix (start := 126) (count := 6) qQ34_132 pQ34_126

private noncomputable def vQ34_120 : Nat :=
  sevenBlock! Q 10765 49 3 4 120 6 vQ34_126

private theorem pQ34_120 :
    Dense.pack ((Q.drop 120).take 6) 10765 49 3 4 vQ34_126 = vQ34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_120 : Dense.pack (Q.drop 120) 10765 49 3 4 0 = vQ34_120 :=
  Dense.suffix (start := 120) (count := 6) qQ34_126 pQ34_120

private noncomputable def vQ34_114 : Nat :=
  sevenBlock! Q 10765 49 3 4 114 6 vQ34_120

private theorem pQ34_114 :
    Dense.pack ((Q.drop 114).take 6) 10765 49 3 4 vQ34_120 = vQ34_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_114 : Dense.pack (Q.drop 114) 10765 49 3 4 0 = vQ34_114 :=
  Dense.suffix (start := 114) (count := 6) qQ34_120 pQ34_114

private noncomputable def vQ34_108 : Nat :=
  sevenBlock! Q 10765 49 3 4 108 6 vQ34_114

private theorem pQ34_108 :
    Dense.pack ((Q.drop 108).take 6) 10765 49 3 4 vQ34_114 = vQ34_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_108 : Dense.pack (Q.drop 108) 10765 49 3 4 0 = vQ34_108 :=
  Dense.suffix (start := 108) (count := 6) qQ34_114 pQ34_108

private noncomputable def vQ34_102 : Nat :=
  sevenBlock! Q 10765 49 3 4 102 6 vQ34_108

private theorem pQ34_102 :
    Dense.pack ((Q.drop 102).take 6) 10765 49 3 4 vQ34_108 = vQ34_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_102 : Dense.pack (Q.drop 102) 10765 49 3 4 0 = vQ34_102 :=
  Dense.suffix (start := 102) (count := 6) qQ34_108 pQ34_102

private noncomputable def vQ34_96 : Nat :=
  sevenBlock! Q 10765 49 3 4 96 6 vQ34_102

private theorem pQ34_96 :
    Dense.pack ((Q.drop 96).take 6) 10765 49 3 4 vQ34_102 = vQ34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_96 : Dense.pack (Q.drop 96) 10765 49 3 4 0 = vQ34_96 :=
  Dense.suffix (start := 96) (count := 6) qQ34_102 pQ34_96

private noncomputable def vQ34_90 : Nat :=
  sevenBlock! Q 10765 49 3 4 90 6 vQ34_96

private theorem pQ34_90 :
    Dense.pack ((Q.drop 90).take 6) 10765 49 3 4 vQ34_96 = vQ34_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_90 : Dense.pack (Q.drop 90) 10765 49 3 4 0 = vQ34_90 :=
  Dense.suffix (start := 90) (count := 6) qQ34_96 pQ34_90

private noncomputable def vQ34_84 : Nat :=
  sevenBlock! Q 10765 49 3 4 84 6 vQ34_90

private theorem pQ34_84 :
    Dense.pack ((Q.drop 84).take 6) 10765 49 3 4 vQ34_90 = vQ34_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_84 : Dense.pack (Q.drop 84) 10765 49 3 4 0 = vQ34_84 :=
  Dense.suffix (start := 84) (count := 6) qQ34_90 pQ34_84

private noncomputable def vQ34_78 : Nat :=
  sevenBlock! Q 10765 49 3 4 78 6 vQ34_84

private theorem pQ34_78 :
    Dense.pack ((Q.drop 78).take 6) 10765 49 3 4 vQ34_84 = vQ34_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_78 : Dense.pack (Q.drop 78) 10765 49 3 4 0 = vQ34_78 :=
  Dense.suffix (start := 78) (count := 6) qQ34_84 pQ34_78

private noncomputable def vQ34_72 : Nat :=
  sevenBlock! Q 10765 49 3 4 72 6 vQ34_78

private theorem pQ34_72 :
    Dense.pack ((Q.drop 72).take 6) 10765 49 3 4 vQ34_78 = vQ34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_72 : Dense.pack (Q.drop 72) 10765 49 3 4 0 = vQ34_72 :=
  Dense.suffix (start := 72) (count := 6) qQ34_78 pQ34_72

private noncomputable def vQ34_66 : Nat :=
  sevenBlock! Q 10765 49 3 4 66 6 vQ34_72

private theorem pQ34_66 :
    Dense.pack ((Q.drop 66).take 6) 10765 49 3 4 vQ34_72 = vQ34_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_66 : Dense.pack (Q.drop 66) 10765 49 3 4 0 = vQ34_66 :=
  Dense.suffix (start := 66) (count := 6) qQ34_72 pQ34_66

private noncomputable def vQ34_60 : Nat :=
  sevenBlock! Q 10765 49 3 4 60 6 vQ34_66

private theorem pQ34_60 :
    Dense.pack ((Q.drop 60).take 6) 10765 49 3 4 vQ34_66 = vQ34_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_60 : Dense.pack (Q.drop 60) 10765 49 3 4 0 = vQ34_60 :=
  Dense.suffix (start := 60) (count := 6) qQ34_66 pQ34_60

private noncomputable def vQ34_54 : Nat :=
  sevenBlock! Q 10765 49 3 4 54 6 vQ34_60

private theorem pQ34_54 :
    Dense.pack ((Q.drop 54).take 6) 10765 49 3 4 vQ34_60 = vQ34_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_54 : Dense.pack (Q.drop 54) 10765 49 3 4 0 = vQ34_54 :=
  Dense.suffix (start := 54) (count := 6) qQ34_60 pQ34_54

private noncomputable def vQ34_48 : Nat :=
  sevenBlock! Q 10765 49 3 4 48 6 vQ34_54

private theorem pQ34_48 :
    Dense.pack ((Q.drop 48).take 6) 10765 49 3 4 vQ34_54 = vQ34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_48 : Dense.pack (Q.drop 48) 10765 49 3 4 0 = vQ34_48 :=
  Dense.suffix (start := 48) (count := 6) qQ34_54 pQ34_48

private noncomputable def vQ34_42 : Nat :=
  sevenBlock! Q 10765 49 3 4 42 6 vQ34_48

private theorem pQ34_42 :
    Dense.pack ((Q.drop 42).take 6) 10765 49 3 4 vQ34_48 = vQ34_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_42 : Dense.pack (Q.drop 42) 10765 49 3 4 0 = vQ34_42 :=
  Dense.suffix (start := 42) (count := 6) qQ34_48 pQ34_42

private noncomputable def vQ34_36 : Nat :=
  sevenBlock! Q 10765 49 3 4 36 6 vQ34_42

private theorem pQ34_36 :
    Dense.pack ((Q.drop 36).take 6) 10765 49 3 4 vQ34_42 = vQ34_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_36 : Dense.pack (Q.drop 36) 10765 49 3 4 0 = vQ34_36 :=
  Dense.suffix (start := 36) (count := 6) qQ34_42 pQ34_36

private noncomputable def vQ34_30 : Nat :=
  sevenBlock! Q 10765 49 3 4 30 6 vQ34_36

private theorem pQ34_30 :
    Dense.pack ((Q.drop 30).take 6) 10765 49 3 4 vQ34_36 = vQ34_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_30 : Dense.pack (Q.drop 30) 10765 49 3 4 0 = vQ34_30 :=
  Dense.suffix (start := 30) (count := 6) qQ34_36 pQ34_30

private noncomputable def vQ34_24 : Nat :=
  sevenBlock! Q 10765 49 3 4 24 6 vQ34_30

private theorem pQ34_24 :
    Dense.pack ((Q.drop 24).take 6) 10765 49 3 4 vQ34_30 = vQ34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_24 : Dense.pack (Q.drop 24) 10765 49 3 4 0 = vQ34_24 :=
  Dense.suffix (start := 24) (count := 6) qQ34_30 pQ34_24

private noncomputable def vQ34_18 : Nat :=
  sevenBlock! Q 10765 49 3 4 18 6 vQ34_24

private theorem pQ34_18 :
    Dense.pack ((Q.drop 18).take 6) 10765 49 3 4 vQ34_24 = vQ34_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_18 : Dense.pack (Q.drop 18) 10765 49 3 4 0 = vQ34_18 :=
  Dense.suffix (start := 18) (count := 6) qQ34_24 pQ34_18

private noncomputable def vQ34_12 : Nat :=
  sevenBlock! Q 10765 49 3 4 12 6 vQ34_18

private theorem pQ34_12 :
    Dense.pack ((Q.drop 12).take 6) 10765 49 3 4 vQ34_18 = vQ34_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_12 : Dense.pack (Q.drop 12) 10765 49 3 4 0 = vQ34_12 :=
  Dense.suffix (start := 12) (count := 6) qQ34_18 pQ34_12

private noncomputable def vQ34_6 : Nat :=
  sevenBlock! Q 10765 49 3 4 6 6 vQ34_12

private theorem pQ34_6 :
    Dense.pack ((Q.drop 6).take 6) 10765 49 3 4 vQ34_12 = vQ34_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_6 : Dense.pack (Q.drop 6) 10765 49 3 4 0 = vQ34_6 :=
  Dense.suffix (start := 6) (count := 6) qQ34_12 pQ34_6

private theorem pQ34_0 :
    Dense.pack (Q.take 6) 10765 49 3 4 vQ34_6 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_0 : Dense.pack Q 10765 49 3 4 0 = result34 :=
  Dense.first (count := 6) qQ34_6 pQ34_0

theorem verifyB34 : Dense.widePack P 10765 49 3 4 0 = Dense.widePack Q 10765 49 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP34_0,qQ34_0]

end Erdos699.Peaks.Eight.Ord0341.P194
