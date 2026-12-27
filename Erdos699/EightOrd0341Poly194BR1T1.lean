module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (1, 1) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP11_192 : Nat :=
  sevenBlock! P 10765 63 1 1 192 3 0

private theorem qP11_192 : Dense.pack (P.drop 192) 10765 63 1 1 0 = vP11_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP11_186 : Nat :=
  sevenBlock! P 10765 63 1 1 186 6 vP11_192

private theorem pP11_186 :
    Dense.pack ((P.drop 186).take 6) 10765 63 1 1 vP11_192 = vP11_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_186 : Dense.pack (P.drop 186) 10765 63 1 1 0 = vP11_186 :=
  Dense.suffix (start := 186) (count := 6) qP11_192 pP11_186

private noncomputable def vP11_180 : Nat :=
  sevenBlock! P 10765 63 1 1 180 6 vP11_186

private theorem pP11_180 :
    Dense.pack ((P.drop 180).take 6) 10765 63 1 1 vP11_186 = vP11_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_180 : Dense.pack (P.drop 180) 10765 63 1 1 0 = vP11_180 :=
  Dense.suffix (start := 180) (count := 6) qP11_186 pP11_180

private noncomputable def vP11_174 : Nat :=
  sevenBlock! P 10765 63 1 1 174 6 vP11_180

private theorem pP11_174 :
    Dense.pack ((P.drop 174).take 6) 10765 63 1 1 vP11_180 = vP11_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_174 : Dense.pack (P.drop 174) 10765 63 1 1 0 = vP11_174 :=
  Dense.suffix (start := 174) (count := 6) qP11_180 pP11_174

private noncomputable def vP11_168 : Nat :=
  sevenBlock! P 10765 63 1 1 168 6 vP11_174

private theorem pP11_168 :
    Dense.pack ((P.drop 168).take 6) 10765 63 1 1 vP11_174 = vP11_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_168 : Dense.pack (P.drop 168) 10765 63 1 1 0 = vP11_168 :=
  Dense.suffix (start := 168) (count := 6) qP11_174 pP11_168

private noncomputable def vP11_162 : Nat :=
  sevenBlock! P 10765 63 1 1 162 6 vP11_168

private theorem pP11_162 :
    Dense.pack ((P.drop 162).take 6) 10765 63 1 1 vP11_168 = vP11_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_162 : Dense.pack (P.drop 162) 10765 63 1 1 0 = vP11_162 :=
  Dense.suffix (start := 162) (count := 6) qP11_168 pP11_162

private noncomputable def vP11_156 : Nat :=
  sevenBlock! P 10765 63 1 1 156 6 vP11_162

private theorem pP11_156 :
    Dense.pack ((P.drop 156).take 6) 10765 63 1 1 vP11_162 = vP11_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_156 : Dense.pack (P.drop 156) 10765 63 1 1 0 = vP11_156 :=
  Dense.suffix (start := 156) (count := 6) qP11_162 pP11_156

private noncomputable def vP11_150 : Nat :=
  sevenBlock! P 10765 63 1 1 150 6 vP11_156

private theorem pP11_150 :
    Dense.pack ((P.drop 150).take 6) 10765 63 1 1 vP11_156 = vP11_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_150 : Dense.pack (P.drop 150) 10765 63 1 1 0 = vP11_150 :=
  Dense.suffix (start := 150) (count := 6) qP11_156 pP11_150

private noncomputable def vP11_144 : Nat :=
  sevenBlock! P 10765 63 1 1 144 6 vP11_150

private theorem pP11_144 :
    Dense.pack ((P.drop 144).take 6) 10765 63 1 1 vP11_150 = vP11_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_144 : Dense.pack (P.drop 144) 10765 63 1 1 0 = vP11_144 :=
  Dense.suffix (start := 144) (count := 6) qP11_150 pP11_144

private noncomputable def vP11_138 : Nat :=
  sevenBlock! P 10765 63 1 1 138 6 vP11_144

private theorem pP11_138 :
    Dense.pack ((P.drop 138).take 6) 10765 63 1 1 vP11_144 = vP11_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_138 : Dense.pack (P.drop 138) 10765 63 1 1 0 = vP11_138 :=
  Dense.suffix (start := 138) (count := 6) qP11_144 pP11_138

private noncomputable def vP11_132 : Nat :=
  sevenBlock! P 10765 63 1 1 132 6 vP11_138

private theorem pP11_132 :
    Dense.pack ((P.drop 132).take 6) 10765 63 1 1 vP11_138 = vP11_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_132 : Dense.pack (P.drop 132) 10765 63 1 1 0 = vP11_132 :=
  Dense.suffix (start := 132) (count := 6) qP11_138 pP11_132

private noncomputable def vP11_126 : Nat :=
  sevenBlock! P 10765 63 1 1 126 6 vP11_132

private theorem pP11_126 :
    Dense.pack ((P.drop 126).take 6) 10765 63 1 1 vP11_132 = vP11_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_126 : Dense.pack (P.drop 126) 10765 63 1 1 0 = vP11_126 :=
  Dense.suffix (start := 126) (count := 6) qP11_132 pP11_126

private noncomputable def vP11_120 : Nat :=
  sevenBlock! P 10765 63 1 1 120 6 vP11_126

private theorem pP11_120 :
    Dense.pack ((P.drop 120).take 6) 10765 63 1 1 vP11_126 = vP11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_120 : Dense.pack (P.drop 120) 10765 63 1 1 0 = vP11_120 :=
  Dense.suffix (start := 120) (count := 6) qP11_126 pP11_120

private noncomputable def vP11_114 : Nat :=
  sevenBlock! P 10765 63 1 1 114 6 vP11_120

private theorem pP11_114 :
    Dense.pack ((P.drop 114).take 6) 10765 63 1 1 vP11_120 = vP11_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_114 : Dense.pack (P.drop 114) 10765 63 1 1 0 = vP11_114 :=
  Dense.suffix (start := 114) (count := 6) qP11_120 pP11_114

private noncomputable def vP11_108 : Nat :=
  sevenBlock! P 10765 63 1 1 108 6 vP11_114

private theorem pP11_108 :
    Dense.pack ((P.drop 108).take 6) 10765 63 1 1 vP11_114 = vP11_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_108 : Dense.pack (P.drop 108) 10765 63 1 1 0 = vP11_108 :=
  Dense.suffix (start := 108) (count := 6) qP11_114 pP11_108

private noncomputable def vP11_102 : Nat :=
  sevenBlock! P 10765 63 1 1 102 6 vP11_108

private theorem pP11_102 :
    Dense.pack ((P.drop 102).take 6) 10765 63 1 1 vP11_108 = vP11_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_102 : Dense.pack (P.drop 102) 10765 63 1 1 0 = vP11_102 :=
  Dense.suffix (start := 102) (count := 6) qP11_108 pP11_102

private noncomputable def vP11_96 : Nat :=
  sevenBlock! P 10765 63 1 1 96 6 vP11_102

private theorem pP11_96 :
    Dense.pack ((P.drop 96).take 6) 10765 63 1 1 vP11_102 = vP11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_96 : Dense.pack (P.drop 96) 10765 63 1 1 0 = vP11_96 :=
  Dense.suffix (start := 96) (count := 6) qP11_102 pP11_96

private noncomputable def vP11_90 : Nat :=
  sevenBlock! P 10765 63 1 1 90 6 vP11_96

private theorem pP11_90 :
    Dense.pack ((P.drop 90).take 6) 10765 63 1 1 vP11_96 = vP11_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_90 : Dense.pack (P.drop 90) 10765 63 1 1 0 = vP11_90 :=
  Dense.suffix (start := 90) (count := 6) qP11_96 pP11_90

private noncomputable def vP11_84 : Nat :=
  sevenBlock! P 10765 63 1 1 84 6 vP11_90

private theorem pP11_84 :
    Dense.pack ((P.drop 84).take 6) 10765 63 1 1 vP11_90 = vP11_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_84 : Dense.pack (P.drop 84) 10765 63 1 1 0 = vP11_84 :=
  Dense.suffix (start := 84) (count := 6) qP11_90 pP11_84

private noncomputable def vP11_78 : Nat :=
  sevenBlock! P 10765 63 1 1 78 6 vP11_84

private theorem pP11_78 :
    Dense.pack ((P.drop 78).take 6) 10765 63 1 1 vP11_84 = vP11_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_78 : Dense.pack (P.drop 78) 10765 63 1 1 0 = vP11_78 :=
  Dense.suffix (start := 78) (count := 6) qP11_84 pP11_78

private noncomputable def vP11_72 : Nat :=
  sevenBlock! P 10765 63 1 1 72 6 vP11_78

private theorem pP11_72 :
    Dense.pack ((P.drop 72).take 6) 10765 63 1 1 vP11_78 = vP11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_72 : Dense.pack (P.drop 72) 10765 63 1 1 0 = vP11_72 :=
  Dense.suffix (start := 72) (count := 6) qP11_78 pP11_72

private noncomputable def vP11_66 : Nat :=
  sevenBlock! P 10765 63 1 1 66 6 vP11_72

private theorem pP11_66 :
    Dense.pack ((P.drop 66).take 6) 10765 63 1 1 vP11_72 = vP11_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_66 : Dense.pack (P.drop 66) 10765 63 1 1 0 = vP11_66 :=
  Dense.suffix (start := 66) (count := 6) qP11_72 pP11_66

private noncomputable def vP11_60 : Nat :=
  sevenBlock! P 10765 63 1 1 60 6 vP11_66

private theorem pP11_60 :
    Dense.pack ((P.drop 60).take 6) 10765 63 1 1 vP11_66 = vP11_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_60 : Dense.pack (P.drop 60) 10765 63 1 1 0 = vP11_60 :=
  Dense.suffix (start := 60) (count := 6) qP11_66 pP11_60

private noncomputable def vP11_54 : Nat :=
  sevenBlock! P 10765 63 1 1 54 6 vP11_60

private theorem pP11_54 :
    Dense.pack ((P.drop 54).take 6) 10765 63 1 1 vP11_60 = vP11_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_54 : Dense.pack (P.drop 54) 10765 63 1 1 0 = vP11_54 :=
  Dense.suffix (start := 54) (count := 6) qP11_60 pP11_54

private noncomputable def vP11_48 : Nat :=
  sevenBlock! P 10765 63 1 1 48 6 vP11_54

private theorem pP11_48 :
    Dense.pack ((P.drop 48).take 6) 10765 63 1 1 vP11_54 = vP11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_48 : Dense.pack (P.drop 48) 10765 63 1 1 0 = vP11_48 :=
  Dense.suffix (start := 48) (count := 6) qP11_54 pP11_48

private noncomputable def vP11_42 : Nat :=
  sevenBlock! P 10765 63 1 1 42 6 vP11_48

private theorem pP11_42 :
    Dense.pack ((P.drop 42).take 6) 10765 63 1 1 vP11_48 = vP11_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_42 : Dense.pack (P.drop 42) 10765 63 1 1 0 = vP11_42 :=
  Dense.suffix (start := 42) (count := 6) qP11_48 pP11_42

private noncomputable def vP11_36 : Nat :=
  sevenBlock! P 10765 63 1 1 36 6 vP11_42

private theorem pP11_36 :
    Dense.pack ((P.drop 36).take 6) 10765 63 1 1 vP11_42 = vP11_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_36 : Dense.pack (P.drop 36) 10765 63 1 1 0 = vP11_36 :=
  Dense.suffix (start := 36) (count := 6) qP11_42 pP11_36

private noncomputable def vP11_30 : Nat :=
  sevenBlock! P 10765 63 1 1 30 6 vP11_36

private theorem pP11_30 :
    Dense.pack ((P.drop 30).take 6) 10765 63 1 1 vP11_36 = vP11_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_30 : Dense.pack (P.drop 30) 10765 63 1 1 0 = vP11_30 :=
  Dense.suffix (start := 30) (count := 6) qP11_36 pP11_30

private noncomputable def vP11_24 : Nat :=
  sevenBlock! P 10765 63 1 1 24 6 vP11_30

private theorem pP11_24 :
    Dense.pack ((P.drop 24).take 6) 10765 63 1 1 vP11_30 = vP11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_24 : Dense.pack (P.drop 24) 10765 63 1 1 0 = vP11_24 :=
  Dense.suffix (start := 24) (count := 6) qP11_30 pP11_24

private noncomputable def vP11_18 : Nat :=
  sevenBlock! P 10765 63 1 1 18 6 vP11_24

private theorem pP11_18 :
    Dense.pack ((P.drop 18).take 6) 10765 63 1 1 vP11_24 = vP11_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_18 : Dense.pack (P.drop 18) 10765 63 1 1 0 = vP11_18 :=
  Dense.suffix (start := 18) (count := 6) qP11_24 pP11_18

private noncomputable def vP11_12 : Nat :=
  sevenBlock! P 10765 63 1 1 12 6 vP11_18

private theorem pP11_12 :
    Dense.pack ((P.drop 12).take 6) 10765 63 1 1 vP11_18 = vP11_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_12 : Dense.pack (P.drop 12) 10765 63 1 1 0 = vP11_12 :=
  Dense.suffix (start := 12) (count := 6) qP11_18 pP11_12

private noncomputable def vP11_6 : Nat :=
  sevenBlock! P 10765 63 1 1 6 6 vP11_12

private theorem pP11_6 :
    Dense.pack ((P.drop 6).take 6) 10765 63 1 1 vP11_12 = vP11_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_6 : Dense.pack (P.drop 6) 10765 63 1 1 0 = vP11_6 :=
  Dense.suffix (start := 6) (count := 6) qP11_12 pP11_6

private noncomputable def result11 : Nat :=
  sevenBlock! P 10765 63 1 1 0 6 vP11_6

private theorem pP11_0 :
    Dense.pack (P.take 6) 10765 63 1 1 vP11_6 = result11 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_0 : Dense.pack P 10765 63 1 1 0 = result11 :=
  Dense.first (count := 6) qP11_6 pP11_0

private noncomputable def vQ11_192 : Nat :=
  sevenBlock! Q 10765 63 1 1 192 3 0

private theorem qQ11_192 : Dense.pack (Q.drop 192) 10765 63 1 1 0 = vQ11_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ11_186 : Nat :=
  sevenBlock! Q 10765 63 1 1 186 6 vQ11_192

private theorem pQ11_186 :
    Dense.pack ((Q.drop 186).take 6) 10765 63 1 1 vQ11_192 = vQ11_186 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_186 : Dense.pack (Q.drop 186) 10765 63 1 1 0 = vQ11_186 :=
  Dense.suffix (start := 186) (count := 6) qQ11_192 pQ11_186

private noncomputable def vQ11_180 : Nat :=
  sevenBlock! Q 10765 63 1 1 180 6 vQ11_186

private theorem pQ11_180 :
    Dense.pack ((Q.drop 180).take 6) 10765 63 1 1 vQ11_186 = vQ11_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_180 : Dense.pack (Q.drop 180) 10765 63 1 1 0 = vQ11_180 :=
  Dense.suffix (start := 180) (count := 6) qQ11_186 pQ11_180

private noncomputable def vQ11_174 : Nat :=
  sevenBlock! Q 10765 63 1 1 174 6 vQ11_180

private theorem pQ11_174 :
    Dense.pack ((Q.drop 174).take 6) 10765 63 1 1 vQ11_180 = vQ11_174 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_174 : Dense.pack (Q.drop 174) 10765 63 1 1 0 = vQ11_174 :=
  Dense.suffix (start := 174) (count := 6) qQ11_180 pQ11_174

private noncomputable def vQ11_168 : Nat :=
  sevenBlock! Q 10765 63 1 1 168 6 vQ11_174

private theorem pQ11_168 :
    Dense.pack ((Q.drop 168).take 6) 10765 63 1 1 vQ11_174 = vQ11_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_168 : Dense.pack (Q.drop 168) 10765 63 1 1 0 = vQ11_168 :=
  Dense.suffix (start := 168) (count := 6) qQ11_174 pQ11_168

private noncomputable def vQ11_162 : Nat :=
  sevenBlock! Q 10765 63 1 1 162 6 vQ11_168

private theorem pQ11_162 :
    Dense.pack ((Q.drop 162).take 6) 10765 63 1 1 vQ11_168 = vQ11_162 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_162 : Dense.pack (Q.drop 162) 10765 63 1 1 0 = vQ11_162 :=
  Dense.suffix (start := 162) (count := 6) qQ11_168 pQ11_162

private noncomputable def vQ11_156 : Nat :=
  sevenBlock! Q 10765 63 1 1 156 6 vQ11_162

private theorem pQ11_156 :
    Dense.pack ((Q.drop 156).take 6) 10765 63 1 1 vQ11_162 = vQ11_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_156 : Dense.pack (Q.drop 156) 10765 63 1 1 0 = vQ11_156 :=
  Dense.suffix (start := 156) (count := 6) qQ11_162 pQ11_156

private noncomputable def vQ11_150 : Nat :=
  sevenBlock! Q 10765 63 1 1 150 6 vQ11_156

private theorem pQ11_150 :
    Dense.pack ((Q.drop 150).take 6) 10765 63 1 1 vQ11_156 = vQ11_150 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_150 : Dense.pack (Q.drop 150) 10765 63 1 1 0 = vQ11_150 :=
  Dense.suffix (start := 150) (count := 6) qQ11_156 pQ11_150

private noncomputable def vQ11_144 : Nat :=
  sevenBlock! Q 10765 63 1 1 144 6 vQ11_150

private theorem pQ11_144 :
    Dense.pack ((Q.drop 144).take 6) 10765 63 1 1 vQ11_150 = vQ11_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_144 : Dense.pack (Q.drop 144) 10765 63 1 1 0 = vQ11_144 :=
  Dense.suffix (start := 144) (count := 6) qQ11_150 pQ11_144

private noncomputable def vQ11_138 : Nat :=
  sevenBlock! Q 10765 63 1 1 138 6 vQ11_144

private theorem pQ11_138 :
    Dense.pack ((Q.drop 138).take 6) 10765 63 1 1 vQ11_144 = vQ11_138 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_138 : Dense.pack (Q.drop 138) 10765 63 1 1 0 = vQ11_138 :=
  Dense.suffix (start := 138) (count := 6) qQ11_144 pQ11_138

private noncomputable def vQ11_132 : Nat :=
  sevenBlock! Q 10765 63 1 1 132 6 vQ11_138

private theorem pQ11_132 :
    Dense.pack ((Q.drop 132).take 6) 10765 63 1 1 vQ11_138 = vQ11_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_132 : Dense.pack (Q.drop 132) 10765 63 1 1 0 = vQ11_132 :=
  Dense.suffix (start := 132) (count := 6) qQ11_138 pQ11_132

private noncomputable def vQ11_126 : Nat :=
  sevenBlock! Q 10765 63 1 1 126 6 vQ11_132

private theorem pQ11_126 :
    Dense.pack ((Q.drop 126).take 6) 10765 63 1 1 vQ11_132 = vQ11_126 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_126 : Dense.pack (Q.drop 126) 10765 63 1 1 0 = vQ11_126 :=
  Dense.suffix (start := 126) (count := 6) qQ11_132 pQ11_126

private noncomputable def vQ11_120 : Nat :=
  sevenBlock! Q 10765 63 1 1 120 6 vQ11_126

private theorem pQ11_120 :
    Dense.pack ((Q.drop 120).take 6) 10765 63 1 1 vQ11_126 = vQ11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_120 : Dense.pack (Q.drop 120) 10765 63 1 1 0 = vQ11_120 :=
  Dense.suffix (start := 120) (count := 6) qQ11_126 pQ11_120

private noncomputable def vQ11_114 : Nat :=
  sevenBlock! Q 10765 63 1 1 114 6 vQ11_120

private theorem pQ11_114 :
    Dense.pack ((Q.drop 114).take 6) 10765 63 1 1 vQ11_120 = vQ11_114 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_114 : Dense.pack (Q.drop 114) 10765 63 1 1 0 = vQ11_114 :=
  Dense.suffix (start := 114) (count := 6) qQ11_120 pQ11_114

private noncomputable def vQ11_108 : Nat :=
  sevenBlock! Q 10765 63 1 1 108 6 vQ11_114

private theorem pQ11_108 :
    Dense.pack ((Q.drop 108).take 6) 10765 63 1 1 vQ11_114 = vQ11_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_108 : Dense.pack (Q.drop 108) 10765 63 1 1 0 = vQ11_108 :=
  Dense.suffix (start := 108) (count := 6) qQ11_114 pQ11_108

private noncomputable def vQ11_102 : Nat :=
  sevenBlock! Q 10765 63 1 1 102 6 vQ11_108

private theorem pQ11_102 :
    Dense.pack ((Q.drop 102).take 6) 10765 63 1 1 vQ11_108 = vQ11_102 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_102 : Dense.pack (Q.drop 102) 10765 63 1 1 0 = vQ11_102 :=
  Dense.suffix (start := 102) (count := 6) qQ11_108 pQ11_102

private noncomputable def vQ11_96 : Nat :=
  sevenBlock! Q 10765 63 1 1 96 6 vQ11_102

private theorem pQ11_96 :
    Dense.pack ((Q.drop 96).take 6) 10765 63 1 1 vQ11_102 = vQ11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_96 : Dense.pack (Q.drop 96) 10765 63 1 1 0 = vQ11_96 :=
  Dense.suffix (start := 96) (count := 6) qQ11_102 pQ11_96

private noncomputable def vQ11_90 : Nat :=
  sevenBlock! Q 10765 63 1 1 90 6 vQ11_96

private theorem pQ11_90 :
    Dense.pack ((Q.drop 90).take 6) 10765 63 1 1 vQ11_96 = vQ11_90 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_90 : Dense.pack (Q.drop 90) 10765 63 1 1 0 = vQ11_90 :=
  Dense.suffix (start := 90) (count := 6) qQ11_96 pQ11_90

private noncomputable def vQ11_84 : Nat :=
  sevenBlock! Q 10765 63 1 1 84 6 vQ11_90

private theorem pQ11_84 :
    Dense.pack ((Q.drop 84).take 6) 10765 63 1 1 vQ11_90 = vQ11_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_84 : Dense.pack (Q.drop 84) 10765 63 1 1 0 = vQ11_84 :=
  Dense.suffix (start := 84) (count := 6) qQ11_90 pQ11_84

private noncomputable def vQ11_78 : Nat :=
  sevenBlock! Q 10765 63 1 1 78 6 vQ11_84

private theorem pQ11_78 :
    Dense.pack ((Q.drop 78).take 6) 10765 63 1 1 vQ11_84 = vQ11_78 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_78 : Dense.pack (Q.drop 78) 10765 63 1 1 0 = vQ11_78 :=
  Dense.suffix (start := 78) (count := 6) qQ11_84 pQ11_78

private noncomputable def vQ11_72 : Nat :=
  sevenBlock! Q 10765 63 1 1 72 6 vQ11_78

private theorem pQ11_72 :
    Dense.pack ((Q.drop 72).take 6) 10765 63 1 1 vQ11_78 = vQ11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_72 : Dense.pack (Q.drop 72) 10765 63 1 1 0 = vQ11_72 :=
  Dense.suffix (start := 72) (count := 6) qQ11_78 pQ11_72

private noncomputable def vQ11_66 : Nat :=
  sevenBlock! Q 10765 63 1 1 66 6 vQ11_72

private theorem pQ11_66 :
    Dense.pack ((Q.drop 66).take 6) 10765 63 1 1 vQ11_72 = vQ11_66 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_66 : Dense.pack (Q.drop 66) 10765 63 1 1 0 = vQ11_66 :=
  Dense.suffix (start := 66) (count := 6) qQ11_72 pQ11_66

private noncomputable def vQ11_60 : Nat :=
  sevenBlock! Q 10765 63 1 1 60 6 vQ11_66

private theorem pQ11_60 :
    Dense.pack ((Q.drop 60).take 6) 10765 63 1 1 vQ11_66 = vQ11_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_60 : Dense.pack (Q.drop 60) 10765 63 1 1 0 = vQ11_60 :=
  Dense.suffix (start := 60) (count := 6) qQ11_66 pQ11_60

private noncomputable def vQ11_54 : Nat :=
  sevenBlock! Q 10765 63 1 1 54 6 vQ11_60

private theorem pQ11_54 :
    Dense.pack ((Q.drop 54).take 6) 10765 63 1 1 vQ11_60 = vQ11_54 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_54 : Dense.pack (Q.drop 54) 10765 63 1 1 0 = vQ11_54 :=
  Dense.suffix (start := 54) (count := 6) qQ11_60 pQ11_54

private noncomputable def vQ11_48 : Nat :=
  sevenBlock! Q 10765 63 1 1 48 6 vQ11_54

private theorem pQ11_48 :
    Dense.pack ((Q.drop 48).take 6) 10765 63 1 1 vQ11_54 = vQ11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_48 : Dense.pack (Q.drop 48) 10765 63 1 1 0 = vQ11_48 :=
  Dense.suffix (start := 48) (count := 6) qQ11_54 pQ11_48

private noncomputable def vQ11_42 : Nat :=
  sevenBlock! Q 10765 63 1 1 42 6 vQ11_48

private theorem pQ11_42 :
    Dense.pack ((Q.drop 42).take 6) 10765 63 1 1 vQ11_48 = vQ11_42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_42 : Dense.pack (Q.drop 42) 10765 63 1 1 0 = vQ11_42 :=
  Dense.suffix (start := 42) (count := 6) qQ11_48 pQ11_42

private noncomputable def vQ11_36 : Nat :=
  sevenBlock! Q 10765 63 1 1 36 6 vQ11_42

private theorem pQ11_36 :
    Dense.pack ((Q.drop 36).take 6) 10765 63 1 1 vQ11_42 = vQ11_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_36 : Dense.pack (Q.drop 36) 10765 63 1 1 0 = vQ11_36 :=
  Dense.suffix (start := 36) (count := 6) qQ11_42 pQ11_36

private noncomputable def vQ11_30 : Nat :=
  sevenBlock! Q 10765 63 1 1 30 6 vQ11_36

private theorem pQ11_30 :
    Dense.pack ((Q.drop 30).take 6) 10765 63 1 1 vQ11_36 = vQ11_30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_30 : Dense.pack (Q.drop 30) 10765 63 1 1 0 = vQ11_30 :=
  Dense.suffix (start := 30) (count := 6) qQ11_36 pQ11_30

private noncomputable def vQ11_24 : Nat :=
  sevenBlock! Q 10765 63 1 1 24 6 vQ11_30

private theorem pQ11_24 :
    Dense.pack ((Q.drop 24).take 6) 10765 63 1 1 vQ11_30 = vQ11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_24 : Dense.pack (Q.drop 24) 10765 63 1 1 0 = vQ11_24 :=
  Dense.suffix (start := 24) (count := 6) qQ11_30 pQ11_24

private noncomputable def vQ11_18 : Nat :=
  sevenBlock! Q 10765 63 1 1 18 6 vQ11_24

private theorem pQ11_18 :
    Dense.pack ((Q.drop 18).take 6) 10765 63 1 1 vQ11_24 = vQ11_18 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_18 : Dense.pack (Q.drop 18) 10765 63 1 1 0 = vQ11_18 :=
  Dense.suffix (start := 18) (count := 6) qQ11_24 pQ11_18

private noncomputable def vQ11_12 : Nat :=
  sevenBlock! Q 10765 63 1 1 12 6 vQ11_18

private theorem pQ11_12 :
    Dense.pack ((Q.drop 12).take 6) 10765 63 1 1 vQ11_18 = vQ11_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_12 : Dense.pack (Q.drop 12) 10765 63 1 1 0 = vQ11_12 :=
  Dense.suffix (start := 12) (count := 6) qQ11_18 pQ11_12

private noncomputable def vQ11_6 : Nat :=
  sevenBlock! Q 10765 63 1 1 6 6 vQ11_12

private theorem pQ11_6 :
    Dense.pack ((Q.drop 6).take 6) 10765 63 1 1 vQ11_12 = vQ11_6 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_6 : Dense.pack (Q.drop 6) 10765 63 1 1 0 = vQ11_6 :=
  Dense.suffix (start := 6) (count := 6) qQ11_12 pQ11_6

private theorem pQ11_0 :
    Dense.pack (Q.take 6) 10765 63 1 1 vQ11_6 = result11 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_0 : Dense.pack Q 10765 63 1 1 0 = result11 :=
  Dense.first (count := 6) qQ11_6 pQ11_0

theorem verifyB11 : Dense.widePack P 10765 63 1 1 0 = Dense.widePack Q 10765 63 1 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP11_0,qQ11_0]

end Erdos699.Peaks.Eight.Ord0341.P194
