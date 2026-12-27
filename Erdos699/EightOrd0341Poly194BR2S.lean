module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for the smaller multiplicities of form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP21_192 : Nat :=
  sevenBlock! P 10765 11 2 1 192 3 0

private theorem qP21_192 : Dense.pack (P.drop 192) 10765 11 2 1 0 = vP21_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP21_180 : Nat :=
  sevenBlock! P 10765 11 2 1 180 12 vP21_192

private theorem pP21_180 :
    Dense.pack ((P.drop 180).take 12) 10765 11 2 1 vP21_192 = vP21_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_180 : Dense.pack (P.drop 180) 10765 11 2 1 0 = vP21_180 :=
  Dense.suffix (start := 180) (count := 12) qP21_192 pP21_180

private noncomputable def vP21_168 : Nat :=
  sevenBlock! P 10765 11 2 1 168 12 vP21_180

private theorem pP21_168 :
    Dense.pack ((P.drop 168).take 12) 10765 11 2 1 vP21_180 = vP21_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_168 : Dense.pack (P.drop 168) 10765 11 2 1 0 = vP21_168 :=
  Dense.suffix (start := 168) (count := 12) qP21_180 pP21_168

private noncomputable def vP21_156 : Nat :=
  sevenBlock! P 10765 11 2 1 156 12 vP21_168

private theorem pP21_156 :
    Dense.pack ((P.drop 156).take 12) 10765 11 2 1 vP21_168 = vP21_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_156 : Dense.pack (P.drop 156) 10765 11 2 1 0 = vP21_156 :=
  Dense.suffix (start := 156) (count := 12) qP21_168 pP21_156

private noncomputable def vP21_144 : Nat :=
  sevenBlock! P 10765 11 2 1 144 12 vP21_156

private theorem pP21_144 :
    Dense.pack ((P.drop 144).take 12) 10765 11 2 1 vP21_156 = vP21_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_144 : Dense.pack (P.drop 144) 10765 11 2 1 0 = vP21_144 :=
  Dense.suffix (start := 144) (count := 12) qP21_156 pP21_144

private noncomputable def vP21_132 : Nat :=
  sevenBlock! P 10765 11 2 1 132 12 vP21_144

private theorem pP21_132 :
    Dense.pack ((P.drop 132).take 12) 10765 11 2 1 vP21_144 = vP21_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_132 : Dense.pack (P.drop 132) 10765 11 2 1 0 = vP21_132 :=
  Dense.suffix (start := 132) (count := 12) qP21_144 pP21_132

private noncomputable def vP21_120 : Nat :=
  sevenBlock! P 10765 11 2 1 120 12 vP21_132

private theorem pP21_120 :
    Dense.pack ((P.drop 120).take 12) 10765 11 2 1 vP21_132 = vP21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_120 : Dense.pack (P.drop 120) 10765 11 2 1 0 = vP21_120 :=
  Dense.suffix (start := 120) (count := 12) qP21_132 pP21_120

private noncomputable def vP21_108 : Nat :=
  sevenBlock! P 10765 11 2 1 108 12 vP21_120

private theorem pP21_108 :
    Dense.pack ((P.drop 108).take 12) 10765 11 2 1 vP21_120 = vP21_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_108 : Dense.pack (P.drop 108) 10765 11 2 1 0 = vP21_108 :=
  Dense.suffix (start := 108) (count := 12) qP21_120 pP21_108

private noncomputable def vP21_96 : Nat :=
  sevenBlock! P 10765 11 2 1 96 12 vP21_108

private theorem pP21_96 :
    Dense.pack ((P.drop 96).take 12) 10765 11 2 1 vP21_108 = vP21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_96 : Dense.pack (P.drop 96) 10765 11 2 1 0 = vP21_96 :=
  Dense.suffix (start := 96) (count := 12) qP21_108 pP21_96

private noncomputable def vP21_84 : Nat :=
  sevenBlock! P 10765 11 2 1 84 12 vP21_96

private theorem pP21_84 :
    Dense.pack ((P.drop 84).take 12) 10765 11 2 1 vP21_96 = vP21_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_84 : Dense.pack (P.drop 84) 10765 11 2 1 0 = vP21_84 :=
  Dense.suffix (start := 84) (count := 12) qP21_96 pP21_84

private noncomputable def vP21_72 : Nat :=
  sevenBlock! P 10765 11 2 1 72 12 vP21_84

private theorem pP21_72 :
    Dense.pack ((P.drop 72).take 12) 10765 11 2 1 vP21_84 = vP21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_72 : Dense.pack (P.drop 72) 10765 11 2 1 0 = vP21_72 :=
  Dense.suffix (start := 72) (count := 12) qP21_84 pP21_72

private noncomputable def vP21_60 : Nat :=
  sevenBlock! P 10765 11 2 1 60 12 vP21_72

private theorem pP21_60 :
    Dense.pack ((P.drop 60).take 12) 10765 11 2 1 vP21_72 = vP21_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_60 : Dense.pack (P.drop 60) 10765 11 2 1 0 = vP21_60 :=
  Dense.suffix (start := 60) (count := 12) qP21_72 pP21_60

private noncomputable def vP21_48 : Nat :=
  sevenBlock! P 10765 11 2 1 48 12 vP21_60

private theorem pP21_48 :
    Dense.pack ((P.drop 48).take 12) 10765 11 2 1 vP21_60 = vP21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_48 : Dense.pack (P.drop 48) 10765 11 2 1 0 = vP21_48 :=
  Dense.suffix (start := 48) (count := 12) qP21_60 pP21_48

private noncomputable def vP21_36 : Nat :=
  sevenBlock! P 10765 11 2 1 36 12 vP21_48

private theorem pP21_36 :
    Dense.pack ((P.drop 36).take 12) 10765 11 2 1 vP21_48 = vP21_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_36 : Dense.pack (P.drop 36) 10765 11 2 1 0 = vP21_36 :=
  Dense.suffix (start := 36) (count := 12) qP21_48 pP21_36

private noncomputable def vP21_24 : Nat :=
  sevenBlock! P 10765 11 2 1 24 12 vP21_36

private theorem pP21_24 :
    Dense.pack ((P.drop 24).take 12) 10765 11 2 1 vP21_36 = vP21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_24 : Dense.pack (P.drop 24) 10765 11 2 1 0 = vP21_24 :=
  Dense.suffix (start := 24) (count := 12) qP21_36 pP21_24

private noncomputable def vP21_12 : Nat :=
  sevenBlock! P 10765 11 2 1 12 12 vP21_24

private theorem pP21_12 :
    Dense.pack ((P.drop 12).take 12) 10765 11 2 1 vP21_24 = vP21_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_12 : Dense.pack (P.drop 12) 10765 11 2 1 0 = vP21_12 :=
  Dense.suffix (start := 12) (count := 12) qP21_24 pP21_12

private noncomputable def result21 : Nat :=
  sevenBlock! P 10765 11 2 1 0 12 vP21_12

private theorem pP21_0 :
    Dense.pack (P.take 12) 10765 11 2 1 vP21_12 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_0 : Dense.pack P 10765 11 2 1 0 = result21 :=
  Dense.first (count := 12) qP21_12 pP21_0

private noncomputable def vQ21_192 : Nat :=
  sevenBlock! Q 10765 11 2 1 192 3 0

private theorem qQ21_192 : Dense.pack (Q.drop 192) 10765 11 2 1 0 = vQ21_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ21_180 : Nat :=
  sevenBlock! Q 10765 11 2 1 180 12 vQ21_192

private theorem pQ21_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 11 2 1 vQ21_192 = vQ21_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_180 : Dense.pack (Q.drop 180) 10765 11 2 1 0 = vQ21_180 :=
  Dense.suffix (start := 180) (count := 12) qQ21_192 pQ21_180

private noncomputable def vQ21_168 : Nat :=
  sevenBlock! Q 10765 11 2 1 168 12 vQ21_180

private theorem pQ21_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 11 2 1 vQ21_180 = vQ21_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_168 : Dense.pack (Q.drop 168) 10765 11 2 1 0 = vQ21_168 :=
  Dense.suffix (start := 168) (count := 12) qQ21_180 pQ21_168

private noncomputable def vQ21_156 : Nat :=
  sevenBlock! Q 10765 11 2 1 156 12 vQ21_168

private theorem pQ21_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 11 2 1 vQ21_168 = vQ21_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_156 : Dense.pack (Q.drop 156) 10765 11 2 1 0 = vQ21_156 :=
  Dense.suffix (start := 156) (count := 12) qQ21_168 pQ21_156

private noncomputable def vQ21_144 : Nat :=
  sevenBlock! Q 10765 11 2 1 144 12 vQ21_156

private theorem pQ21_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 11 2 1 vQ21_156 = vQ21_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_144 : Dense.pack (Q.drop 144) 10765 11 2 1 0 = vQ21_144 :=
  Dense.suffix (start := 144) (count := 12) qQ21_156 pQ21_144

private noncomputable def vQ21_132 : Nat :=
  sevenBlock! Q 10765 11 2 1 132 12 vQ21_144

private theorem pQ21_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 11 2 1 vQ21_144 = vQ21_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_132 : Dense.pack (Q.drop 132) 10765 11 2 1 0 = vQ21_132 :=
  Dense.suffix (start := 132) (count := 12) qQ21_144 pQ21_132

private noncomputable def vQ21_120 : Nat :=
  sevenBlock! Q 10765 11 2 1 120 12 vQ21_132

private theorem pQ21_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 11 2 1 vQ21_132 = vQ21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_120 : Dense.pack (Q.drop 120) 10765 11 2 1 0 = vQ21_120 :=
  Dense.suffix (start := 120) (count := 12) qQ21_132 pQ21_120

private noncomputable def vQ21_108 : Nat :=
  sevenBlock! Q 10765 11 2 1 108 12 vQ21_120

private theorem pQ21_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 11 2 1 vQ21_120 = vQ21_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_108 : Dense.pack (Q.drop 108) 10765 11 2 1 0 = vQ21_108 :=
  Dense.suffix (start := 108) (count := 12) qQ21_120 pQ21_108

private noncomputable def vQ21_96 : Nat :=
  sevenBlock! Q 10765 11 2 1 96 12 vQ21_108

private theorem pQ21_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 11 2 1 vQ21_108 = vQ21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_96 : Dense.pack (Q.drop 96) 10765 11 2 1 0 = vQ21_96 :=
  Dense.suffix (start := 96) (count := 12) qQ21_108 pQ21_96

private noncomputable def vQ21_84 : Nat :=
  sevenBlock! Q 10765 11 2 1 84 12 vQ21_96

private theorem pQ21_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 11 2 1 vQ21_96 = vQ21_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_84 : Dense.pack (Q.drop 84) 10765 11 2 1 0 = vQ21_84 :=
  Dense.suffix (start := 84) (count := 12) qQ21_96 pQ21_84

private noncomputable def vQ21_72 : Nat :=
  sevenBlock! Q 10765 11 2 1 72 12 vQ21_84

private theorem pQ21_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 11 2 1 vQ21_84 = vQ21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_72 : Dense.pack (Q.drop 72) 10765 11 2 1 0 = vQ21_72 :=
  Dense.suffix (start := 72) (count := 12) qQ21_84 pQ21_72

private noncomputable def vQ21_60 : Nat :=
  sevenBlock! Q 10765 11 2 1 60 12 vQ21_72

private theorem pQ21_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 11 2 1 vQ21_72 = vQ21_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_60 : Dense.pack (Q.drop 60) 10765 11 2 1 0 = vQ21_60 :=
  Dense.suffix (start := 60) (count := 12) qQ21_72 pQ21_60

private noncomputable def vQ21_48 : Nat :=
  sevenBlock! Q 10765 11 2 1 48 12 vQ21_60

private theorem pQ21_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 11 2 1 vQ21_60 = vQ21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_48 : Dense.pack (Q.drop 48) 10765 11 2 1 0 = vQ21_48 :=
  Dense.suffix (start := 48) (count := 12) qQ21_60 pQ21_48

private noncomputable def vQ21_36 : Nat :=
  sevenBlock! Q 10765 11 2 1 36 12 vQ21_48

private theorem pQ21_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 11 2 1 vQ21_48 = vQ21_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_36 : Dense.pack (Q.drop 36) 10765 11 2 1 0 = vQ21_36 :=
  Dense.suffix (start := 36) (count := 12) qQ21_48 pQ21_36

private noncomputable def vQ21_24 : Nat :=
  sevenBlock! Q 10765 11 2 1 24 12 vQ21_36

private theorem pQ21_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 11 2 1 vQ21_36 = vQ21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_24 : Dense.pack (Q.drop 24) 10765 11 2 1 0 = vQ21_24 :=
  Dense.suffix (start := 24) (count := 12) qQ21_36 pQ21_24

private noncomputable def vQ21_12 : Nat :=
  sevenBlock! Q 10765 11 2 1 12 12 vQ21_24

private theorem pQ21_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 11 2 1 vQ21_24 = vQ21_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_12 : Dense.pack (Q.drop 12) 10765 11 2 1 0 = vQ21_12 :=
  Dense.suffix (start := 12) (count := 12) qQ21_24 pQ21_12

private theorem pQ21_0 :
    Dense.pack (Q.take 12) 10765 11 2 1 vQ21_12 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_0 : Dense.pack Q 10765 11 2 1 0 = result21 :=
  Dense.first (count := 12) qQ21_12 pQ21_0

theorem lightB21 : Dense.widePack P 10765 11 2 1 0 = Dense.widePack Q 10765 11 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP21_0,qQ21_0]

private noncomputable def vP22_192 : Nat :=
  sevenBlock! P 10765 9 2 2 192 3 0

private theorem qP22_192 : Dense.pack (P.drop 192) 10765 9 2 2 0 = vP22_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP22_180 : Nat :=
  sevenBlock! P 10765 9 2 2 180 12 vP22_192

private theorem pP22_180 :
    Dense.pack ((P.drop 180).take 12) 10765 9 2 2 vP22_192 = vP22_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_180 : Dense.pack (P.drop 180) 10765 9 2 2 0 = vP22_180 :=
  Dense.suffix (start := 180) (count := 12) qP22_192 pP22_180

private noncomputable def vP22_168 : Nat :=
  sevenBlock! P 10765 9 2 2 168 12 vP22_180

private theorem pP22_168 :
    Dense.pack ((P.drop 168).take 12) 10765 9 2 2 vP22_180 = vP22_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_168 : Dense.pack (P.drop 168) 10765 9 2 2 0 = vP22_168 :=
  Dense.suffix (start := 168) (count := 12) qP22_180 pP22_168

private noncomputable def vP22_156 : Nat :=
  sevenBlock! P 10765 9 2 2 156 12 vP22_168

private theorem pP22_156 :
    Dense.pack ((P.drop 156).take 12) 10765 9 2 2 vP22_168 = vP22_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_156 : Dense.pack (P.drop 156) 10765 9 2 2 0 = vP22_156 :=
  Dense.suffix (start := 156) (count := 12) qP22_168 pP22_156

private noncomputable def vP22_144 : Nat :=
  sevenBlock! P 10765 9 2 2 144 12 vP22_156

private theorem pP22_144 :
    Dense.pack ((P.drop 144).take 12) 10765 9 2 2 vP22_156 = vP22_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_144 : Dense.pack (P.drop 144) 10765 9 2 2 0 = vP22_144 :=
  Dense.suffix (start := 144) (count := 12) qP22_156 pP22_144

private noncomputable def vP22_132 : Nat :=
  sevenBlock! P 10765 9 2 2 132 12 vP22_144

private theorem pP22_132 :
    Dense.pack ((P.drop 132).take 12) 10765 9 2 2 vP22_144 = vP22_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_132 : Dense.pack (P.drop 132) 10765 9 2 2 0 = vP22_132 :=
  Dense.suffix (start := 132) (count := 12) qP22_144 pP22_132

private noncomputable def vP22_120 : Nat :=
  sevenBlock! P 10765 9 2 2 120 12 vP22_132

private theorem pP22_120 :
    Dense.pack ((P.drop 120).take 12) 10765 9 2 2 vP22_132 = vP22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_120 : Dense.pack (P.drop 120) 10765 9 2 2 0 = vP22_120 :=
  Dense.suffix (start := 120) (count := 12) qP22_132 pP22_120

private noncomputable def vP22_108 : Nat :=
  sevenBlock! P 10765 9 2 2 108 12 vP22_120

private theorem pP22_108 :
    Dense.pack ((P.drop 108).take 12) 10765 9 2 2 vP22_120 = vP22_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_108 : Dense.pack (P.drop 108) 10765 9 2 2 0 = vP22_108 :=
  Dense.suffix (start := 108) (count := 12) qP22_120 pP22_108

private noncomputable def vP22_96 : Nat :=
  sevenBlock! P 10765 9 2 2 96 12 vP22_108

private theorem pP22_96 :
    Dense.pack ((P.drop 96).take 12) 10765 9 2 2 vP22_108 = vP22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_96 : Dense.pack (P.drop 96) 10765 9 2 2 0 = vP22_96 :=
  Dense.suffix (start := 96) (count := 12) qP22_108 pP22_96

private noncomputable def vP22_84 : Nat :=
  sevenBlock! P 10765 9 2 2 84 12 vP22_96

private theorem pP22_84 :
    Dense.pack ((P.drop 84).take 12) 10765 9 2 2 vP22_96 = vP22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_84 : Dense.pack (P.drop 84) 10765 9 2 2 0 = vP22_84 :=
  Dense.suffix (start := 84) (count := 12) qP22_96 pP22_84

private noncomputable def vP22_72 : Nat :=
  sevenBlock! P 10765 9 2 2 72 12 vP22_84

private theorem pP22_72 :
    Dense.pack ((P.drop 72).take 12) 10765 9 2 2 vP22_84 = vP22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_72 : Dense.pack (P.drop 72) 10765 9 2 2 0 = vP22_72 :=
  Dense.suffix (start := 72) (count := 12) qP22_84 pP22_72

private noncomputable def vP22_60 : Nat :=
  sevenBlock! P 10765 9 2 2 60 12 vP22_72

private theorem pP22_60 :
    Dense.pack ((P.drop 60).take 12) 10765 9 2 2 vP22_72 = vP22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_60 : Dense.pack (P.drop 60) 10765 9 2 2 0 = vP22_60 :=
  Dense.suffix (start := 60) (count := 12) qP22_72 pP22_60

private noncomputable def vP22_48 : Nat :=
  sevenBlock! P 10765 9 2 2 48 12 vP22_60

private theorem pP22_48 :
    Dense.pack ((P.drop 48).take 12) 10765 9 2 2 vP22_60 = vP22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_48 : Dense.pack (P.drop 48) 10765 9 2 2 0 = vP22_48 :=
  Dense.suffix (start := 48) (count := 12) qP22_60 pP22_48

private noncomputable def vP22_36 : Nat :=
  sevenBlock! P 10765 9 2 2 36 12 vP22_48

private theorem pP22_36 :
    Dense.pack ((P.drop 36).take 12) 10765 9 2 2 vP22_48 = vP22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_36 : Dense.pack (P.drop 36) 10765 9 2 2 0 = vP22_36 :=
  Dense.suffix (start := 36) (count := 12) qP22_48 pP22_36

private noncomputable def vP22_24 : Nat :=
  sevenBlock! P 10765 9 2 2 24 12 vP22_36

private theorem pP22_24 :
    Dense.pack ((P.drop 24).take 12) 10765 9 2 2 vP22_36 = vP22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_24 : Dense.pack (P.drop 24) 10765 9 2 2 0 = vP22_24 :=
  Dense.suffix (start := 24) (count := 12) qP22_36 pP22_24

private noncomputable def vP22_12 : Nat :=
  sevenBlock! P 10765 9 2 2 12 12 vP22_24

private theorem pP22_12 :
    Dense.pack ((P.drop 12).take 12) 10765 9 2 2 vP22_24 = vP22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_12 : Dense.pack (P.drop 12) 10765 9 2 2 0 = vP22_12 :=
  Dense.suffix (start := 12) (count := 12) qP22_24 pP22_12

private noncomputable def result22 : Nat :=
  sevenBlock! P 10765 9 2 2 0 12 vP22_12

private theorem pP22_0 :
    Dense.pack (P.take 12) 10765 9 2 2 vP22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_0 : Dense.pack P 10765 9 2 2 0 = result22 :=
  Dense.first (count := 12) qP22_12 pP22_0

private noncomputable def vQ22_192 : Nat :=
  sevenBlock! Q 10765 9 2 2 192 3 0

private theorem qQ22_192 : Dense.pack (Q.drop 192) 10765 9 2 2 0 = vQ22_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ22_180 : Nat :=
  sevenBlock! Q 10765 9 2 2 180 12 vQ22_192

private theorem pQ22_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 9 2 2 vQ22_192 = vQ22_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_180 : Dense.pack (Q.drop 180) 10765 9 2 2 0 = vQ22_180 :=
  Dense.suffix (start := 180) (count := 12) qQ22_192 pQ22_180

private noncomputable def vQ22_168 : Nat :=
  sevenBlock! Q 10765 9 2 2 168 12 vQ22_180

private theorem pQ22_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 9 2 2 vQ22_180 = vQ22_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_168 : Dense.pack (Q.drop 168) 10765 9 2 2 0 = vQ22_168 :=
  Dense.suffix (start := 168) (count := 12) qQ22_180 pQ22_168

private noncomputable def vQ22_156 : Nat :=
  sevenBlock! Q 10765 9 2 2 156 12 vQ22_168

private theorem pQ22_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 9 2 2 vQ22_168 = vQ22_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_156 : Dense.pack (Q.drop 156) 10765 9 2 2 0 = vQ22_156 :=
  Dense.suffix (start := 156) (count := 12) qQ22_168 pQ22_156

private noncomputable def vQ22_144 : Nat :=
  sevenBlock! Q 10765 9 2 2 144 12 vQ22_156

private theorem pQ22_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 9 2 2 vQ22_156 = vQ22_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_144 : Dense.pack (Q.drop 144) 10765 9 2 2 0 = vQ22_144 :=
  Dense.suffix (start := 144) (count := 12) qQ22_156 pQ22_144

private noncomputable def vQ22_132 : Nat :=
  sevenBlock! Q 10765 9 2 2 132 12 vQ22_144

private theorem pQ22_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 9 2 2 vQ22_144 = vQ22_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_132 : Dense.pack (Q.drop 132) 10765 9 2 2 0 = vQ22_132 :=
  Dense.suffix (start := 132) (count := 12) qQ22_144 pQ22_132

private noncomputable def vQ22_120 : Nat :=
  sevenBlock! Q 10765 9 2 2 120 12 vQ22_132

private theorem pQ22_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 9 2 2 vQ22_132 = vQ22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_120 : Dense.pack (Q.drop 120) 10765 9 2 2 0 = vQ22_120 :=
  Dense.suffix (start := 120) (count := 12) qQ22_132 pQ22_120

private noncomputable def vQ22_108 : Nat :=
  sevenBlock! Q 10765 9 2 2 108 12 vQ22_120

private theorem pQ22_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 9 2 2 vQ22_120 = vQ22_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_108 : Dense.pack (Q.drop 108) 10765 9 2 2 0 = vQ22_108 :=
  Dense.suffix (start := 108) (count := 12) qQ22_120 pQ22_108

private noncomputable def vQ22_96 : Nat :=
  sevenBlock! Q 10765 9 2 2 96 12 vQ22_108

private theorem pQ22_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 9 2 2 vQ22_108 = vQ22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_96 : Dense.pack (Q.drop 96) 10765 9 2 2 0 = vQ22_96 :=
  Dense.suffix (start := 96) (count := 12) qQ22_108 pQ22_96

private noncomputable def vQ22_84 : Nat :=
  sevenBlock! Q 10765 9 2 2 84 12 vQ22_96

private theorem pQ22_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 9 2 2 vQ22_96 = vQ22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_84 : Dense.pack (Q.drop 84) 10765 9 2 2 0 = vQ22_84 :=
  Dense.suffix (start := 84) (count := 12) qQ22_96 pQ22_84

private noncomputable def vQ22_72 : Nat :=
  sevenBlock! Q 10765 9 2 2 72 12 vQ22_84

private theorem pQ22_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 9 2 2 vQ22_84 = vQ22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_72 : Dense.pack (Q.drop 72) 10765 9 2 2 0 = vQ22_72 :=
  Dense.suffix (start := 72) (count := 12) qQ22_84 pQ22_72

private noncomputable def vQ22_60 : Nat :=
  sevenBlock! Q 10765 9 2 2 60 12 vQ22_72

private theorem pQ22_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 9 2 2 vQ22_72 = vQ22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_60 : Dense.pack (Q.drop 60) 10765 9 2 2 0 = vQ22_60 :=
  Dense.suffix (start := 60) (count := 12) qQ22_72 pQ22_60

private noncomputable def vQ22_48 : Nat :=
  sevenBlock! Q 10765 9 2 2 48 12 vQ22_60

private theorem pQ22_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 9 2 2 vQ22_60 = vQ22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_48 : Dense.pack (Q.drop 48) 10765 9 2 2 0 = vQ22_48 :=
  Dense.suffix (start := 48) (count := 12) qQ22_60 pQ22_48

private noncomputable def vQ22_36 : Nat :=
  sevenBlock! Q 10765 9 2 2 36 12 vQ22_48

private theorem pQ22_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 9 2 2 vQ22_48 = vQ22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_36 : Dense.pack (Q.drop 36) 10765 9 2 2 0 = vQ22_36 :=
  Dense.suffix (start := 36) (count := 12) qQ22_48 pQ22_36

private noncomputable def vQ22_24 : Nat :=
  sevenBlock! Q 10765 9 2 2 24 12 vQ22_36

private theorem pQ22_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 9 2 2 vQ22_36 = vQ22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_24 : Dense.pack (Q.drop 24) 10765 9 2 2 0 = vQ22_24 :=
  Dense.suffix (start := 24) (count := 12) qQ22_36 pQ22_24

private noncomputable def vQ22_12 : Nat :=
  sevenBlock! Q 10765 9 2 2 12 12 vQ22_24

private theorem pQ22_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 9 2 2 vQ22_24 = vQ22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_12 : Dense.pack (Q.drop 12) 10765 9 2 2 0 = vQ22_12 :=
  Dense.suffix (start := 12) (count := 12) qQ22_24 pQ22_12

private theorem pQ22_0 :
    Dense.pack (Q.take 12) 10765 9 2 2 vQ22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_0 : Dense.pack Q 10765 9 2 2 0 = result22 :=
  Dense.first (count := 12) qQ22_12 pQ22_0

theorem lightB22 : Dense.widePack P 10765 9 2 2 0 = Dense.widePack Q 10765 9 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP22_0,qQ22_0]

private noncomputable def vP24_192 : Nat :=
  sevenBlock! P 10765 34 2 4 192 3 0

private theorem qP24_192 : Dense.pack (P.drop 192) 10765 34 2 4 0 = vP24_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP24_184 : Nat :=
  sevenBlock! P 10765 34 2 4 184 8 vP24_192

private theorem pP24_184 :
    Dense.pack ((P.drop 184).take 8) 10765 34 2 4 vP24_192 = vP24_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_184 : Dense.pack (P.drop 184) 10765 34 2 4 0 = vP24_184 :=
  Dense.suffix (start := 184) (count := 8) qP24_192 pP24_184

private noncomputable def vP24_176 : Nat :=
  sevenBlock! P 10765 34 2 4 176 8 vP24_184

private theorem pP24_176 :
    Dense.pack ((P.drop 176).take 8) 10765 34 2 4 vP24_184 = vP24_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_176 : Dense.pack (P.drop 176) 10765 34 2 4 0 = vP24_176 :=
  Dense.suffix (start := 176) (count := 8) qP24_184 pP24_176

private noncomputable def vP24_168 : Nat :=
  sevenBlock! P 10765 34 2 4 168 8 vP24_176

private theorem pP24_168 :
    Dense.pack ((P.drop 168).take 8) 10765 34 2 4 vP24_176 = vP24_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_168 : Dense.pack (P.drop 168) 10765 34 2 4 0 = vP24_168 :=
  Dense.suffix (start := 168) (count := 8) qP24_176 pP24_168

private noncomputable def vP24_160 : Nat :=
  sevenBlock! P 10765 34 2 4 160 8 vP24_168

private theorem pP24_160 :
    Dense.pack ((P.drop 160).take 8) 10765 34 2 4 vP24_168 = vP24_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_160 : Dense.pack (P.drop 160) 10765 34 2 4 0 = vP24_160 :=
  Dense.suffix (start := 160) (count := 8) qP24_168 pP24_160

private noncomputable def vP24_152 : Nat :=
  sevenBlock! P 10765 34 2 4 152 8 vP24_160

private theorem pP24_152 :
    Dense.pack ((P.drop 152).take 8) 10765 34 2 4 vP24_160 = vP24_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_152 : Dense.pack (P.drop 152) 10765 34 2 4 0 = vP24_152 :=
  Dense.suffix (start := 152) (count := 8) qP24_160 pP24_152

private noncomputable def vP24_144 : Nat :=
  sevenBlock! P 10765 34 2 4 144 8 vP24_152

private theorem pP24_144 :
    Dense.pack ((P.drop 144).take 8) 10765 34 2 4 vP24_152 = vP24_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_144 : Dense.pack (P.drop 144) 10765 34 2 4 0 = vP24_144 :=
  Dense.suffix (start := 144) (count := 8) qP24_152 pP24_144

private noncomputable def vP24_136 : Nat :=
  sevenBlock! P 10765 34 2 4 136 8 vP24_144

private theorem pP24_136 :
    Dense.pack ((P.drop 136).take 8) 10765 34 2 4 vP24_144 = vP24_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_136 : Dense.pack (P.drop 136) 10765 34 2 4 0 = vP24_136 :=
  Dense.suffix (start := 136) (count := 8) qP24_144 pP24_136

private noncomputable def vP24_128 : Nat :=
  sevenBlock! P 10765 34 2 4 128 8 vP24_136

private theorem pP24_128 :
    Dense.pack ((P.drop 128).take 8) 10765 34 2 4 vP24_136 = vP24_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_128 : Dense.pack (P.drop 128) 10765 34 2 4 0 = vP24_128 :=
  Dense.suffix (start := 128) (count := 8) qP24_136 pP24_128

private noncomputable def vP24_120 : Nat :=
  sevenBlock! P 10765 34 2 4 120 8 vP24_128

private theorem pP24_120 :
    Dense.pack ((P.drop 120).take 8) 10765 34 2 4 vP24_128 = vP24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_120 : Dense.pack (P.drop 120) 10765 34 2 4 0 = vP24_120 :=
  Dense.suffix (start := 120) (count := 8) qP24_128 pP24_120

private noncomputable def vP24_112 : Nat :=
  sevenBlock! P 10765 34 2 4 112 8 vP24_120

private theorem pP24_112 :
    Dense.pack ((P.drop 112).take 8) 10765 34 2 4 vP24_120 = vP24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_112 : Dense.pack (P.drop 112) 10765 34 2 4 0 = vP24_112 :=
  Dense.suffix (start := 112) (count := 8) qP24_120 pP24_112

private noncomputable def vP24_104 : Nat :=
  sevenBlock! P 10765 34 2 4 104 8 vP24_112

private theorem pP24_104 :
    Dense.pack ((P.drop 104).take 8) 10765 34 2 4 vP24_112 = vP24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_104 : Dense.pack (P.drop 104) 10765 34 2 4 0 = vP24_104 :=
  Dense.suffix (start := 104) (count := 8) qP24_112 pP24_104

private noncomputable def vP24_96 : Nat :=
  sevenBlock! P 10765 34 2 4 96 8 vP24_104

private theorem pP24_96 :
    Dense.pack ((P.drop 96).take 8) 10765 34 2 4 vP24_104 = vP24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_96 : Dense.pack (P.drop 96) 10765 34 2 4 0 = vP24_96 :=
  Dense.suffix (start := 96) (count := 8) qP24_104 pP24_96

private noncomputable def vP24_88 : Nat :=
  sevenBlock! P 10765 34 2 4 88 8 vP24_96

private theorem pP24_88 :
    Dense.pack ((P.drop 88).take 8) 10765 34 2 4 vP24_96 = vP24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_88 : Dense.pack (P.drop 88) 10765 34 2 4 0 = vP24_88 :=
  Dense.suffix (start := 88) (count := 8) qP24_96 pP24_88

private noncomputable def vP24_80 : Nat :=
  sevenBlock! P 10765 34 2 4 80 8 vP24_88

private theorem pP24_80 :
    Dense.pack ((P.drop 80).take 8) 10765 34 2 4 vP24_88 = vP24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_80 : Dense.pack (P.drop 80) 10765 34 2 4 0 = vP24_80 :=
  Dense.suffix (start := 80) (count := 8) qP24_88 pP24_80

private noncomputable def vP24_72 : Nat :=
  sevenBlock! P 10765 34 2 4 72 8 vP24_80

private theorem pP24_72 :
    Dense.pack ((P.drop 72).take 8) 10765 34 2 4 vP24_80 = vP24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_72 : Dense.pack (P.drop 72) 10765 34 2 4 0 = vP24_72 :=
  Dense.suffix (start := 72) (count := 8) qP24_80 pP24_72

private noncomputable def vP24_64 : Nat :=
  sevenBlock! P 10765 34 2 4 64 8 vP24_72

private theorem pP24_64 :
    Dense.pack ((P.drop 64).take 8) 10765 34 2 4 vP24_72 = vP24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_64 : Dense.pack (P.drop 64) 10765 34 2 4 0 = vP24_64 :=
  Dense.suffix (start := 64) (count := 8) qP24_72 pP24_64

private noncomputable def vP24_56 : Nat :=
  sevenBlock! P 10765 34 2 4 56 8 vP24_64

private theorem pP24_56 :
    Dense.pack ((P.drop 56).take 8) 10765 34 2 4 vP24_64 = vP24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_56 : Dense.pack (P.drop 56) 10765 34 2 4 0 = vP24_56 :=
  Dense.suffix (start := 56) (count := 8) qP24_64 pP24_56

private noncomputable def vP24_48 : Nat :=
  sevenBlock! P 10765 34 2 4 48 8 vP24_56

private theorem pP24_48 :
    Dense.pack ((P.drop 48).take 8) 10765 34 2 4 vP24_56 = vP24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_48 : Dense.pack (P.drop 48) 10765 34 2 4 0 = vP24_48 :=
  Dense.suffix (start := 48) (count := 8) qP24_56 pP24_48

private noncomputable def vP24_40 : Nat :=
  sevenBlock! P 10765 34 2 4 40 8 vP24_48

private theorem pP24_40 :
    Dense.pack ((P.drop 40).take 8) 10765 34 2 4 vP24_48 = vP24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_40 : Dense.pack (P.drop 40) 10765 34 2 4 0 = vP24_40 :=
  Dense.suffix (start := 40) (count := 8) qP24_48 pP24_40

private noncomputable def vP24_32 : Nat :=
  sevenBlock! P 10765 34 2 4 32 8 vP24_40

private theorem pP24_32 :
    Dense.pack ((P.drop 32).take 8) 10765 34 2 4 vP24_40 = vP24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_32 : Dense.pack (P.drop 32) 10765 34 2 4 0 = vP24_32 :=
  Dense.suffix (start := 32) (count := 8) qP24_40 pP24_32

private noncomputable def vP24_24 : Nat :=
  sevenBlock! P 10765 34 2 4 24 8 vP24_32

private theorem pP24_24 :
    Dense.pack ((P.drop 24).take 8) 10765 34 2 4 vP24_32 = vP24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_24 : Dense.pack (P.drop 24) 10765 34 2 4 0 = vP24_24 :=
  Dense.suffix (start := 24) (count := 8) qP24_32 pP24_24

private noncomputable def vP24_16 : Nat :=
  sevenBlock! P 10765 34 2 4 16 8 vP24_24

private theorem pP24_16 :
    Dense.pack ((P.drop 16).take 8) 10765 34 2 4 vP24_24 = vP24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_16 : Dense.pack (P.drop 16) 10765 34 2 4 0 = vP24_16 :=
  Dense.suffix (start := 16) (count := 8) qP24_24 pP24_16

private noncomputable def vP24_8 : Nat :=
  sevenBlock! P 10765 34 2 4 8 8 vP24_16

private theorem pP24_8 :
    Dense.pack ((P.drop 8).take 8) 10765 34 2 4 vP24_16 = vP24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_8 : Dense.pack (P.drop 8) 10765 34 2 4 0 = vP24_8 :=
  Dense.suffix (start := 8) (count := 8) qP24_16 pP24_8

private noncomputable def result24 : Nat :=
  sevenBlock! P 10765 34 2 4 0 8 vP24_8

private theorem pP24_0 :
    Dense.pack (P.take 8) 10765 34 2 4 vP24_8 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_0 : Dense.pack P 10765 34 2 4 0 = result24 :=
  Dense.first (count := 8) qP24_8 pP24_0

private noncomputable def vQ24_192 : Nat :=
  sevenBlock! Q 10765 34 2 4 192 3 0

private theorem qQ24_192 : Dense.pack (Q.drop 192) 10765 34 2 4 0 = vQ24_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ24_184 : Nat :=
  sevenBlock! Q 10765 34 2 4 184 8 vQ24_192

private theorem pQ24_184 :
    Dense.pack ((Q.drop 184).take 8) 10765 34 2 4 vQ24_192 = vQ24_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_184 : Dense.pack (Q.drop 184) 10765 34 2 4 0 = vQ24_184 :=
  Dense.suffix (start := 184) (count := 8) qQ24_192 pQ24_184

private noncomputable def vQ24_176 : Nat :=
  sevenBlock! Q 10765 34 2 4 176 8 vQ24_184

private theorem pQ24_176 :
    Dense.pack ((Q.drop 176).take 8) 10765 34 2 4 vQ24_184 = vQ24_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_176 : Dense.pack (Q.drop 176) 10765 34 2 4 0 = vQ24_176 :=
  Dense.suffix (start := 176) (count := 8) qQ24_184 pQ24_176

private noncomputable def vQ24_168 : Nat :=
  sevenBlock! Q 10765 34 2 4 168 8 vQ24_176

private theorem pQ24_168 :
    Dense.pack ((Q.drop 168).take 8) 10765 34 2 4 vQ24_176 = vQ24_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_168 : Dense.pack (Q.drop 168) 10765 34 2 4 0 = vQ24_168 :=
  Dense.suffix (start := 168) (count := 8) qQ24_176 pQ24_168

private noncomputable def vQ24_160 : Nat :=
  sevenBlock! Q 10765 34 2 4 160 8 vQ24_168

private theorem pQ24_160 :
    Dense.pack ((Q.drop 160).take 8) 10765 34 2 4 vQ24_168 = vQ24_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_160 : Dense.pack (Q.drop 160) 10765 34 2 4 0 = vQ24_160 :=
  Dense.suffix (start := 160) (count := 8) qQ24_168 pQ24_160

private noncomputable def vQ24_152 : Nat :=
  sevenBlock! Q 10765 34 2 4 152 8 vQ24_160

private theorem pQ24_152 :
    Dense.pack ((Q.drop 152).take 8) 10765 34 2 4 vQ24_160 = vQ24_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_152 : Dense.pack (Q.drop 152) 10765 34 2 4 0 = vQ24_152 :=
  Dense.suffix (start := 152) (count := 8) qQ24_160 pQ24_152

private noncomputable def vQ24_144 : Nat :=
  sevenBlock! Q 10765 34 2 4 144 8 vQ24_152

private theorem pQ24_144 :
    Dense.pack ((Q.drop 144).take 8) 10765 34 2 4 vQ24_152 = vQ24_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_144 : Dense.pack (Q.drop 144) 10765 34 2 4 0 = vQ24_144 :=
  Dense.suffix (start := 144) (count := 8) qQ24_152 pQ24_144

private noncomputable def vQ24_136 : Nat :=
  sevenBlock! Q 10765 34 2 4 136 8 vQ24_144

private theorem pQ24_136 :
    Dense.pack ((Q.drop 136).take 8) 10765 34 2 4 vQ24_144 = vQ24_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_136 : Dense.pack (Q.drop 136) 10765 34 2 4 0 = vQ24_136 :=
  Dense.suffix (start := 136) (count := 8) qQ24_144 pQ24_136

private noncomputable def vQ24_128 : Nat :=
  sevenBlock! Q 10765 34 2 4 128 8 vQ24_136

private theorem pQ24_128 :
    Dense.pack ((Q.drop 128).take 8) 10765 34 2 4 vQ24_136 = vQ24_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_128 : Dense.pack (Q.drop 128) 10765 34 2 4 0 = vQ24_128 :=
  Dense.suffix (start := 128) (count := 8) qQ24_136 pQ24_128

private noncomputable def vQ24_120 : Nat :=
  sevenBlock! Q 10765 34 2 4 120 8 vQ24_128

private theorem pQ24_120 :
    Dense.pack ((Q.drop 120).take 8) 10765 34 2 4 vQ24_128 = vQ24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_120 : Dense.pack (Q.drop 120) 10765 34 2 4 0 = vQ24_120 :=
  Dense.suffix (start := 120) (count := 8) qQ24_128 pQ24_120

private noncomputable def vQ24_112 : Nat :=
  sevenBlock! Q 10765 34 2 4 112 8 vQ24_120

private theorem pQ24_112 :
    Dense.pack ((Q.drop 112).take 8) 10765 34 2 4 vQ24_120 = vQ24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_112 : Dense.pack (Q.drop 112) 10765 34 2 4 0 = vQ24_112 :=
  Dense.suffix (start := 112) (count := 8) qQ24_120 pQ24_112

private noncomputable def vQ24_104 : Nat :=
  sevenBlock! Q 10765 34 2 4 104 8 vQ24_112

private theorem pQ24_104 :
    Dense.pack ((Q.drop 104).take 8) 10765 34 2 4 vQ24_112 = vQ24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_104 : Dense.pack (Q.drop 104) 10765 34 2 4 0 = vQ24_104 :=
  Dense.suffix (start := 104) (count := 8) qQ24_112 pQ24_104

private noncomputable def vQ24_96 : Nat :=
  sevenBlock! Q 10765 34 2 4 96 8 vQ24_104

private theorem pQ24_96 :
    Dense.pack ((Q.drop 96).take 8) 10765 34 2 4 vQ24_104 = vQ24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_96 : Dense.pack (Q.drop 96) 10765 34 2 4 0 = vQ24_96 :=
  Dense.suffix (start := 96) (count := 8) qQ24_104 pQ24_96

private noncomputable def vQ24_88 : Nat :=
  sevenBlock! Q 10765 34 2 4 88 8 vQ24_96

private theorem pQ24_88 :
    Dense.pack ((Q.drop 88).take 8) 10765 34 2 4 vQ24_96 = vQ24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_88 : Dense.pack (Q.drop 88) 10765 34 2 4 0 = vQ24_88 :=
  Dense.suffix (start := 88) (count := 8) qQ24_96 pQ24_88

private noncomputable def vQ24_80 : Nat :=
  sevenBlock! Q 10765 34 2 4 80 8 vQ24_88

private theorem pQ24_80 :
    Dense.pack ((Q.drop 80).take 8) 10765 34 2 4 vQ24_88 = vQ24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_80 : Dense.pack (Q.drop 80) 10765 34 2 4 0 = vQ24_80 :=
  Dense.suffix (start := 80) (count := 8) qQ24_88 pQ24_80

private noncomputable def vQ24_72 : Nat :=
  sevenBlock! Q 10765 34 2 4 72 8 vQ24_80

private theorem pQ24_72 :
    Dense.pack ((Q.drop 72).take 8) 10765 34 2 4 vQ24_80 = vQ24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_72 : Dense.pack (Q.drop 72) 10765 34 2 4 0 = vQ24_72 :=
  Dense.suffix (start := 72) (count := 8) qQ24_80 pQ24_72

private noncomputable def vQ24_64 : Nat :=
  sevenBlock! Q 10765 34 2 4 64 8 vQ24_72

private theorem pQ24_64 :
    Dense.pack ((Q.drop 64).take 8) 10765 34 2 4 vQ24_72 = vQ24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_64 : Dense.pack (Q.drop 64) 10765 34 2 4 0 = vQ24_64 :=
  Dense.suffix (start := 64) (count := 8) qQ24_72 pQ24_64

private noncomputable def vQ24_56 : Nat :=
  sevenBlock! Q 10765 34 2 4 56 8 vQ24_64

private theorem pQ24_56 :
    Dense.pack ((Q.drop 56).take 8) 10765 34 2 4 vQ24_64 = vQ24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_56 : Dense.pack (Q.drop 56) 10765 34 2 4 0 = vQ24_56 :=
  Dense.suffix (start := 56) (count := 8) qQ24_64 pQ24_56

private noncomputable def vQ24_48 : Nat :=
  sevenBlock! Q 10765 34 2 4 48 8 vQ24_56

private theorem pQ24_48 :
    Dense.pack ((Q.drop 48).take 8) 10765 34 2 4 vQ24_56 = vQ24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_48 : Dense.pack (Q.drop 48) 10765 34 2 4 0 = vQ24_48 :=
  Dense.suffix (start := 48) (count := 8) qQ24_56 pQ24_48

private noncomputable def vQ24_40 : Nat :=
  sevenBlock! Q 10765 34 2 4 40 8 vQ24_48

private theorem pQ24_40 :
    Dense.pack ((Q.drop 40).take 8) 10765 34 2 4 vQ24_48 = vQ24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_40 : Dense.pack (Q.drop 40) 10765 34 2 4 0 = vQ24_40 :=
  Dense.suffix (start := 40) (count := 8) qQ24_48 pQ24_40

private noncomputable def vQ24_32 : Nat :=
  sevenBlock! Q 10765 34 2 4 32 8 vQ24_40

private theorem pQ24_32 :
    Dense.pack ((Q.drop 32).take 8) 10765 34 2 4 vQ24_40 = vQ24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_32 : Dense.pack (Q.drop 32) 10765 34 2 4 0 = vQ24_32 :=
  Dense.suffix (start := 32) (count := 8) qQ24_40 pQ24_32

private noncomputable def vQ24_24 : Nat :=
  sevenBlock! Q 10765 34 2 4 24 8 vQ24_32

private theorem pQ24_24 :
    Dense.pack ((Q.drop 24).take 8) 10765 34 2 4 vQ24_32 = vQ24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_24 : Dense.pack (Q.drop 24) 10765 34 2 4 0 = vQ24_24 :=
  Dense.suffix (start := 24) (count := 8) qQ24_32 pQ24_24

private noncomputable def vQ24_16 : Nat :=
  sevenBlock! Q 10765 34 2 4 16 8 vQ24_24

private theorem pQ24_16 :
    Dense.pack ((Q.drop 16).take 8) 10765 34 2 4 vQ24_24 = vQ24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_16 : Dense.pack (Q.drop 16) 10765 34 2 4 0 = vQ24_16 :=
  Dense.suffix (start := 16) (count := 8) qQ24_24 pQ24_16

private noncomputable def vQ24_8 : Nat :=
  sevenBlock! Q 10765 34 2 4 8 8 vQ24_16

private theorem pQ24_8 :
    Dense.pack ((Q.drop 8).take 8) 10765 34 2 4 vQ24_16 = vQ24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_8 : Dense.pack (Q.drop 8) 10765 34 2 4 0 = vQ24_8 :=
  Dense.suffix (start := 8) (count := 8) qQ24_16 pQ24_8

private theorem pQ24_0 :
    Dense.pack (Q.take 8) 10765 34 2 4 vQ24_8 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_0 : Dense.pack Q 10765 34 2 4 0 = result24 :=
  Dense.first (count := 8) qQ24_8 pQ24_0

theorem lightB24 : Dense.widePack P 10765 34 2 4 0 = Dense.widePack Q 10765 34 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP24_0,qQ24_0]

private noncomputable def vP25_192 : Nat :=
  sevenBlock! P 10765 27 2 5 192 3 0

private theorem qP25_192 : Dense.pack (P.drop 192) 10765 27 2 5 0 = vP25_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP25_184 : Nat :=
  sevenBlock! P 10765 27 2 5 184 8 vP25_192

private theorem pP25_184 :
    Dense.pack ((P.drop 184).take 8) 10765 27 2 5 vP25_192 = vP25_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_184 : Dense.pack (P.drop 184) 10765 27 2 5 0 = vP25_184 :=
  Dense.suffix (start := 184) (count := 8) qP25_192 pP25_184

private noncomputable def vP25_176 : Nat :=
  sevenBlock! P 10765 27 2 5 176 8 vP25_184

private theorem pP25_176 :
    Dense.pack ((P.drop 176).take 8) 10765 27 2 5 vP25_184 = vP25_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_176 : Dense.pack (P.drop 176) 10765 27 2 5 0 = vP25_176 :=
  Dense.suffix (start := 176) (count := 8) qP25_184 pP25_176

private noncomputable def vP25_168 : Nat :=
  sevenBlock! P 10765 27 2 5 168 8 vP25_176

private theorem pP25_168 :
    Dense.pack ((P.drop 168).take 8) 10765 27 2 5 vP25_176 = vP25_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_168 : Dense.pack (P.drop 168) 10765 27 2 5 0 = vP25_168 :=
  Dense.suffix (start := 168) (count := 8) qP25_176 pP25_168

private noncomputable def vP25_160 : Nat :=
  sevenBlock! P 10765 27 2 5 160 8 vP25_168

private theorem pP25_160 :
    Dense.pack ((P.drop 160).take 8) 10765 27 2 5 vP25_168 = vP25_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_160 : Dense.pack (P.drop 160) 10765 27 2 5 0 = vP25_160 :=
  Dense.suffix (start := 160) (count := 8) qP25_168 pP25_160

private noncomputable def vP25_152 : Nat :=
  sevenBlock! P 10765 27 2 5 152 8 vP25_160

private theorem pP25_152 :
    Dense.pack ((P.drop 152).take 8) 10765 27 2 5 vP25_160 = vP25_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_152 : Dense.pack (P.drop 152) 10765 27 2 5 0 = vP25_152 :=
  Dense.suffix (start := 152) (count := 8) qP25_160 pP25_152

private noncomputable def vP25_144 : Nat :=
  sevenBlock! P 10765 27 2 5 144 8 vP25_152

private theorem pP25_144 :
    Dense.pack ((P.drop 144).take 8) 10765 27 2 5 vP25_152 = vP25_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_144 : Dense.pack (P.drop 144) 10765 27 2 5 0 = vP25_144 :=
  Dense.suffix (start := 144) (count := 8) qP25_152 pP25_144

private noncomputable def vP25_136 : Nat :=
  sevenBlock! P 10765 27 2 5 136 8 vP25_144

private theorem pP25_136 :
    Dense.pack ((P.drop 136).take 8) 10765 27 2 5 vP25_144 = vP25_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_136 : Dense.pack (P.drop 136) 10765 27 2 5 0 = vP25_136 :=
  Dense.suffix (start := 136) (count := 8) qP25_144 pP25_136

private noncomputable def vP25_128 : Nat :=
  sevenBlock! P 10765 27 2 5 128 8 vP25_136

private theorem pP25_128 :
    Dense.pack ((P.drop 128).take 8) 10765 27 2 5 vP25_136 = vP25_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_128 : Dense.pack (P.drop 128) 10765 27 2 5 0 = vP25_128 :=
  Dense.suffix (start := 128) (count := 8) qP25_136 pP25_128

private noncomputable def vP25_120 : Nat :=
  sevenBlock! P 10765 27 2 5 120 8 vP25_128

private theorem pP25_120 :
    Dense.pack ((P.drop 120).take 8) 10765 27 2 5 vP25_128 = vP25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_120 : Dense.pack (P.drop 120) 10765 27 2 5 0 = vP25_120 :=
  Dense.suffix (start := 120) (count := 8) qP25_128 pP25_120

private noncomputable def vP25_112 : Nat :=
  sevenBlock! P 10765 27 2 5 112 8 vP25_120

private theorem pP25_112 :
    Dense.pack ((P.drop 112).take 8) 10765 27 2 5 vP25_120 = vP25_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_112 : Dense.pack (P.drop 112) 10765 27 2 5 0 = vP25_112 :=
  Dense.suffix (start := 112) (count := 8) qP25_120 pP25_112

private noncomputable def vP25_104 : Nat :=
  sevenBlock! P 10765 27 2 5 104 8 vP25_112

private theorem pP25_104 :
    Dense.pack ((P.drop 104).take 8) 10765 27 2 5 vP25_112 = vP25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_104 : Dense.pack (P.drop 104) 10765 27 2 5 0 = vP25_104 :=
  Dense.suffix (start := 104) (count := 8) qP25_112 pP25_104

private noncomputable def vP25_96 : Nat :=
  sevenBlock! P 10765 27 2 5 96 8 vP25_104

private theorem pP25_96 :
    Dense.pack ((P.drop 96).take 8) 10765 27 2 5 vP25_104 = vP25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_96 : Dense.pack (P.drop 96) 10765 27 2 5 0 = vP25_96 :=
  Dense.suffix (start := 96) (count := 8) qP25_104 pP25_96

private noncomputable def vP25_88 : Nat :=
  sevenBlock! P 10765 27 2 5 88 8 vP25_96

private theorem pP25_88 :
    Dense.pack ((P.drop 88).take 8) 10765 27 2 5 vP25_96 = vP25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_88 : Dense.pack (P.drop 88) 10765 27 2 5 0 = vP25_88 :=
  Dense.suffix (start := 88) (count := 8) qP25_96 pP25_88

private noncomputable def vP25_80 : Nat :=
  sevenBlock! P 10765 27 2 5 80 8 vP25_88

private theorem pP25_80 :
    Dense.pack ((P.drop 80).take 8) 10765 27 2 5 vP25_88 = vP25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_80 : Dense.pack (P.drop 80) 10765 27 2 5 0 = vP25_80 :=
  Dense.suffix (start := 80) (count := 8) qP25_88 pP25_80

private noncomputable def vP25_72 : Nat :=
  sevenBlock! P 10765 27 2 5 72 8 vP25_80

private theorem pP25_72 :
    Dense.pack ((P.drop 72).take 8) 10765 27 2 5 vP25_80 = vP25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_72 : Dense.pack (P.drop 72) 10765 27 2 5 0 = vP25_72 :=
  Dense.suffix (start := 72) (count := 8) qP25_80 pP25_72

private noncomputable def vP25_64 : Nat :=
  sevenBlock! P 10765 27 2 5 64 8 vP25_72

private theorem pP25_64 :
    Dense.pack ((P.drop 64).take 8) 10765 27 2 5 vP25_72 = vP25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_64 : Dense.pack (P.drop 64) 10765 27 2 5 0 = vP25_64 :=
  Dense.suffix (start := 64) (count := 8) qP25_72 pP25_64

private noncomputable def vP25_56 : Nat :=
  sevenBlock! P 10765 27 2 5 56 8 vP25_64

private theorem pP25_56 :
    Dense.pack ((P.drop 56).take 8) 10765 27 2 5 vP25_64 = vP25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_56 : Dense.pack (P.drop 56) 10765 27 2 5 0 = vP25_56 :=
  Dense.suffix (start := 56) (count := 8) qP25_64 pP25_56

private noncomputable def vP25_48 : Nat :=
  sevenBlock! P 10765 27 2 5 48 8 vP25_56

private theorem pP25_48 :
    Dense.pack ((P.drop 48).take 8) 10765 27 2 5 vP25_56 = vP25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_48 : Dense.pack (P.drop 48) 10765 27 2 5 0 = vP25_48 :=
  Dense.suffix (start := 48) (count := 8) qP25_56 pP25_48

private noncomputable def vP25_40 : Nat :=
  sevenBlock! P 10765 27 2 5 40 8 vP25_48

private theorem pP25_40 :
    Dense.pack ((P.drop 40).take 8) 10765 27 2 5 vP25_48 = vP25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_40 : Dense.pack (P.drop 40) 10765 27 2 5 0 = vP25_40 :=
  Dense.suffix (start := 40) (count := 8) qP25_48 pP25_40

private noncomputable def vP25_32 : Nat :=
  sevenBlock! P 10765 27 2 5 32 8 vP25_40

private theorem pP25_32 :
    Dense.pack ((P.drop 32).take 8) 10765 27 2 5 vP25_40 = vP25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_32 : Dense.pack (P.drop 32) 10765 27 2 5 0 = vP25_32 :=
  Dense.suffix (start := 32) (count := 8) qP25_40 pP25_32

private noncomputable def vP25_24 : Nat :=
  sevenBlock! P 10765 27 2 5 24 8 vP25_32

private theorem pP25_24 :
    Dense.pack ((P.drop 24).take 8) 10765 27 2 5 vP25_32 = vP25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_24 : Dense.pack (P.drop 24) 10765 27 2 5 0 = vP25_24 :=
  Dense.suffix (start := 24) (count := 8) qP25_32 pP25_24

private noncomputable def vP25_16 : Nat :=
  sevenBlock! P 10765 27 2 5 16 8 vP25_24

private theorem pP25_16 :
    Dense.pack ((P.drop 16).take 8) 10765 27 2 5 vP25_24 = vP25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_16 : Dense.pack (P.drop 16) 10765 27 2 5 0 = vP25_16 :=
  Dense.suffix (start := 16) (count := 8) qP25_24 pP25_16

private noncomputable def vP25_8 : Nat :=
  sevenBlock! P 10765 27 2 5 8 8 vP25_16

private theorem pP25_8 :
    Dense.pack ((P.drop 8).take 8) 10765 27 2 5 vP25_16 = vP25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_8 : Dense.pack (P.drop 8) 10765 27 2 5 0 = vP25_8 :=
  Dense.suffix (start := 8) (count := 8) qP25_16 pP25_8

private noncomputable def result25 : Nat :=
  sevenBlock! P 10765 27 2 5 0 8 vP25_8

private theorem pP25_0 :
    Dense.pack (P.take 8) 10765 27 2 5 vP25_8 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_0 : Dense.pack P 10765 27 2 5 0 = result25 :=
  Dense.first (count := 8) qP25_8 pP25_0

private noncomputable def vQ25_192 : Nat :=
  sevenBlock! Q 10765 27 2 5 192 3 0

private theorem qQ25_192 : Dense.pack (Q.drop 192) 10765 27 2 5 0 = vQ25_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ25_184 : Nat :=
  sevenBlock! Q 10765 27 2 5 184 8 vQ25_192

private theorem pQ25_184 :
    Dense.pack ((Q.drop 184).take 8) 10765 27 2 5 vQ25_192 = vQ25_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_184 : Dense.pack (Q.drop 184) 10765 27 2 5 0 = vQ25_184 :=
  Dense.suffix (start := 184) (count := 8) qQ25_192 pQ25_184

private noncomputable def vQ25_176 : Nat :=
  sevenBlock! Q 10765 27 2 5 176 8 vQ25_184

private theorem pQ25_176 :
    Dense.pack ((Q.drop 176).take 8) 10765 27 2 5 vQ25_184 = vQ25_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_176 : Dense.pack (Q.drop 176) 10765 27 2 5 0 = vQ25_176 :=
  Dense.suffix (start := 176) (count := 8) qQ25_184 pQ25_176

private noncomputable def vQ25_168 : Nat :=
  sevenBlock! Q 10765 27 2 5 168 8 vQ25_176

private theorem pQ25_168 :
    Dense.pack ((Q.drop 168).take 8) 10765 27 2 5 vQ25_176 = vQ25_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_168 : Dense.pack (Q.drop 168) 10765 27 2 5 0 = vQ25_168 :=
  Dense.suffix (start := 168) (count := 8) qQ25_176 pQ25_168

private noncomputable def vQ25_160 : Nat :=
  sevenBlock! Q 10765 27 2 5 160 8 vQ25_168

private theorem pQ25_160 :
    Dense.pack ((Q.drop 160).take 8) 10765 27 2 5 vQ25_168 = vQ25_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_160 : Dense.pack (Q.drop 160) 10765 27 2 5 0 = vQ25_160 :=
  Dense.suffix (start := 160) (count := 8) qQ25_168 pQ25_160

private noncomputable def vQ25_152 : Nat :=
  sevenBlock! Q 10765 27 2 5 152 8 vQ25_160

private theorem pQ25_152 :
    Dense.pack ((Q.drop 152).take 8) 10765 27 2 5 vQ25_160 = vQ25_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_152 : Dense.pack (Q.drop 152) 10765 27 2 5 0 = vQ25_152 :=
  Dense.suffix (start := 152) (count := 8) qQ25_160 pQ25_152

private noncomputable def vQ25_144 : Nat :=
  sevenBlock! Q 10765 27 2 5 144 8 vQ25_152

private theorem pQ25_144 :
    Dense.pack ((Q.drop 144).take 8) 10765 27 2 5 vQ25_152 = vQ25_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_144 : Dense.pack (Q.drop 144) 10765 27 2 5 0 = vQ25_144 :=
  Dense.suffix (start := 144) (count := 8) qQ25_152 pQ25_144

private noncomputable def vQ25_136 : Nat :=
  sevenBlock! Q 10765 27 2 5 136 8 vQ25_144

private theorem pQ25_136 :
    Dense.pack ((Q.drop 136).take 8) 10765 27 2 5 vQ25_144 = vQ25_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_136 : Dense.pack (Q.drop 136) 10765 27 2 5 0 = vQ25_136 :=
  Dense.suffix (start := 136) (count := 8) qQ25_144 pQ25_136

private noncomputable def vQ25_128 : Nat :=
  sevenBlock! Q 10765 27 2 5 128 8 vQ25_136

private theorem pQ25_128 :
    Dense.pack ((Q.drop 128).take 8) 10765 27 2 5 vQ25_136 = vQ25_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_128 : Dense.pack (Q.drop 128) 10765 27 2 5 0 = vQ25_128 :=
  Dense.suffix (start := 128) (count := 8) qQ25_136 pQ25_128

private noncomputable def vQ25_120 : Nat :=
  sevenBlock! Q 10765 27 2 5 120 8 vQ25_128

private theorem pQ25_120 :
    Dense.pack ((Q.drop 120).take 8) 10765 27 2 5 vQ25_128 = vQ25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_120 : Dense.pack (Q.drop 120) 10765 27 2 5 0 = vQ25_120 :=
  Dense.suffix (start := 120) (count := 8) qQ25_128 pQ25_120

private noncomputable def vQ25_112 : Nat :=
  sevenBlock! Q 10765 27 2 5 112 8 vQ25_120

private theorem pQ25_112 :
    Dense.pack ((Q.drop 112).take 8) 10765 27 2 5 vQ25_120 = vQ25_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_112 : Dense.pack (Q.drop 112) 10765 27 2 5 0 = vQ25_112 :=
  Dense.suffix (start := 112) (count := 8) qQ25_120 pQ25_112

private noncomputable def vQ25_104 : Nat :=
  sevenBlock! Q 10765 27 2 5 104 8 vQ25_112

private theorem pQ25_104 :
    Dense.pack ((Q.drop 104).take 8) 10765 27 2 5 vQ25_112 = vQ25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_104 : Dense.pack (Q.drop 104) 10765 27 2 5 0 = vQ25_104 :=
  Dense.suffix (start := 104) (count := 8) qQ25_112 pQ25_104

private noncomputable def vQ25_96 : Nat :=
  sevenBlock! Q 10765 27 2 5 96 8 vQ25_104

private theorem pQ25_96 :
    Dense.pack ((Q.drop 96).take 8) 10765 27 2 5 vQ25_104 = vQ25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_96 : Dense.pack (Q.drop 96) 10765 27 2 5 0 = vQ25_96 :=
  Dense.suffix (start := 96) (count := 8) qQ25_104 pQ25_96

private noncomputable def vQ25_88 : Nat :=
  sevenBlock! Q 10765 27 2 5 88 8 vQ25_96

private theorem pQ25_88 :
    Dense.pack ((Q.drop 88).take 8) 10765 27 2 5 vQ25_96 = vQ25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_88 : Dense.pack (Q.drop 88) 10765 27 2 5 0 = vQ25_88 :=
  Dense.suffix (start := 88) (count := 8) qQ25_96 pQ25_88

private noncomputable def vQ25_80 : Nat :=
  sevenBlock! Q 10765 27 2 5 80 8 vQ25_88

private theorem pQ25_80 :
    Dense.pack ((Q.drop 80).take 8) 10765 27 2 5 vQ25_88 = vQ25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_80 : Dense.pack (Q.drop 80) 10765 27 2 5 0 = vQ25_80 :=
  Dense.suffix (start := 80) (count := 8) qQ25_88 pQ25_80

private noncomputable def vQ25_72 : Nat :=
  sevenBlock! Q 10765 27 2 5 72 8 vQ25_80

private theorem pQ25_72 :
    Dense.pack ((Q.drop 72).take 8) 10765 27 2 5 vQ25_80 = vQ25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_72 : Dense.pack (Q.drop 72) 10765 27 2 5 0 = vQ25_72 :=
  Dense.suffix (start := 72) (count := 8) qQ25_80 pQ25_72

private noncomputable def vQ25_64 : Nat :=
  sevenBlock! Q 10765 27 2 5 64 8 vQ25_72

private theorem pQ25_64 :
    Dense.pack ((Q.drop 64).take 8) 10765 27 2 5 vQ25_72 = vQ25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_64 : Dense.pack (Q.drop 64) 10765 27 2 5 0 = vQ25_64 :=
  Dense.suffix (start := 64) (count := 8) qQ25_72 pQ25_64

private noncomputable def vQ25_56 : Nat :=
  sevenBlock! Q 10765 27 2 5 56 8 vQ25_64

private theorem pQ25_56 :
    Dense.pack ((Q.drop 56).take 8) 10765 27 2 5 vQ25_64 = vQ25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_56 : Dense.pack (Q.drop 56) 10765 27 2 5 0 = vQ25_56 :=
  Dense.suffix (start := 56) (count := 8) qQ25_64 pQ25_56

private noncomputable def vQ25_48 : Nat :=
  sevenBlock! Q 10765 27 2 5 48 8 vQ25_56

private theorem pQ25_48 :
    Dense.pack ((Q.drop 48).take 8) 10765 27 2 5 vQ25_56 = vQ25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_48 : Dense.pack (Q.drop 48) 10765 27 2 5 0 = vQ25_48 :=
  Dense.suffix (start := 48) (count := 8) qQ25_56 pQ25_48

private noncomputable def vQ25_40 : Nat :=
  sevenBlock! Q 10765 27 2 5 40 8 vQ25_48

private theorem pQ25_40 :
    Dense.pack ((Q.drop 40).take 8) 10765 27 2 5 vQ25_48 = vQ25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_40 : Dense.pack (Q.drop 40) 10765 27 2 5 0 = vQ25_40 :=
  Dense.suffix (start := 40) (count := 8) qQ25_48 pQ25_40

private noncomputable def vQ25_32 : Nat :=
  sevenBlock! Q 10765 27 2 5 32 8 vQ25_40

private theorem pQ25_32 :
    Dense.pack ((Q.drop 32).take 8) 10765 27 2 5 vQ25_40 = vQ25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_32 : Dense.pack (Q.drop 32) 10765 27 2 5 0 = vQ25_32 :=
  Dense.suffix (start := 32) (count := 8) qQ25_40 pQ25_32

private noncomputable def vQ25_24 : Nat :=
  sevenBlock! Q 10765 27 2 5 24 8 vQ25_32

private theorem pQ25_24 :
    Dense.pack ((Q.drop 24).take 8) 10765 27 2 5 vQ25_32 = vQ25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_24 : Dense.pack (Q.drop 24) 10765 27 2 5 0 = vQ25_24 :=
  Dense.suffix (start := 24) (count := 8) qQ25_32 pQ25_24

private noncomputable def vQ25_16 : Nat :=
  sevenBlock! Q 10765 27 2 5 16 8 vQ25_24

private theorem pQ25_16 :
    Dense.pack ((Q.drop 16).take 8) 10765 27 2 5 vQ25_24 = vQ25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_16 : Dense.pack (Q.drop 16) 10765 27 2 5 0 = vQ25_16 :=
  Dense.suffix (start := 16) (count := 8) qQ25_24 pQ25_16

private noncomputable def vQ25_8 : Nat :=
  sevenBlock! Q 10765 27 2 5 8 8 vQ25_16

private theorem pQ25_8 :
    Dense.pack ((Q.drop 8).take 8) 10765 27 2 5 vQ25_16 = vQ25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_8 : Dense.pack (Q.drop 8) 10765 27 2 5 0 = vQ25_8 :=
  Dense.suffix (start := 8) (count := 8) qQ25_16 pQ25_8

private theorem pQ25_0 :
    Dense.pack (Q.take 8) 10765 27 2 5 vQ25_8 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_0 : Dense.pack Q 10765 27 2 5 0 = result25 :=
  Dense.first (count := 8) qQ25_8 pQ25_0

theorem lightB25 : Dense.widePack P 10765 27 2 5 0 = Dense.widePack Q 10765 27 2 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP25_0,qQ25_0]

end Erdos699.Peaks.Eight.Ord0341.P194
