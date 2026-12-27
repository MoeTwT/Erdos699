module

public import Erdos699.EightOrd0341Poly194AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for the smaller multiplicities of form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL21_192 : Nat :=
  sevenBlock! L 10765 11 2 1 192 3 0

private theorem qL21_192 : Dense.pack (L.drop 192) 10765 11 2 1 0 = vL21_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL21_180 : Nat :=
  sevenBlock! L 10765 11 2 1 180 12 vL21_192

private theorem pL21_180 :
    Dense.pack ((L.drop 180).take 12) 10765 11 2 1 vL21_192 = vL21_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_180 : Dense.pack (L.drop 180) 10765 11 2 1 0 = vL21_180 :=
  Dense.suffix (start := 180) (count := 12) qL21_192 pL21_180

private noncomputable def vL21_168 : Nat :=
  sevenBlock! L 10765 11 2 1 168 12 vL21_180

private theorem pL21_168 :
    Dense.pack ((L.drop 168).take 12) 10765 11 2 1 vL21_180 = vL21_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_168 : Dense.pack (L.drop 168) 10765 11 2 1 0 = vL21_168 :=
  Dense.suffix (start := 168) (count := 12) qL21_180 pL21_168

private noncomputable def vL21_156 : Nat :=
  sevenBlock! L 10765 11 2 1 156 12 vL21_168

private theorem pL21_156 :
    Dense.pack ((L.drop 156).take 12) 10765 11 2 1 vL21_168 = vL21_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_156 : Dense.pack (L.drop 156) 10765 11 2 1 0 = vL21_156 :=
  Dense.suffix (start := 156) (count := 12) qL21_168 pL21_156

private noncomputable def vL21_144 : Nat :=
  sevenBlock! L 10765 11 2 1 144 12 vL21_156

private theorem pL21_144 :
    Dense.pack ((L.drop 144).take 12) 10765 11 2 1 vL21_156 = vL21_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_144 : Dense.pack (L.drop 144) 10765 11 2 1 0 = vL21_144 :=
  Dense.suffix (start := 144) (count := 12) qL21_156 pL21_144

private noncomputable def vL21_132 : Nat :=
  sevenBlock! L 10765 11 2 1 132 12 vL21_144

private theorem pL21_132 :
    Dense.pack ((L.drop 132).take 12) 10765 11 2 1 vL21_144 = vL21_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_132 : Dense.pack (L.drop 132) 10765 11 2 1 0 = vL21_132 :=
  Dense.suffix (start := 132) (count := 12) qL21_144 pL21_132

private noncomputable def vL21_120 : Nat :=
  sevenBlock! L 10765 11 2 1 120 12 vL21_132

private theorem pL21_120 :
    Dense.pack ((L.drop 120).take 12) 10765 11 2 1 vL21_132 = vL21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_120 : Dense.pack (L.drop 120) 10765 11 2 1 0 = vL21_120 :=
  Dense.suffix (start := 120) (count := 12) qL21_132 pL21_120

private noncomputable def vL21_108 : Nat :=
  sevenBlock! L 10765 11 2 1 108 12 vL21_120

private theorem pL21_108 :
    Dense.pack ((L.drop 108).take 12) 10765 11 2 1 vL21_120 = vL21_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_108 : Dense.pack (L.drop 108) 10765 11 2 1 0 = vL21_108 :=
  Dense.suffix (start := 108) (count := 12) qL21_120 pL21_108

private noncomputable def vL21_96 : Nat :=
  sevenBlock! L 10765 11 2 1 96 12 vL21_108

private theorem pL21_96 :
    Dense.pack ((L.drop 96).take 12) 10765 11 2 1 vL21_108 = vL21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_96 : Dense.pack (L.drop 96) 10765 11 2 1 0 = vL21_96 :=
  Dense.suffix (start := 96) (count := 12) qL21_108 pL21_96

private noncomputable def vL21_84 : Nat :=
  sevenBlock! L 10765 11 2 1 84 12 vL21_96

private theorem pL21_84 :
    Dense.pack ((L.drop 84).take 12) 10765 11 2 1 vL21_96 = vL21_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_84 : Dense.pack (L.drop 84) 10765 11 2 1 0 = vL21_84 :=
  Dense.suffix (start := 84) (count := 12) qL21_96 pL21_84

private noncomputable def vL21_72 : Nat :=
  sevenBlock! L 10765 11 2 1 72 12 vL21_84

private theorem pL21_72 :
    Dense.pack ((L.drop 72).take 12) 10765 11 2 1 vL21_84 = vL21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_72 : Dense.pack (L.drop 72) 10765 11 2 1 0 = vL21_72 :=
  Dense.suffix (start := 72) (count := 12) qL21_84 pL21_72

private noncomputable def vL21_60 : Nat :=
  sevenBlock! L 10765 11 2 1 60 12 vL21_72

private theorem pL21_60 :
    Dense.pack ((L.drop 60).take 12) 10765 11 2 1 vL21_72 = vL21_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_60 : Dense.pack (L.drop 60) 10765 11 2 1 0 = vL21_60 :=
  Dense.suffix (start := 60) (count := 12) qL21_72 pL21_60

private noncomputable def vL21_48 : Nat :=
  sevenBlock! L 10765 11 2 1 48 12 vL21_60

private theorem pL21_48 :
    Dense.pack ((L.drop 48).take 12) 10765 11 2 1 vL21_60 = vL21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_48 : Dense.pack (L.drop 48) 10765 11 2 1 0 = vL21_48 :=
  Dense.suffix (start := 48) (count := 12) qL21_60 pL21_48

private noncomputable def vL21_36 : Nat :=
  sevenBlock! L 10765 11 2 1 36 12 vL21_48

private theorem pL21_36 :
    Dense.pack ((L.drop 36).take 12) 10765 11 2 1 vL21_48 = vL21_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_36 : Dense.pack (L.drop 36) 10765 11 2 1 0 = vL21_36 :=
  Dense.suffix (start := 36) (count := 12) qL21_48 pL21_36

private noncomputable def vL21_24 : Nat :=
  sevenBlock! L 10765 11 2 1 24 12 vL21_36

private theorem pL21_24 :
    Dense.pack ((L.drop 24).take 12) 10765 11 2 1 vL21_36 = vL21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_24 : Dense.pack (L.drop 24) 10765 11 2 1 0 = vL21_24 :=
  Dense.suffix (start := 24) (count := 12) qL21_36 pL21_24

private noncomputable def vL21_12 : Nat :=
  sevenBlock! L 10765 11 2 1 12 12 vL21_24

private theorem pL21_12 :
    Dense.pack ((L.drop 12).take 12) 10765 11 2 1 vL21_24 = vL21_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_12 : Dense.pack (L.drop 12) 10765 11 2 1 0 = vL21_12 :=
  Dense.suffix (start := 12) (count := 12) qL21_24 pL21_12

private noncomputable def result21 : Nat :=
  sevenBlock! L 10765 11 2 1 0 12 vL21_12

private theorem pL21_0 :
    Dense.pack (L.take 12) 10765 11 2 1 vL21_12 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_0 : Dense.pack L 10765 11 2 1 0 = result21 :=
  Dense.first (count := 12) qL21_12 pL21_0

private noncomputable def vR21_192 : Nat :=
  sevenBlock! R 10765 11 2 1 192 3 0

private theorem qR21_192 : Dense.pack (R.drop 192) 10765 11 2 1 0 = vR21_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR21_180 : Nat :=
  sevenBlock! R 10765 11 2 1 180 12 vR21_192

private theorem pR21_180 :
    Dense.pack ((R.drop 180).take 12) 10765 11 2 1 vR21_192 = vR21_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_180 : Dense.pack (R.drop 180) 10765 11 2 1 0 = vR21_180 :=
  Dense.suffix (start := 180) (count := 12) qR21_192 pR21_180

private noncomputable def vR21_168 : Nat :=
  sevenBlock! R 10765 11 2 1 168 12 vR21_180

private theorem pR21_168 :
    Dense.pack ((R.drop 168).take 12) 10765 11 2 1 vR21_180 = vR21_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_168 : Dense.pack (R.drop 168) 10765 11 2 1 0 = vR21_168 :=
  Dense.suffix (start := 168) (count := 12) qR21_180 pR21_168

private noncomputable def vR21_156 : Nat :=
  sevenBlock! R 10765 11 2 1 156 12 vR21_168

private theorem pR21_156 :
    Dense.pack ((R.drop 156).take 12) 10765 11 2 1 vR21_168 = vR21_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_156 : Dense.pack (R.drop 156) 10765 11 2 1 0 = vR21_156 :=
  Dense.suffix (start := 156) (count := 12) qR21_168 pR21_156

private noncomputable def vR21_144 : Nat :=
  sevenBlock! R 10765 11 2 1 144 12 vR21_156

private theorem pR21_144 :
    Dense.pack ((R.drop 144).take 12) 10765 11 2 1 vR21_156 = vR21_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_144 : Dense.pack (R.drop 144) 10765 11 2 1 0 = vR21_144 :=
  Dense.suffix (start := 144) (count := 12) qR21_156 pR21_144

private noncomputable def vR21_132 : Nat :=
  sevenBlock! R 10765 11 2 1 132 12 vR21_144

private theorem pR21_132 :
    Dense.pack ((R.drop 132).take 12) 10765 11 2 1 vR21_144 = vR21_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_132 : Dense.pack (R.drop 132) 10765 11 2 1 0 = vR21_132 :=
  Dense.suffix (start := 132) (count := 12) qR21_144 pR21_132

private noncomputable def vR21_120 : Nat :=
  sevenBlock! R 10765 11 2 1 120 12 vR21_132

private theorem pR21_120 :
    Dense.pack ((R.drop 120).take 12) 10765 11 2 1 vR21_132 = vR21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_120 : Dense.pack (R.drop 120) 10765 11 2 1 0 = vR21_120 :=
  Dense.suffix (start := 120) (count := 12) qR21_132 pR21_120

private noncomputable def vR21_108 : Nat :=
  sevenBlock! R 10765 11 2 1 108 12 vR21_120

private theorem pR21_108 :
    Dense.pack ((R.drop 108).take 12) 10765 11 2 1 vR21_120 = vR21_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_108 : Dense.pack (R.drop 108) 10765 11 2 1 0 = vR21_108 :=
  Dense.suffix (start := 108) (count := 12) qR21_120 pR21_108

private noncomputable def vR21_96 : Nat :=
  sevenBlock! R 10765 11 2 1 96 12 vR21_108

private theorem pR21_96 :
    Dense.pack ((R.drop 96).take 12) 10765 11 2 1 vR21_108 = vR21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_96 : Dense.pack (R.drop 96) 10765 11 2 1 0 = vR21_96 :=
  Dense.suffix (start := 96) (count := 12) qR21_108 pR21_96

private noncomputable def vR21_84 : Nat :=
  sevenBlock! R 10765 11 2 1 84 12 vR21_96

private theorem pR21_84 :
    Dense.pack ((R.drop 84).take 12) 10765 11 2 1 vR21_96 = vR21_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_84 : Dense.pack (R.drop 84) 10765 11 2 1 0 = vR21_84 :=
  Dense.suffix (start := 84) (count := 12) qR21_96 pR21_84

private noncomputable def vR21_72 : Nat :=
  sevenBlock! R 10765 11 2 1 72 12 vR21_84

private theorem pR21_72 :
    Dense.pack ((R.drop 72).take 12) 10765 11 2 1 vR21_84 = vR21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_72 : Dense.pack (R.drop 72) 10765 11 2 1 0 = vR21_72 :=
  Dense.suffix (start := 72) (count := 12) qR21_84 pR21_72

private noncomputable def vR21_60 : Nat :=
  sevenBlock! R 10765 11 2 1 60 12 vR21_72

private theorem pR21_60 :
    Dense.pack ((R.drop 60).take 12) 10765 11 2 1 vR21_72 = vR21_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_60 : Dense.pack (R.drop 60) 10765 11 2 1 0 = vR21_60 :=
  Dense.suffix (start := 60) (count := 12) qR21_72 pR21_60

private noncomputable def vR21_48 : Nat :=
  sevenBlock! R 10765 11 2 1 48 12 vR21_60

private theorem pR21_48 :
    Dense.pack ((R.drop 48).take 12) 10765 11 2 1 vR21_60 = vR21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_48 : Dense.pack (R.drop 48) 10765 11 2 1 0 = vR21_48 :=
  Dense.suffix (start := 48) (count := 12) qR21_60 pR21_48

private noncomputable def vR21_36 : Nat :=
  sevenBlock! R 10765 11 2 1 36 12 vR21_48

private theorem pR21_36 :
    Dense.pack ((R.drop 36).take 12) 10765 11 2 1 vR21_48 = vR21_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_36 : Dense.pack (R.drop 36) 10765 11 2 1 0 = vR21_36 :=
  Dense.suffix (start := 36) (count := 12) qR21_48 pR21_36

private noncomputable def vR21_24 : Nat :=
  sevenBlock! R 10765 11 2 1 24 12 vR21_36

private theorem pR21_24 :
    Dense.pack ((R.drop 24).take 12) 10765 11 2 1 vR21_36 = vR21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_24 : Dense.pack (R.drop 24) 10765 11 2 1 0 = vR21_24 :=
  Dense.suffix (start := 24) (count := 12) qR21_36 pR21_24

private noncomputable def vR21_12 : Nat :=
  sevenBlock! R 10765 11 2 1 12 12 vR21_24

private theorem pR21_12 :
    Dense.pack ((R.drop 12).take 12) 10765 11 2 1 vR21_24 = vR21_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_12 : Dense.pack (R.drop 12) 10765 11 2 1 0 = vR21_12 :=
  Dense.suffix (start := 12) (count := 12) qR21_24 pR21_12

private theorem pR21_0 :
    Dense.pack (R.take 12) 10765 11 2 1 vR21_12 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_0 : Dense.pack R 10765 11 2 1 0 = result21 :=
  Dense.first (count := 12) qR21_12 pR21_0

theorem lightA21 : Dense.widePack L 10765 11 2 1 0 = Dense.widePack R 10765 11 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL21_0,qR21_0]

private noncomputable def vL22_192 : Nat :=
  sevenBlock! L 10765 9 2 2 192 3 0

private theorem qL22_192 : Dense.pack (L.drop 192) 10765 9 2 2 0 = vL22_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL22_180 : Nat :=
  sevenBlock! L 10765 9 2 2 180 12 vL22_192

private theorem pL22_180 :
    Dense.pack ((L.drop 180).take 12) 10765 9 2 2 vL22_192 = vL22_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_180 : Dense.pack (L.drop 180) 10765 9 2 2 0 = vL22_180 :=
  Dense.suffix (start := 180) (count := 12) qL22_192 pL22_180

private noncomputable def vL22_168 : Nat :=
  sevenBlock! L 10765 9 2 2 168 12 vL22_180

private theorem pL22_168 :
    Dense.pack ((L.drop 168).take 12) 10765 9 2 2 vL22_180 = vL22_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_168 : Dense.pack (L.drop 168) 10765 9 2 2 0 = vL22_168 :=
  Dense.suffix (start := 168) (count := 12) qL22_180 pL22_168

private noncomputable def vL22_156 : Nat :=
  sevenBlock! L 10765 9 2 2 156 12 vL22_168

private theorem pL22_156 :
    Dense.pack ((L.drop 156).take 12) 10765 9 2 2 vL22_168 = vL22_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_156 : Dense.pack (L.drop 156) 10765 9 2 2 0 = vL22_156 :=
  Dense.suffix (start := 156) (count := 12) qL22_168 pL22_156

private noncomputable def vL22_144 : Nat :=
  sevenBlock! L 10765 9 2 2 144 12 vL22_156

private theorem pL22_144 :
    Dense.pack ((L.drop 144).take 12) 10765 9 2 2 vL22_156 = vL22_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_144 : Dense.pack (L.drop 144) 10765 9 2 2 0 = vL22_144 :=
  Dense.suffix (start := 144) (count := 12) qL22_156 pL22_144

private noncomputable def vL22_132 : Nat :=
  sevenBlock! L 10765 9 2 2 132 12 vL22_144

private theorem pL22_132 :
    Dense.pack ((L.drop 132).take 12) 10765 9 2 2 vL22_144 = vL22_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_132 : Dense.pack (L.drop 132) 10765 9 2 2 0 = vL22_132 :=
  Dense.suffix (start := 132) (count := 12) qL22_144 pL22_132

private noncomputable def vL22_120 : Nat :=
  sevenBlock! L 10765 9 2 2 120 12 vL22_132

private theorem pL22_120 :
    Dense.pack ((L.drop 120).take 12) 10765 9 2 2 vL22_132 = vL22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_120 : Dense.pack (L.drop 120) 10765 9 2 2 0 = vL22_120 :=
  Dense.suffix (start := 120) (count := 12) qL22_132 pL22_120

private noncomputable def vL22_108 : Nat :=
  sevenBlock! L 10765 9 2 2 108 12 vL22_120

private theorem pL22_108 :
    Dense.pack ((L.drop 108).take 12) 10765 9 2 2 vL22_120 = vL22_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_108 : Dense.pack (L.drop 108) 10765 9 2 2 0 = vL22_108 :=
  Dense.suffix (start := 108) (count := 12) qL22_120 pL22_108

private noncomputable def vL22_96 : Nat :=
  sevenBlock! L 10765 9 2 2 96 12 vL22_108

private theorem pL22_96 :
    Dense.pack ((L.drop 96).take 12) 10765 9 2 2 vL22_108 = vL22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_96 : Dense.pack (L.drop 96) 10765 9 2 2 0 = vL22_96 :=
  Dense.suffix (start := 96) (count := 12) qL22_108 pL22_96

private noncomputable def vL22_84 : Nat :=
  sevenBlock! L 10765 9 2 2 84 12 vL22_96

private theorem pL22_84 :
    Dense.pack ((L.drop 84).take 12) 10765 9 2 2 vL22_96 = vL22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_84 : Dense.pack (L.drop 84) 10765 9 2 2 0 = vL22_84 :=
  Dense.suffix (start := 84) (count := 12) qL22_96 pL22_84

private noncomputable def vL22_72 : Nat :=
  sevenBlock! L 10765 9 2 2 72 12 vL22_84

private theorem pL22_72 :
    Dense.pack ((L.drop 72).take 12) 10765 9 2 2 vL22_84 = vL22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_72 : Dense.pack (L.drop 72) 10765 9 2 2 0 = vL22_72 :=
  Dense.suffix (start := 72) (count := 12) qL22_84 pL22_72

private noncomputable def vL22_60 : Nat :=
  sevenBlock! L 10765 9 2 2 60 12 vL22_72

private theorem pL22_60 :
    Dense.pack ((L.drop 60).take 12) 10765 9 2 2 vL22_72 = vL22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_60 : Dense.pack (L.drop 60) 10765 9 2 2 0 = vL22_60 :=
  Dense.suffix (start := 60) (count := 12) qL22_72 pL22_60

private noncomputable def vL22_48 : Nat :=
  sevenBlock! L 10765 9 2 2 48 12 vL22_60

private theorem pL22_48 :
    Dense.pack ((L.drop 48).take 12) 10765 9 2 2 vL22_60 = vL22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_48 : Dense.pack (L.drop 48) 10765 9 2 2 0 = vL22_48 :=
  Dense.suffix (start := 48) (count := 12) qL22_60 pL22_48

private noncomputable def vL22_36 : Nat :=
  sevenBlock! L 10765 9 2 2 36 12 vL22_48

private theorem pL22_36 :
    Dense.pack ((L.drop 36).take 12) 10765 9 2 2 vL22_48 = vL22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_36 : Dense.pack (L.drop 36) 10765 9 2 2 0 = vL22_36 :=
  Dense.suffix (start := 36) (count := 12) qL22_48 pL22_36

private noncomputable def vL22_24 : Nat :=
  sevenBlock! L 10765 9 2 2 24 12 vL22_36

private theorem pL22_24 :
    Dense.pack ((L.drop 24).take 12) 10765 9 2 2 vL22_36 = vL22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_24 : Dense.pack (L.drop 24) 10765 9 2 2 0 = vL22_24 :=
  Dense.suffix (start := 24) (count := 12) qL22_36 pL22_24

private noncomputable def vL22_12 : Nat :=
  sevenBlock! L 10765 9 2 2 12 12 vL22_24

private theorem pL22_12 :
    Dense.pack ((L.drop 12).take 12) 10765 9 2 2 vL22_24 = vL22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_12 : Dense.pack (L.drop 12) 10765 9 2 2 0 = vL22_12 :=
  Dense.suffix (start := 12) (count := 12) qL22_24 pL22_12

private noncomputable def result22 : Nat :=
  sevenBlock! L 10765 9 2 2 0 12 vL22_12

private theorem pL22_0 :
    Dense.pack (L.take 12) 10765 9 2 2 vL22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_0 : Dense.pack L 10765 9 2 2 0 = result22 :=
  Dense.first (count := 12) qL22_12 pL22_0

private noncomputable def vR22_192 : Nat :=
  sevenBlock! R 10765 9 2 2 192 3 0

private theorem qR22_192 : Dense.pack (R.drop 192) 10765 9 2 2 0 = vR22_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR22_180 : Nat :=
  sevenBlock! R 10765 9 2 2 180 12 vR22_192

private theorem pR22_180 :
    Dense.pack ((R.drop 180).take 12) 10765 9 2 2 vR22_192 = vR22_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_180 : Dense.pack (R.drop 180) 10765 9 2 2 0 = vR22_180 :=
  Dense.suffix (start := 180) (count := 12) qR22_192 pR22_180

private noncomputable def vR22_168 : Nat :=
  sevenBlock! R 10765 9 2 2 168 12 vR22_180

private theorem pR22_168 :
    Dense.pack ((R.drop 168).take 12) 10765 9 2 2 vR22_180 = vR22_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_168 : Dense.pack (R.drop 168) 10765 9 2 2 0 = vR22_168 :=
  Dense.suffix (start := 168) (count := 12) qR22_180 pR22_168

private noncomputable def vR22_156 : Nat :=
  sevenBlock! R 10765 9 2 2 156 12 vR22_168

private theorem pR22_156 :
    Dense.pack ((R.drop 156).take 12) 10765 9 2 2 vR22_168 = vR22_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_156 : Dense.pack (R.drop 156) 10765 9 2 2 0 = vR22_156 :=
  Dense.suffix (start := 156) (count := 12) qR22_168 pR22_156

private noncomputable def vR22_144 : Nat :=
  sevenBlock! R 10765 9 2 2 144 12 vR22_156

private theorem pR22_144 :
    Dense.pack ((R.drop 144).take 12) 10765 9 2 2 vR22_156 = vR22_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_144 : Dense.pack (R.drop 144) 10765 9 2 2 0 = vR22_144 :=
  Dense.suffix (start := 144) (count := 12) qR22_156 pR22_144

private noncomputable def vR22_132 : Nat :=
  sevenBlock! R 10765 9 2 2 132 12 vR22_144

private theorem pR22_132 :
    Dense.pack ((R.drop 132).take 12) 10765 9 2 2 vR22_144 = vR22_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_132 : Dense.pack (R.drop 132) 10765 9 2 2 0 = vR22_132 :=
  Dense.suffix (start := 132) (count := 12) qR22_144 pR22_132

private noncomputable def vR22_120 : Nat :=
  sevenBlock! R 10765 9 2 2 120 12 vR22_132

private theorem pR22_120 :
    Dense.pack ((R.drop 120).take 12) 10765 9 2 2 vR22_132 = vR22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_120 : Dense.pack (R.drop 120) 10765 9 2 2 0 = vR22_120 :=
  Dense.suffix (start := 120) (count := 12) qR22_132 pR22_120

private noncomputable def vR22_108 : Nat :=
  sevenBlock! R 10765 9 2 2 108 12 vR22_120

private theorem pR22_108 :
    Dense.pack ((R.drop 108).take 12) 10765 9 2 2 vR22_120 = vR22_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_108 : Dense.pack (R.drop 108) 10765 9 2 2 0 = vR22_108 :=
  Dense.suffix (start := 108) (count := 12) qR22_120 pR22_108

private noncomputable def vR22_96 : Nat :=
  sevenBlock! R 10765 9 2 2 96 12 vR22_108

private theorem pR22_96 :
    Dense.pack ((R.drop 96).take 12) 10765 9 2 2 vR22_108 = vR22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_96 : Dense.pack (R.drop 96) 10765 9 2 2 0 = vR22_96 :=
  Dense.suffix (start := 96) (count := 12) qR22_108 pR22_96

private noncomputable def vR22_84 : Nat :=
  sevenBlock! R 10765 9 2 2 84 12 vR22_96

private theorem pR22_84 :
    Dense.pack ((R.drop 84).take 12) 10765 9 2 2 vR22_96 = vR22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_84 : Dense.pack (R.drop 84) 10765 9 2 2 0 = vR22_84 :=
  Dense.suffix (start := 84) (count := 12) qR22_96 pR22_84

private noncomputable def vR22_72 : Nat :=
  sevenBlock! R 10765 9 2 2 72 12 vR22_84

private theorem pR22_72 :
    Dense.pack ((R.drop 72).take 12) 10765 9 2 2 vR22_84 = vR22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_72 : Dense.pack (R.drop 72) 10765 9 2 2 0 = vR22_72 :=
  Dense.suffix (start := 72) (count := 12) qR22_84 pR22_72

private noncomputable def vR22_60 : Nat :=
  sevenBlock! R 10765 9 2 2 60 12 vR22_72

private theorem pR22_60 :
    Dense.pack ((R.drop 60).take 12) 10765 9 2 2 vR22_72 = vR22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_60 : Dense.pack (R.drop 60) 10765 9 2 2 0 = vR22_60 :=
  Dense.suffix (start := 60) (count := 12) qR22_72 pR22_60

private noncomputable def vR22_48 : Nat :=
  sevenBlock! R 10765 9 2 2 48 12 vR22_60

private theorem pR22_48 :
    Dense.pack ((R.drop 48).take 12) 10765 9 2 2 vR22_60 = vR22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_48 : Dense.pack (R.drop 48) 10765 9 2 2 0 = vR22_48 :=
  Dense.suffix (start := 48) (count := 12) qR22_60 pR22_48

private noncomputable def vR22_36 : Nat :=
  sevenBlock! R 10765 9 2 2 36 12 vR22_48

private theorem pR22_36 :
    Dense.pack ((R.drop 36).take 12) 10765 9 2 2 vR22_48 = vR22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_36 : Dense.pack (R.drop 36) 10765 9 2 2 0 = vR22_36 :=
  Dense.suffix (start := 36) (count := 12) qR22_48 pR22_36

private noncomputable def vR22_24 : Nat :=
  sevenBlock! R 10765 9 2 2 24 12 vR22_36

private theorem pR22_24 :
    Dense.pack ((R.drop 24).take 12) 10765 9 2 2 vR22_36 = vR22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_24 : Dense.pack (R.drop 24) 10765 9 2 2 0 = vR22_24 :=
  Dense.suffix (start := 24) (count := 12) qR22_36 pR22_24

private noncomputable def vR22_12 : Nat :=
  sevenBlock! R 10765 9 2 2 12 12 vR22_24

private theorem pR22_12 :
    Dense.pack ((R.drop 12).take 12) 10765 9 2 2 vR22_24 = vR22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_12 : Dense.pack (R.drop 12) 10765 9 2 2 0 = vR22_12 :=
  Dense.suffix (start := 12) (count := 12) qR22_24 pR22_12

private theorem pR22_0 :
    Dense.pack (R.take 12) 10765 9 2 2 vR22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_0 : Dense.pack R 10765 9 2 2 0 = result22 :=
  Dense.first (count := 12) qR22_12 pR22_0

theorem lightA22 : Dense.widePack L 10765 9 2 2 0 = Dense.widePack R 10765 9 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL22_0,qR22_0]

private noncomputable def vL24_192 : Nat :=
  sevenBlock! L 10765 34 2 4 192 3 0

private theorem qL24_192 : Dense.pack (L.drop 192) 10765 34 2 4 0 = vL24_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL24_184 : Nat :=
  sevenBlock! L 10765 34 2 4 184 8 vL24_192

private theorem pL24_184 :
    Dense.pack ((L.drop 184).take 8) 10765 34 2 4 vL24_192 = vL24_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_184 : Dense.pack (L.drop 184) 10765 34 2 4 0 = vL24_184 :=
  Dense.suffix (start := 184) (count := 8) qL24_192 pL24_184

private noncomputable def vL24_176 : Nat :=
  sevenBlock! L 10765 34 2 4 176 8 vL24_184

private theorem pL24_176 :
    Dense.pack ((L.drop 176).take 8) 10765 34 2 4 vL24_184 = vL24_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_176 : Dense.pack (L.drop 176) 10765 34 2 4 0 = vL24_176 :=
  Dense.suffix (start := 176) (count := 8) qL24_184 pL24_176

private noncomputable def vL24_168 : Nat :=
  sevenBlock! L 10765 34 2 4 168 8 vL24_176

private theorem pL24_168 :
    Dense.pack ((L.drop 168).take 8) 10765 34 2 4 vL24_176 = vL24_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_168 : Dense.pack (L.drop 168) 10765 34 2 4 0 = vL24_168 :=
  Dense.suffix (start := 168) (count := 8) qL24_176 pL24_168

private noncomputable def vL24_160 : Nat :=
  sevenBlock! L 10765 34 2 4 160 8 vL24_168

private theorem pL24_160 :
    Dense.pack ((L.drop 160).take 8) 10765 34 2 4 vL24_168 = vL24_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_160 : Dense.pack (L.drop 160) 10765 34 2 4 0 = vL24_160 :=
  Dense.suffix (start := 160) (count := 8) qL24_168 pL24_160

private noncomputable def vL24_152 : Nat :=
  sevenBlock! L 10765 34 2 4 152 8 vL24_160

private theorem pL24_152 :
    Dense.pack ((L.drop 152).take 8) 10765 34 2 4 vL24_160 = vL24_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_152 : Dense.pack (L.drop 152) 10765 34 2 4 0 = vL24_152 :=
  Dense.suffix (start := 152) (count := 8) qL24_160 pL24_152

private noncomputable def vL24_144 : Nat :=
  sevenBlock! L 10765 34 2 4 144 8 vL24_152

private theorem pL24_144 :
    Dense.pack ((L.drop 144).take 8) 10765 34 2 4 vL24_152 = vL24_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_144 : Dense.pack (L.drop 144) 10765 34 2 4 0 = vL24_144 :=
  Dense.suffix (start := 144) (count := 8) qL24_152 pL24_144

private noncomputable def vL24_136 : Nat :=
  sevenBlock! L 10765 34 2 4 136 8 vL24_144

private theorem pL24_136 :
    Dense.pack ((L.drop 136).take 8) 10765 34 2 4 vL24_144 = vL24_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_136 : Dense.pack (L.drop 136) 10765 34 2 4 0 = vL24_136 :=
  Dense.suffix (start := 136) (count := 8) qL24_144 pL24_136

private noncomputable def vL24_128 : Nat :=
  sevenBlock! L 10765 34 2 4 128 8 vL24_136

private theorem pL24_128 :
    Dense.pack ((L.drop 128).take 8) 10765 34 2 4 vL24_136 = vL24_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_128 : Dense.pack (L.drop 128) 10765 34 2 4 0 = vL24_128 :=
  Dense.suffix (start := 128) (count := 8) qL24_136 pL24_128

private noncomputable def vL24_120 : Nat :=
  sevenBlock! L 10765 34 2 4 120 8 vL24_128

private theorem pL24_120 :
    Dense.pack ((L.drop 120).take 8) 10765 34 2 4 vL24_128 = vL24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_120 : Dense.pack (L.drop 120) 10765 34 2 4 0 = vL24_120 :=
  Dense.suffix (start := 120) (count := 8) qL24_128 pL24_120

private noncomputable def vL24_112 : Nat :=
  sevenBlock! L 10765 34 2 4 112 8 vL24_120

private theorem pL24_112 :
    Dense.pack ((L.drop 112).take 8) 10765 34 2 4 vL24_120 = vL24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_112 : Dense.pack (L.drop 112) 10765 34 2 4 0 = vL24_112 :=
  Dense.suffix (start := 112) (count := 8) qL24_120 pL24_112

private noncomputable def vL24_104 : Nat :=
  sevenBlock! L 10765 34 2 4 104 8 vL24_112

private theorem pL24_104 :
    Dense.pack ((L.drop 104).take 8) 10765 34 2 4 vL24_112 = vL24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_104 : Dense.pack (L.drop 104) 10765 34 2 4 0 = vL24_104 :=
  Dense.suffix (start := 104) (count := 8) qL24_112 pL24_104

private noncomputable def vL24_96 : Nat :=
  sevenBlock! L 10765 34 2 4 96 8 vL24_104

private theorem pL24_96 :
    Dense.pack ((L.drop 96).take 8) 10765 34 2 4 vL24_104 = vL24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_96 : Dense.pack (L.drop 96) 10765 34 2 4 0 = vL24_96 :=
  Dense.suffix (start := 96) (count := 8) qL24_104 pL24_96

private noncomputable def vL24_88 : Nat :=
  sevenBlock! L 10765 34 2 4 88 8 vL24_96

private theorem pL24_88 :
    Dense.pack ((L.drop 88).take 8) 10765 34 2 4 vL24_96 = vL24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_88 : Dense.pack (L.drop 88) 10765 34 2 4 0 = vL24_88 :=
  Dense.suffix (start := 88) (count := 8) qL24_96 pL24_88

private noncomputable def vL24_80 : Nat :=
  sevenBlock! L 10765 34 2 4 80 8 vL24_88

private theorem pL24_80 :
    Dense.pack ((L.drop 80).take 8) 10765 34 2 4 vL24_88 = vL24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_80 : Dense.pack (L.drop 80) 10765 34 2 4 0 = vL24_80 :=
  Dense.suffix (start := 80) (count := 8) qL24_88 pL24_80

private noncomputable def vL24_72 : Nat :=
  sevenBlock! L 10765 34 2 4 72 8 vL24_80

private theorem pL24_72 :
    Dense.pack ((L.drop 72).take 8) 10765 34 2 4 vL24_80 = vL24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_72 : Dense.pack (L.drop 72) 10765 34 2 4 0 = vL24_72 :=
  Dense.suffix (start := 72) (count := 8) qL24_80 pL24_72

private noncomputable def vL24_64 : Nat :=
  sevenBlock! L 10765 34 2 4 64 8 vL24_72

private theorem pL24_64 :
    Dense.pack ((L.drop 64).take 8) 10765 34 2 4 vL24_72 = vL24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_64 : Dense.pack (L.drop 64) 10765 34 2 4 0 = vL24_64 :=
  Dense.suffix (start := 64) (count := 8) qL24_72 pL24_64

private noncomputable def vL24_56 : Nat :=
  sevenBlock! L 10765 34 2 4 56 8 vL24_64

private theorem pL24_56 :
    Dense.pack ((L.drop 56).take 8) 10765 34 2 4 vL24_64 = vL24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_56 : Dense.pack (L.drop 56) 10765 34 2 4 0 = vL24_56 :=
  Dense.suffix (start := 56) (count := 8) qL24_64 pL24_56

private noncomputable def vL24_48 : Nat :=
  sevenBlock! L 10765 34 2 4 48 8 vL24_56

private theorem pL24_48 :
    Dense.pack ((L.drop 48).take 8) 10765 34 2 4 vL24_56 = vL24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_48 : Dense.pack (L.drop 48) 10765 34 2 4 0 = vL24_48 :=
  Dense.suffix (start := 48) (count := 8) qL24_56 pL24_48

private noncomputable def vL24_40 : Nat :=
  sevenBlock! L 10765 34 2 4 40 8 vL24_48

private theorem pL24_40 :
    Dense.pack ((L.drop 40).take 8) 10765 34 2 4 vL24_48 = vL24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_40 : Dense.pack (L.drop 40) 10765 34 2 4 0 = vL24_40 :=
  Dense.suffix (start := 40) (count := 8) qL24_48 pL24_40

private noncomputable def vL24_32 : Nat :=
  sevenBlock! L 10765 34 2 4 32 8 vL24_40

private theorem pL24_32 :
    Dense.pack ((L.drop 32).take 8) 10765 34 2 4 vL24_40 = vL24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_32 : Dense.pack (L.drop 32) 10765 34 2 4 0 = vL24_32 :=
  Dense.suffix (start := 32) (count := 8) qL24_40 pL24_32

private noncomputable def vL24_24 : Nat :=
  sevenBlock! L 10765 34 2 4 24 8 vL24_32

private theorem pL24_24 :
    Dense.pack ((L.drop 24).take 8) 10765 34 2 4 vL24_32 = vL24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_24 : Dense.pack (L.drop 24) 10765 34 2 4 0 = vL24_24 :=
  Dense.suffix (start := 24) (count := 8) qL24_32 pL24_24

private noncomputable def vL24_16 : Nat :=
  sevenBlock! L 10765 34 2 4 16 8 vL24_24

private theorem pL24_16 :
    Dense.pack ((L.drop 16).take 8) 10765 34 2 4 vL24_24 = vL24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_16 : Dense.pack (L.drop 16) 10765 34 2 4 0 = vL24_16 :=
  Dense.suffix (start := 16) (count := 8) qL24_24 pL24_16

private noncomputable def vL24_8 : Nat :=
  sevenBlock! L 10765 34 2 4 8 8 vL24_16

private theorem pL24_8 :
    Dense.pack ((L.drop 8).take 8) 10765 34 2 4 vL24_16 = vL24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_8 : Dense.pack (L.drop 8) 10765 34 2 4 0 = vL24_8 :=
  Dense.suffix (start := 8) (count := 8) qL24_16 pL24_8

private noncomputable def result24 : Nat :=
  sevenBlock! L 10765 34 2 4 0 8 vL24_8

private theorem pL24_0 :
    Dense.pack (L.take 8) 10765 34 2 4 vL24_8 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_0 : Dense.pack L 10765 34 2 4 0 = result24 :=
  Dense.first (count := 8) qL24_8 pL24_0

private noncomputable def vR24_192 : Nat :=
  sevenBlock! R 10765 34 2 4 192 3 0

private theorem qR24_192 : Dense.pack (R.drop 192) 10765 34 2 4 0 = vR24_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR24_184 : Nat :=
  sevenBlock! R 10765 34 2 4 184 8 vR24_192

private theorem pR24_184 :
    Dense.pack ((R.drop 184).take 8) 10765 34 2 4 vR24_192 = vR24_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_184 : Dense.pack (R.drop 184) 10765 34 2 4 0 = vR24_184 :=
  Dense.suffix (start := 184) (count := 8) qR24_192 pR24_184

private noncomputable def vR24_176 : Nat :=
  sevenBlock! R 10765 34 2 4 176 8 vR24_184

private theorem pR24_176 :
    Dense.pack ((R.drop 176).take 8) 10765 34 2 4 vR24_184 = vR24_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_176 : Dense.pack (R.drop 176) 10765 34 2 4 0 = vR24_176 :=
  Dense.suffix (start := 176) (count := 8) qR24_184 pR24_176

private noncomputable def vR24_168 : Nat :=
  sevenBlock! R 10765 34 2 4 168 8 vR24_176

private theorem pR24_168 :
    Dense.pack ((R.drop 168).take 8) 10765 34 2 4 vR24_176 = vR24_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_168 : Dense.pack (R.drop 168) 10765 34 2 4 0 = vR24_168 :=
  Dense.suffix (start := 168) (count := 8) qR24_176 pR24_168

private noncomputable def vR24_160 : Nat :=
  sevenBlock! R 10765 34 2 4 160 8 vR24_168

private theorem pR24_160 :
    Dense.pack ((R.drop 160).take 8) 10765 34 2 4 vR24_168 = vR24_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_160 : Dense.pack (R.drop 160) 10765 34 2 4 0 = vR24_160 :=
  Dense.suffix (start := 160) (count := 8) qR24_168 pR24_160

private noncomputable def vR24_152 : Nat :=
  sevenBlock! R 10765 34 2 4 152 8 vR24_160

private theorem pR24_152 :
    Dense.pack ((R.drop 152).take 8) 10765 34 2 4 vR24_160 = vR24_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_152 : Dense.pack (R.drop 152) 10765 34 2 4 0 = vR24_152 :=
  Dense.suffix (start := 152) (count := 8) qR24_160 pR24_152

private noncomputable def vR24_144 : Nat :=
  sevenBlock! R 10765 34 2 4 144 8 vR24_152

private theorem pR24_144 :
    Dense.pack ((R.drop 144).take 8) 10765 34 2 4 vR24_152 = vR24_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_144 : Dense.pack (R.drop 144) 10765 34 2 4 0 = vR24_144 :=
  Dense.suffix (start := 144) (count := 8) qR24_152 pR24_144

private noncomputable def vR24_136 : Nat :=
  sevenBlock! R 10765 34 2 4 136 8 vR24_144

private theorem pR24_136 :
    Dense.pack ((R.drop 136).take 8) 10765 34 2 4 vR24_144 = vR24_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_136 : Dense.pack (R.drop 136) 10765 34 2 4 0 = vR24_136 :=
  Dense.suffix (start := 136) (count := 8) qR24_144 pR24_136

private noncomputable def vR24_128 : Nat :=
  sevenBlock! R 10765 34 2 4 128 8 vR24_136

private theorem pR24_128 :
    Dense.pack ((R.drop 128).take 8) 10765 34 2 4 vR24_136 = vR24_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_128 : Dense.pack (R.drop 128) 10765 34 2 4 0 = vR24_128 :=
  Dense.suffix (start := 128) (count := 8) qR24_136 pR24_128

private noncomputable def vR24_120 : Nat :=
  sevenBlock! R 10765 34 2 4 120 8 vR24_128

private theorem pR24_120 :
    Dense.pack ((R.drop 120).take 8) 10765 34 2 4 vR24_128 = vR24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_120 : Dense.pack (R.drop 120) 10765 34 2 4 0 = vR24_120 :=
  Dense.suffix (start := 120) (count := 8) qR24_128 pR24_120

private noncomputable def vR24_112 : Nat :=
  sevenBlock! R 10765 34 2 4 112 8 vR24_120

private theorem pR24_112 :
    Dense.pack ((R.drop 112).take 8) 10765 34 2 4 vR24_120 = vR24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_112 : Dense.pack (R.drop 112) 10765 34 2 4 0 = vR24_112 :=
  Dense.suffix (start := 112) (count := 8) qR24_120 pR24_112

private noncomputable def vR24_104 : Nat :=
  sevenBlock! R 10765 34 2 4 104 8 vR24_112

private theorem pR24_104 :
    Dense.pack ((R.drop 104).take 8) 10765 34 2 4 vR24_112 = vR24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_104 : Dense.pack (R.drop 104) 10765 34 2 4 0 = vR24_104 :=
  Dense.suffix (start := 104) (count := 8) qR24_112 pR24_104

private noncomputable def vR24_96 : Nat :=
  sevenBlock! R 10765 34 2 4 96 8 vR24_104

private theorem pR24_96 :
    Dense.pack ((R.drop 96).take 8) 10765 34 2 4 vR24_104 = vR24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_96 : Dense.pack (R.drop 96) 10765 34 2 4 0 = vR24_96 :=
  Dense.suffix (start := 96) (count := 8) qR24_104 pR24_96

private noncomputable def vR24_88 : Nat :=
  sevenBlock! R 10765 34 2 4 88 8 vR24_96

private theorem pR24_88 :
    Dense.pack ((R.drop 88).take 8) 10765 34 2 4 vR24_96 = vR24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_88 : Dense.pack (R.drop 88) 10765 34 2 4 0 = vR24_88 :=
  Dense.suffix (start := 88) (count := 8) qR24_96 pR24_88

private noncomputable def vR24_80 : Nat :=
  sevenBlock! R 10765 34 2 4 80 8 vR24_88

private theorem pR24_80 :
    Dense.pack ((R.drop 80).take 8) 10765 34 2 4 vR24_88 = vR24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_80 : Dense.pack (R.drop 80) 10765 34 2 4 0 = vR24_80 :=
  Dense.suffix (start := 80) (count := 8) qR24_88 pR24_80

private noncomputable def vR24_72 : Nat :=
  sevenBlock! R 10765 34 2 4 72 8 vR24_80

private theorem pR24_72 :
    Dense.pack ((R.drop 72).take 8) 10765 34 2 4 vR24_80 = vR24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_72 : Dense.pack (R.drop 72) 10765 34 2 4 0 = vR24_72 :=
  Dense.suffix (start := 72) (count := 8) qR24_80 pR24_72

private noncomputable def vR24_64 : Nat :=
  sevenBlock! R 10765 34 2 4 64 8 vR24_72

private theorem pR24_64 :
    Dense.pack ((R.drop 64).take 8) 10765 34 2 4 vR24_72 = vR24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_64 : Dense.pack (R.drop 64) 10765 34 2 4 0 = vR24_64 :=
  Dense.suffix (start := 64) (count := 8) qR24_72 pR24_64

private noncomputable def vR24_56 : Nat :=
  sevenBlock! R 10765 34 2 4 56 8 vR24_64

private theorem pR24_56 :
    Dense.pack ((R.drop 56).take 8) 10765 34 2 4 vR24_64 = vR24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_56 : Dense.pack (R.drop 56) 10765 34 2 4 0 = vR24_56 :=
  Dense.suffix (start := 56) (count := 8) qR24_64 pR24_56

private noncomputable def vR24_48 : Nat :=
  sevenBlock! R 10765 34 2 4 48 8 vR24_56

private theorem pR24_48 :
    Dense.pack ((R.drop 48).take 8) 10765 34 2 4 vR24_56 = vR24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_48 : Dense.pack (R.drop 48) 10765 34 2 4 0 = vR24_48 :=
  Dense.suffix (start := 48) (count := 8) qR24_56 pR24_48

private noncomputable def vR24_40 : Nat :=
  sevenBlock! R 10765 34 2 4 40 8 vR24_48

private theorem pR24_40 :
    Dense.pack ((R.drop 40).take 8) 10765 34 2 4 vR24_48 = vR24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_40 : Dense.pack (R.drop 40) 10765 34 2 4 0 = vR24_40 :=
  Dense.suffix (start := 40) (count := 8) qR24_48 pR24_40

private noncomputable def vR24_32 : Nat :=
  sevenBlock! R 10765 34 2 4 32 8 vR24_40

private theorem pR24_32 :
    Dense.pack ((R.drop 32).take 8) 10765 34 2 4 vR24_40 = vR24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_32 : Dense.pack (R.drop 32) 10765 34 2 4 0 = vR24_32 :=
  Dense.suffix (start := 32) (count := 8) qR24_40 pR24_32

private noncomputable def vR24_24 : Nat :=
  sevenBlock! R 10765 34 2 4 24 8 vR24_32

private theorem pR24_24 :
    Dense.pack ((R.drop 24).take 8) 10765 34 2 4 vR24_32 = vR24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_24 : Dense.pack (R.drop 24) 10765 34 2 4 0 = vR24_24 :=
  Dense.suffix (start := 24) (count := 8) qR24_32 pR24_24

private noncomputable def vR24_16 : Nat :=
  sevenBlock! R 10765 34 2 4 16 8 vR24_24

private theorem pR24_16 :
    Dense.pack ((R.drop 16).take 8) 10765 34 2 4 vR24_24 = vR24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_16 : Dense.pack (R.drop 16) 10765 34 2 4 0 = vR24_16 :=
  Dense.suffix (start := 16) (count := 8) qR24_24 pR24_16

private noncomputable def vR24_8 : Nat :=
  sevenBlock! R 10765 34 2 4 8 8 vR24_16

private theorem pR24_8 :
    Dense.pack ((R.drop 8).take 8) 10765 34 2 4 vR24_16 = vR24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_8 : Dense.pack (R.drop 8) 10765 34 2 4 0 = vR24_8 :=
  Dense.suffix (start := 8) (count := 8) qR24_16 pR24_8

private theorem pR24_0 :
    Dense.pack (R.take 8) 10765 34 2 4 vR24_8 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_0 : Dense.pack R 10765 34 2 4 0 = result24 :=
  Dense.first (count := 8) qR24_8 pR24_0

theorem lightA24 : Dense.widePack L 10765 34 2 4 0 = Dense.widePack R 10765 34 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL24_0,qR24_0]

private noncomputable def vL25_192 : Nat :=
  sevenBlock! L 10765 27 2 5 192 3 0

private theorem qL25_192 : Dense.pack (L.drop 192) 10765 27 2 5 0 = vL25_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL25_184 : Nat :=
  sevenBlock! L 10765 27 2 5 184 8 vL25_192

private theorem pL25_184 :
    Dense.pack ((L.drop 184).take 8) 10765 27 2 5 vL25_192 = vL25_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_184 : Dense.pack (L.drop 184) 10765 27 2 5 0 = vL25_184 :=
  Dense.suffix (start := 184) (count := 8) qL25_192 pL25_184

private noncomputable def vL25_176 : Nat :=
  sevenBlock! L 10765 27 2 5 176 8 vL25_184

private theorem pL25_176 :
    Dense.pack ((L.drop 176).take 8) 10765 27 2 5 vL25_184 = vL25_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_176 : Dense.pack (L.drop 176) 10765 27 2 5 0 = vL25_176 :=
  Dense.suffix (start := 176) (count := 8) qL25_184 pL25_176

private noncomputable def vL25_168 : Nat :=
  sevenBlock! L 10765 27 2 5 168 8 vL25_176

private theorem pL25_168 :
    Dense.pack ((L.drop 168).take 8) 10765 27 2 5 vL25_176 = vL25_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_168 : Dense.pack (L.drop 168) 10765 27 2 5 0 = vL25_168 :=
  Dense.suffix (start := 168) (count := 8) qL25_176 pL25_168

private noncomputable def vL25_160 : Nat :=
  sevenBlock! L 10765 27 2 5 160 8 vL25_168

private theorem pL25_160 :
    Dense.pack ((L.drop 160).take 8) 10765 27 2 5 vL25_168 = vL25_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_160 : Dense.pack (L.drop 160) 10765 27 2 5 0 = vL25_160 :=
  Dense.suffix (start := 160) (count := 8) qL25_168 pL25_160

private noncomputable def vL25_152 : Nat :=
  sevenBlock! L 10765 27 2 5 152 8 vL25_160

private theorem pL25_152 :
    Dense.pack ((L.drop 152).take 8) 10765 27 2 5 vL25_160 = vL25_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_152 : Dense.pack (L.drop 152) 10765 27 2 5 0 = vL25_152 :=
  Dense.suffix (start := 152) (count := 8) qL25_160 pL25_152

private noncomputable def vL25_144 : Nat :=
  sevenBlock! L 10765 27 2 5 144 8 vL25_152

private theorem pL25_144 :
    Dense.pack ((L.drop 144).take 8) 10765 27 2 5 vL25_152 = vL25_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_144 : Dense.pack (L.drop 144) 10765 27 2 5 0 = vL25_144 :=
  Dense.suffix (start := 144) (count := 8) qL25_152 pL25_144

private noncomputable def vL25_136 : Nat :=
  sevenBlock! L 10765 27 2 5 136 8 vL25_144

private theorem pL25_136 :
    Dense.pack ((L.drop 136).take 8) 10765 27 2 5 vL25_144 = vL25_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_136 : Dense.pack (L.drop 136) 10765 27 2 5 0 = vL25_136 :=
  Dense.suffix (start := 136) (count := 8) qL25_144 pL25_136

private noncomputable def vL25_128 : Nat :=
  sevenBlock! L 10765 27 2 5 128 8 vL25_136

private theorem pL25_128 :
    Dense.pack ((L.drop 128).take 8) 10765 27 2 5 vL25_136 = vL25_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_128 : Dense.pack (L.drop 128) 10765 27 2 5 0 = vL25_128 :=
  Dense.suffix (start := 128) (count := 8) qL25_136 pL25_128

private noncomputable def vL25_120 : Nat :=
  sevenBlock! L 10765 27 2 5 120 8 vL25_128

private theorem pL25_120 :
    Dense.pack ((L.drop 120).take 8) 10765 27 2 5 vL25_128 = vL25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_120 : Dense.pack (L.drop 120) 10765 27 2 5 0 = vL25_120 :=
  Dense.suffix (start := 120) (count := 8) qL25_128 pL25_120

private noncomputable def vL25_112 : Nat :=
  sevenBlock! L 10765 27 2 5 112 8 vL25_120

private theorem pL25_112 :
    Dense.pack ((L.drop 112).take 8) 10765 27 2 5 vL25_120 = vL25_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_112 : Dense.pack (L.drop 112) 10765 27 2 5 0 = vL25_112 :=
  Dense.suffix (start := 112) (count := 8) qL25_120 pL25_112

private noncomputable def vL25_104 : Nat :=
  sevenBlock! L 10765 27 2 5 104 8 vL25_112

private theorem pL25_104 :
    Dense.pack ((L.drop 104).take 8) 10765 27 2 5 vL25_112 = vL25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_104 : Dense.pack (L.drop 104) 10765 27 2 5 0 = vL25_104 :=
  Dense.suffix (start := 104) (count := 8) qL25_112 pL25_104

private noncomputable def vL25_96 : Nat :=
  sevenBlock! L 10765 27 2 5 96 8 vL25_104

private theorem pL25_96 :
    Dense.pack ((L.drop 96).take 8) 10765 27 2 5 vL25_104 = vL25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_96 : Dense.pack (L.drop 96) 10765 27 2 5 0 = vL25_96 :=
  Dense.suffix (start := 96) (count := 8) qL25_104 pL25_96

private noncomputable def vL25_88 : Nat :=
  sevenBlock! L 10765 27 2 5 88 8 vL25_96

private theorem pL25_88 :
    Dense.pack ((L.drop 88).take 8) 10765 27 2 5 vL25_96 = vL25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_88 : Dense.pack (L.drop 88) 10765 27 2 5 0 = vL25_88 :=
  Dense.suffix (start := 88) (count := 8) qL25_96 pL25_88

private noncomputable def vL25_80 : Nat :=
  sevenBlock! L 10765 27 2 5 80 8 vL25_88

private theorem pL25_80 :
    Dense.pack ((L.drop 80).take 8) 10765 27 2 5 vL25_88 = vL25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_80 : Dense.pack (L.drop 80) 10765 27 2 5 0 = vL25_80 :=
  Dense.suffix (start := 80) (count := 8) qL25_88 pL25_80

private noncomputable def vL25_72 : Nat :=
  sevenBlock! L 10765 27 2 5 72 8 vL25_80

private theorem pL25_72 :
    Dense.pack ((L.drop 72).take 8) 10765 27 2 5 vL25_80 = vL25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_72 : Dense.pack (L.drop 72) 10765 27 2 5 0 = vL25_72 :=
  Dense.suffix (start := 72) (count := 8) qL25_80 pL25_72

private noncomputable def vL25_64 : Nat :=
  sevenBlock! L 10765 27 2 5 64 8 vL25_72

private theorem pL25_64 :
    Dense.pack ((L.drop 64).take 8) 10765 27 2 5 vL25_72 = vL25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_64 : Dense.pack (L.drop 64) 10765 27 2 5 0 = vL25_64 :=
  Dense.suffix (start := 64) (count := 8) qL25_72 pL25_64

private noncomputable def vL25_56 : Nat :=
  sevenBlock! L 10765 27 2 5 56 8 vL25_64

private theorem pL25_56 :
    Dense.pack ((L.drop 56).take 8) 10765 27 2 5 vL25_64 = vL25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_56 : Dense.pack (L.drop 56) 10765 27 2 5 0 = vL25_56 :=
  Dense.suffix (start := 56) (count := 8) qL25_64 pL25_56

private noncomputable def vL25_48 : Nat :=
  sevenBlock! L 10765 27 2 5 48 8 vL25_56

private theorem pL25_48 :
    Dense.pack ((L.drop 48).take 8) 10765 27 2 5 vL25_56 = vL25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_48 : Dense.pack (L.drop 48) 10765 27 2 5 0 = vL25_48 :=
  Dense.suffix (start := 48) (count := 8) qL25_56 pL25_48

private noncomputable def vL25_40 : Nat :=
  sevenBlock! L 10765 27 2 5 40 8 vL25_48

private theorem pL25_40 :
    Dense.pack ((L.drop 40).take 8) 10765 27 2 5 vL25_48 = vL25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_40 : Dense.pack (L.drop 40) 10765 27 2 5 0 = vL25_40 :=
  Dense.suffix (start := 40) (count := 8) qL25_48 pL25_40

private noncomputable def vL25_32 : Nat :=
  sevenBlock! L 10765 27 2 5 32 8 vL25_40

private theorem pL25_32 :
    Dense.pack ((L.drop 32).take 8) 10765 27 2 5 vL25_40 = vL25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_32 : Dense.pack (L.drop 32) 10765 27 2 5 0 = vL25_32 :=
  Dense.suffix (start := 32) (count := 8) qL25_40 pL25_32

private noncomputable def vL25_24 : Nat :=
  sevenBlock! L 10765 27 2 5 24 8 vL25_32

private theorem pL25_24 :
    Dense.pack ((L.drop 24).take 8) 10765 27 2 5 vL25_32 = vL25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_24 : Dense.pack (L.drop 24) 10765 27 2 5 0 = vL25_24 :=
  Dense.suffix (start := 24) (count := 8) qL25_32 pL25_24

private noncomputable def vL25_16 : Nat :=
  sevenBlock! L 10765 27 2 5 16 8 vL25_24

private theorem pL25_16 :
    Dense.pack ((L.drop 16).take 8) 10765 27 2 5 vL25_24 = vL25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_16 : Dense.pack (L.drop 16) 10765 27 2 5 0 = vL25_16 :=
  Dense.suffix (start := 16) (count := 8) qL25_24 pL25_16

private noncomputable def vL25_8 : Nat :=
  sevenBlock! L 10765 27 2 5 8 8 vL25_16

private theorem pL25_8 :
    Dense.pack ((L.drop 8).take 8) 10765 27 2 5 vL25_16 = vL25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_8 : Dense.pack (L.drop 8) 10765 27 2 5 0 = vL25_8 :=
  Dense.suffix (start := 8) (count := 8) qL25_16 pL25_8

private noncomputable def result25 : Nat :=
  sevenBlock! L 10765 27 2 5 0 8 vL25_8

private theorem pL25_0 :
    Dense.pack (L.take 8) 10765 27 2 5 vL25_8 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_0 : Dense.pack L 10765 27 2 5 0 = result25 :=
  Dense.first (count := 8) qL25_8 pL25_0

private noncomputable def vR25_192 : Nat :=
  sevenBlock! R 10765 27 2 5 192 3 0

private theorem qR25_192 : Dense.pack (R.drop 192) 10765 27 2 5 0 = vR25_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR25_184 : Nat :=
  sevenBlock! R 10765 27 2 5 184 8 vR25_192

private theorem pR25_184 :
    Dense.pack ((R.drop 184).take 8) 10765 27 2 5 vR25_192 = vR25_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_184 : Dense.pack (R.drop 184) 10765 27 2 5 0 = vR25_184 :=
  Dense.suffix (start := 184) (count := 8) qR25_192 pR25_184

private noncomputable def vR25_176 : Nat :=
  sevenBlock! R 10765 27 2 5 176 8 vR25_184

private theorem pR25_176 :
    Dense.pack ((R.drop 176).take 8) 10765 27 2 5 vR25_184 = vR25_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_176 : Dense.pack (R.drop 176) 10765 27 2 5 0 = vR25_176 :=
  Dense.suffix (start := 176) (count := 8) qR25_184 pR25_176

private noncomputable def vR25_168 : Nat :=
  sevenBlock! R 10765 27 2 5 168 8 vR25_176

private theorem pR25_168 :
    Dense.pack ((R.drop 168).take 8) 10765 27 2 5 vR25_176 = vR25_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_168 : Dense.pack (R.drop 168) 10765 27 2 5 0 = vR25_168 :=
  Dense.suffix (start := 168) (count := 8) qR25_176 pR25_168

private noncomputable def vR25_160 : Nat :=
  sevenBlock! R 10765 27 2 5 160 8 vR25_168

private theorem pR25_160 :
    Dense.pack ((R.drop 160).take 8) 10765 27 2 5 vR25_168 = vR25_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_160 : Dense.pack (R.drop 160) 10765 27 2 5 0 = vR25_160 :=
  Dense.suffix (start := 160) (count := 8) qR25_168 pR25_160

private noncomputable def vR25_152 : Nat :=
  sevenBlock! R 10765 27 2 5 152 8 vR25_160

private theorem pR25_152 :
    Dense.pack ((R.drop 152).take 8) 10765 27 2 5 vR25_160 = vR25_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_152 : Dense.pack (R.drop 152) 10765 27 2 5 0 = vR25_152 :=
  Dense.suffix (start := 152) (count := 8) qR25_160 pR25_152

private noncomputable def vR25_144 : Nat :=
  sevenBlock! R 10765 27 2 5 144 8 vR25_152

private theorem pR25_144 :
    Dense.pack ((R.drop 144).take 8) 10765 27 2 5 vR25_152 = vR25_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_144 : Dense.pack (R.drop 144) 10765 27 2 5 0 = vR25_144 :=
  Dense.suffix (start := 144) (count := 8) qR25_152 pR25_144

private noncomputable def vR25_136 : Nat :=
  sevenBlock! R 10765 27 2 5 136 8 vR25_144

private theorem pR25_136 :
    Dense.pack ((R.drop 136).take 8) 10765 27 2 5 vR25_144 = vR25_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_136 : Dense.pack (R.drop 136) 10765 27 2 5 0 = vR25_136 :=
  Dense.suffix (start := 136) (count := 8) qR25_144 pR25_136

private noncomputable def vR25_128 : Nat :=
  sevenBlock! R 10765 27 2 5 128 8 vR25_136

private theorem pR25_128 :
    Dense.pack ((R.drop 128).take 8) 10765 27 2 5 vR25_136 = vR25_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_128 : Dense.pack (R.drop 128) 10765 27 2 5 0 = vR25_128 :=
  Dense.suffix (start := 128) (count := 8) qR25_136 pR25_128

private noncomputable def vR25_120 : Nat :=
  sevenBlock! R 10765 27 2 5 120 8 vR25_128

private theorem pR25_120 :
    Dense.pack ((R.drop 120).take 8) 10765 27 2 5 vR25_128 = vR25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_120 : Dense.pack (R.drop 120) 10765 27 2 5 0 = vR25_120 :=
  Dense.suffix (start := 120) (count := 8) qR25_128 pR25_120

private noncomputable def vR25_112 : Nat :=
  sevenBlock! R 10765 27 2 5 112 8 vR25_120

private theorem pR25_112 :
    Dense.pack ((R.drop 112).take 8) 10765 27 2 5 vR25_120 = vR25_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_112 : Dense.pack (R.drop 112) 10765 27 2 5 0 = vR25_112 :=
  Dense.suffix (start := 112) (count := 8) qR25_120 pR25_112

private noncomputable def vR25_104 : Nat :=
  sevenBlock! R 10765 27 2 5 104 8 vR25_112

private theorem pR25_104 :
    Dense.pack ((R.drop 104).take 8) 10765 27 2 5 vR25_112 = vR25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_104 : Dense.pack (R.drop 104) 10765 27 2 5 0 = vR25_104 :=
  Dense.suffix (start := 104) (count := 8) qR25_112 pR25_104

private noncomputable def vR25_96 : Nat :=
  sevenBlock! R 10765 27 2 5 96 8 vR25_104

private theorem pR25_96 :
    Dense.pack ((R.drop 96).take 8) 10765 27 2 5 vR25_104 = vR25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_96 : Dense.pack (R.drop 96) 10765 27 2 5 0 = vR25_96 :=
  Dense.suffix (start := 96) (count := 8) qR25_104 pR25_96

private noncomputable def vR25_88 : Nat :=
  sevenBlock! R 10765 27 2 5 88 8 vR25_96

private theorem pR25_88 :
    Dense.pack ((R.drop 88).take 8) 10765 27 2 5 vR25_96 = vR25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_88 : Dense.pack (R.drop 88) 10765 27 2 5 0 = vR25_88 :=
  Dense.suffix (start := 88) (count := 8) qR25_96 pR25_88

private noncomputable def vR25_80 : Nat :=
  sevenBlock! R 10765 27 2 5 80 8 vR25_88

private theorem pR25_80 :
    Dense.pack ((R.drop 80).take 8) 10765 27 2 5 vR25_88 = vR25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_80 : Dense.pack (R.drop 80) 10765 27 2 5 0 = vR25_80 :=
  Dense.suffix (start := 80) (count := 8) qR25_88 pR25_80

private noncomputable def vR25_72 : Nat :=
  sevenBlock! R 10765 27 2 5 72 8 vR25_80

private theorem pR25_72 :
    Dense.pack ((R.drop 72).take 8) 10765 27 2 5 vR25_80 = vR25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_72 : Dense.pack (R.drop 72) 10765 27 2 5 0 = vR25_72 :=
  Dense.suffix (start := 72) (count := 8) qR25_80 pR25_72

private noncomputable def vR25_64 : Nat :=
  sevenBlock! R 10765 27 2 5 64 8 vR25_72

private theorem pR25_64 :
    Dense.pack ((R.drop 64).take 8) 10765 27 2 5 vR25_72 = vR25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_64 : Dense.pack (R.drop 64) 10765 27 2 5 0 = vR25_64 :=
  Dense.suffix (start := 64) (count := 8) qR25_72 pR25_64

private noncomputable def vR25_56 : Nat :=
  sevenBlock! R 10765 27 2 5 56 8 vR25_64

private theorem pR25_56 :
    Dense.pack ((R.drop 56).take 8) 10765 27 2 5 vR25_64 = vR25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_56 : Dense.pack (R.drop 56) 10765 27 2 5 0 = vR25_56 :=
  Dense.suffix (start := 56) (count := 8) qR25_64 pR25_56

private noncomputable def vR25_48 : Nat :=
  sevenBlock! R 10765 27 2 5 48 8 vR25_56

private theorem pR25_48 :
    Dense.pack ((R.drop 48).take 8) 10765 27 2 5 vR25_56 = vR25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_48 : Dense.pack (R.drop 48) 10765 27 2 5 0 = vR25_48 :=
  Dense.suffix (start := 48) (count := 8) qR25_56 pR25_48

private noncomputable def vR25_40 : Nat :=
  sevenBlock! R 10765 27 2 5 40 8 vR25_48

private theorem pR25_40 :
    Dense.pack ((R.drop 40).take 8) 10765 27 2 5 vR25_48 = vR25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_40 : Dense.pack (R.drop 40) 10765 27 2 5 0 = vR25_40 :=
  Dense.suffix (start := 40) (count := 8) qR25_48 pR25_40

private noncomputable def vR25_32 : Nat :=
  sevenBlock! R 10765 27 2 5 32 8 vR25_40

private theorem pR25_32 :
    Dense.pack ((R.drop 32).take 8) 10765 27 2 5 vR25_40 = vR25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_32 : Dense.pack (R.drop 32) 10765 27 2 5 0 = vR25_32 :=
  Dense.suffix (start := 32) (count := 8) qR25_40 pR25_32

private noncomputable def vR25_24 : Nat :=
  sevenBlock! R 10765 27 2 5 24 8 vR25_32

private theorem pR25_24 :
    Dense.pack ((R.drop 24).take 8) 10765 27 2 5 vR25_32 = vR25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_24 : Dense.pack (R.drop 24) 10765 27 2 5 0 = vR25_24 :=
  Dense.suffix (start := 24) (count := 8) qR25_32 pR25_24

private noncomputable def vR25_16 : Nat :=
  sevenBlock! R 10765 27 2 5 16 8 vR25_24

private theorem pR25_16 :
    Dense.pack ((R.drop 16).take 8) 10765 27 2 5 vR25_24 = vR25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_16 : Dense.pack (R.drop 16) 10765 27 2 5 0 = vR25_16 :=
  Dense.suffix (start := 16) (count := 8) qR25_24 pR25_16

private noncomputable def vR25_8 : Nat :=
  sevenBlock! R 10765 27 2 5 8 8 vR25_16

private theorem pR25_8 :
    Dense.pack ((R.drop 8).take 8) 10765 27 2 5 vR25_16 = vR25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_8 : Dense.pack (R.drop 8) 10765 27 2 5 0 = vR25_8 :=
  Dense.suffix (start := 8) (count := 8) qR25_16 pR25_8

private theorem pR25_0 :
    Dense.pack (R.take 8) 10765 27 2 5 vR25_8 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_0 : Dense.pack R 10765 27 2 5 0 = result25 :=
  Dense.first (count := 8) qR25_8 pR25_0

theorem lightA25 : Dense.widePack L 10765 27 2 5 0 = Dense.widePack R 10765 27 2 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL25_0,qR25_0]

end Erdos699.Peaks.Eight.Ord0341.P194
