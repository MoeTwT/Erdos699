module

public import Erdos699.EightOrd1340Poly181AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 3 for the smaller multiplicities of form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.P181
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL30_180 : Nat :=
  sevenBlock! L 11443 17 3 0 180 2 0

private theorem qL30_180 : Dense.pack (L.drop 180) 11443 17 3 0 0 = vL30_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL30_168 : Nat :=
  sevenBlock! L 11443 17 3 0 168 12 vL30_180

private theorem pL30_168 :
    Dense.pack ((L.drop 168).take 12) 11443 17 3 0 vL30_180 = vL30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_168 : Dense.pack (L.drop 168) 11443 17 3 0 0 = vL30_168 :=
  Dense.suffix (start := 168) (count := 12) qL30_180 pL30_168

private noncomputable def vL30_156 : Nat :=
  sevenBlock! L 11443 17 3 0 156 12 vL30_168

private theorem pL30_156 :
    Dense.pack ((L.drop 156).take 12) 11443 17 3 0 vL30_168 = vL30_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_156 : Dense.pack (L.drop 156) 11443 17 3 0 0 = vL30_156 :=
  Dense.suffix (start := 156) (count := 12) qL30_168 pL30_156

private noncomputable def vL30_144 : Nat :=
  sevenBlock! L 11443 17 3 0 144 12 vL30_156

private theorem pL30_144 :
    Dense.pack ((L.drop 144).take 12) 11443 17 3 0 vL30_156 = vL30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_144 : Dense.pack (L.drop 144) 11443 17 3 0 0 = vL30_144 :=
  Dense.suffix (start := 144) (count := 12) qL30_156 pL30_144

private noncomputable def vL30_132 : Nat :=
  sevenBlock! L 11443 17 3 0 132 12 vL30_144

private theorem pL30_132 :
    Dense.pack ((L.drop 132).take 12) 11443 17 3 0 vL30_144 = vL30_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_132 : Dense.pack (L.drop 132) 11443 17 3 0 0 = vL30_132 :=
  Dense.suffix (start := 132) (count := 12) qL30_144 pL30_132

private noncomputable def vL30_120 : Nat :=
  sevenBlock! L 11443 17 3 0 120 12 vL30_132

private theorem pL30_120 :
    Dense.pack ((L.drop 120).take 12) 11443 17 3 0 vL30_132 = vL30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_120 : Dense.pack (L.drop 120) 11443 17 3 0 0 = vL30_120 :=
  Dense.suffix (start := 120) (count := 12) qL30_132 pL30_120

private noncomputable def vL30_108 : Nat :=
  sevenBlock! L 11443 17 3 0 108 12 vL30_120

private theorem pL30_108 :
    Dense.pack ((L.drop 108).take 12) 11443 17 3 0 vL30_120 = vL30_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_108 : Dense.pack (L.drop 108) 11443 17 3 0 0 = vL30_108 :=
  Dense.suffix (start := 108) (count := 12) qL30_120 pL30_108

private noncomputable def vL30_96 : Nat :=
  sevenBlock! L 11443 17 3 0 96 12 vL30_108

private theorem pL30_96 :
    Dense.pack ((L.drop 96).take 12) 11443 17 3 0 vL30_108 = vL30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_96 : Dense.pack (L.drop 96) 11443 17 3 0 0 = vL30_96 :=
  Dense.suffix (start := 96) (count := 12) qL30_108 pL30_96

private noncomputable def vL30_84 : Nat :=
  sevenBlock! L 11443 17 3 0 84 12 vL30_96

private theorem pL30_84 :
    Dense.pack ((L.drop 84).take 12) 11443 17 3 0 vL30_96 = vL30_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_84 : Dense.pack (L.drop 84) 11443 17 3 0 0 = vL30_84 :=
  Dense.suffix (start := 84) (count := 12) qL30_96 pL30_84

private noncomputable def vL30_72 : Nat :=
  sevenBlock! L 11443 17 3 0 72 12 vL30_84

private theorem pL30_72 :
    Dense.pack ((L.drop 72).take 12) 11443 17 3 0 vL30_84 = vL30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_72 : Dense.pack (L.drop 72) 11443 17 3 0 0 = vL30_72 :=
  Dense.suffix (start := 72) (count := 12) qL30_84 pL30_72

private noncomputable def vL30_60 : Nat :=
  sevenBlock! L 11443 17 3 0 60 12 vL30_72

private theorem pL30_60 :
    Dense.pack ((L.drop 60).take 12) 11443 17 3 0 vL30_72 = vL30_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_60 : Dense.pack (L.drop 60) 11443 17 3 0 0 = vL30_60 :=
  Dense.suffix (start := 60) (count := 12) qL30_72 pL30_60

private noncomputable def vL30_48 : Nat :=
  sevenBlock! L 11443 17 3 0 48 12 vL30_60

private theorem pL30_48 :
    Dense.pack ((L.drop 48).take 12) 11443 17 3 0 vL30_60 = vL30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_48 : Dense.pack (L.drop 48) 11443 17 3 0 0 = vL30_48 :=
  Dense.suffix (start := 48) (count := 12) qL30_60 pL30_48

private noncomputable def vL30_36 : Nat :=
  sevenBlock! L 11443 17 3 0 36 12 vL30_48

private theorem pL30_36 :
    Dense.pack ((L.drop 36).take 12) 11443 17 3 0 vL30_48 = vL30_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_36 : Dense.pack (L.drop 36) 11443 17 3 0 0 = vL30_36 :=
  Dense.suffix (start := 36) (count := 12) qL30_48 pL30_36

private noncomputable def vL30_24 : Nat :=
  sevenBlock! L 11443 17 3 0 24 12 vL30_36

private theorem pL30_24 :
    Dense.pack ((L.drop 24).take 12) 11443 17 3 0 vL30_36 = vL30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_24 : Dense.pack (L.drop 24) 11443 17 3 0 0 = vL30_24 :=
  Dense.suffix (start := 24) (count := 12) qL30_36 pL30_24

private noncomputable def vL30_12 : Nat :=
  sevenBlock! L 11443 17 3 0 12 12 vL30_24

private theorem pL30_12 :
    Dense.pack ((L.drop 12).take 12) 11443 17 3 0 vL30_24 = vL30_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_12 : Dense.pack (L.drop 12) 11443 17 3 0 0 = vL30_12 :=
  Dense.suffix (start := 12) (count := 12) qL30_24 pL30_12

private noncomputable def result30 : Nat :=
  sevenBlock! L 11443 17 3 0 0 12 vL30_12

private theorem pL30_0 :
    Dense.pack (L.take 12) 11443 17 3 0 vL30_12 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_0 : Dense.pack L 11443 17 3 0 0 = result30 :=
  Dense.first (count := 12) qL30_12 pL30_0

private noncomputable def vR30_180 : Nat :=
  sevenBlock! R 11443 17 3 0 180 2 0

private theorem qR30_180 : Dense.pack (R.drop 180) 11443 17 3 0 0 = vR30_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR30_168 : Nat :=
  sevenBlock! R 11443 17 3 0 168 12 vR30_180

private theorem pR30_168 :
    Dense.pack ((R.drop 168).take 12) 11443 17 3 0 vR30_180 = vR30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_168 : Dense.pack (R.drop 168) 11443 17 3 0 0 = vR30_168 :=
  Dense.suffix (start := 168) (count := 12) qR30_180 pR30_168

private noncomputable def vR30_156 : Nat :=
  sevenBlock! R 11443 17 3 0 156 12 vR30_168

private theorem pR30_156 :
    Dense.pack ((R.drop 156).take 12) 11443 17 3 0 vR30_168 = vR30_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_156 : Dense.pack (R.drop 156) 11443 17 3 0 0 = vR30_156 :=
  Dense.suffix (start := 156) (count := 12) qR30_168 pR30_156

private noncomputable def vR30_144 : Nat :=
  sevenBlock! R 11443 17 3 0 144 12 vR30_156

private theorem pR30_144 :
    Dense.pack ((R.drop 144).take 12) 11443 17 3 0 vR30_156 = vR30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_144 : Dense.pack (R.drop 144) 11443 17 3 0 0 = vR30_144 :=
  Dense.suffix (start := 144) (count := 12) qR30_156 pR30_144

private noncomputable def vR30_132 : Nat :=
  sevenBlock! R 11443 17 3 0 132 12 vR30_144

private theorem pR30_132 :
    Dense.pack ((R.drop 132).take 12) 11443 17 3 0 vR30_144 = vR30_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_132 : Dense.pack (R.drop 132) 11443 17 3 0 0 = vR30_132 :=
  Dense.suffix (start := 132) (count := 12) qR30_144 pR30_132

private noncomputable def vR30_120 : Nat :=
  sevenBlock! R 11443 17 3 0 120 12 vR30_132

private theorem pR30_120 :
    Dense.pack ((R.drop 120).take 12) 11443 17 3 0 vR30_132 = vR30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_120 : Dense.pack (R.drop 120) 11443 17 3 0 0 = vR30_120 :=
  Dense.suffix (start := 120) (count := 12) qR30_132 pR30_120

private noncomputable def vR30_108 : Nat :=
  sevenBlock! R 11443 17 3 0 108 12 vR30_120

private theorem pR30_108 :
    Dense.pack ((R.drop 108).take 12) 11443 17 3 0 vR30_120 = vR30_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_108 : Dense.pack (R.drop 108) 11443 17 3 0 0 = vR30_108 :=
  Dense.suffix (start := 108) (count := 12) qR30_120 pR30_108

private noncomputable def vR30_96 : Nat :=
  sevenBlock! R 11443 17 3 0 96 12 vR30_108

private theorem pR30_96 :
    Dense.pack ((R.drop 96).take 12) 11443 17 3 0 vR30_108 = vR30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_96 : Dense.pack (R.drop 96) 11443 17 3 0 0 = vR30_96 :=
  Dense.suffix (start := 96) (count := 12) qR30_108 pR30_96

private noncomputable def vR30_84 : Nat :=
  sevenBlock! R 11443 17 3 0 84 12 vR30_96

private theorem pR30_84 :
    Dense.pack ((R.drop 84).take 12) 11443 17 3 0 vR30_96 = vR30_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_84 : Dense.pack (R.drop 84) 11443 17 3 0 0 = vR30_84 :=
  Dense.suffix (start := 84) (count := 12) qR30_96 pR30_84

private noncomputable def vR30_72 : Nat :=
  sevenBlock! R 11443 17 3 0 72 12 vR30_84

private theorem pR30_72 :
    Dense.pack ((R.drop 72).take 12) 11443 17 3 0 vR30_84 = vR30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_72 : Dense.pack (R.drop 72) 11443 17 3 0 0 = vR30_72 :=
  Dense.suffix (start := 72) (count := 12) qR30_84 pR30_72

private noncomputable def vR30_60 : Nat :=
  sevenBlock! R 11443 17 3 0 60 12 vR30_72

private theorem pR30_60 :
    Dense.pack ((R.drop 60).take 12) 11443 17 3 0 vR30_72 = vR30_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_60 : Dense.pack (R.drop 60) 11443 17 3 0 0 = vR30_60 :=
  Dense.suffix (start := 60) (count := 12) qR30_72 pR30_60

private noncomputable def vR30_48 : Nat :=
  sevenBlock! R 11443 17 3 0 48 12 vR30_60

private theorem pR30_48 :
    Dense.pack ((R.drop 48).take 12) 11443 17 3 0 vR30_60 = vR30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_48 : Dense.pack (R.drop 48) 11443 17 3 0 0 = vR30_48 :=
  Dense.suffix (start := 48) (count := 12) qR30_60 pR30_48

private noncomputable def vR30_36 : Nat :=
  sevenBlock! R 11443 17 3 0 36 12 vR30_48

private theorem pR30_36 :
    Dense.pack ((R.drop 36).take 12) 11443 17 3 0 vR30_48 = vR30_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_36 : Dense.pack (R.drop 36) 11443 17 3 0 0 = vR30_36 :=
  Dense.suffix (start := 36) (count := 12) qR30_48 pR30_36

private noncomputable def vR30_24 : Nat :=
  sevenBlock! R 11443 17 3 0 24 12 vR30_36

private theorem pR30_24 :
    Dense.pack ((R.drop 24).take 12) 11443 17 3 0 vR30_36 = vR30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_24 : Dense.pack (R.drop 24) 11443 17 3 0 0 = vR30_24 :=
  Dense.suffix (start := 24) (count := 12) qR30_36 pR30_24

private noncomputable def vR30_12 : Nat :=
  sevenBlock! R 11443 17 3 0 12 12 vR30_24

private theorem pR30_12 :
    Dense.pack ((R.drop 12).take 12) 11443 17 3 0 vR30_24 = vR30_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_12 : Dense.pack (R.drop 12) 11443 17 3 0 0 = vR30_12 :=
  Dense.suffix (start := 12) (count := 12) qR30_24 pR30_12

private theorem pR30_0 :
    Dense.pack (R.take 12) 11443 17 3 0 vR30_12 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_0 : Dense.pack R 11443 17 3 0 0 = result30 :=
  Dense.first (count := 12) qR30_12 pR30_0

theorem lightA30 : Dense.widePack L 11443 17 3 0 0 = Dense.widePack R 11443 17 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL30_0,qR30_0]

private noncomputable def vL31_180 : Nat :=
  sevenBlock! L 11443 21 3 1 180 2 0

private theorem qL31_180 : Dense.pack (L.drop 180) 11443 21 3 1 0 = vL31_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL31_168 : Nat :=
  sevenBlock! L 11443 21 3 1 168 12 vL31_180

private theorem pL31_168 :
    Dense.pack ((L.drop 168).take 12) 11443 21 3 1 vL31_180 = vL31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_168 : Dense.pack (L.drop 168) 11443 21 3 1 0 = vL31_168 :=
  Dense.suffix (start := 168) (count := 12) qL31_180 pL31_168

private noncomputable def vL31_156 : Nat :=
  sevenBlock! L 11443 21 3 1 156 12 vL31_168

private theorem pL31_156 :
    Dense.pack ((L.drop 156).take 12) 11443 21 3 1 vL31_168 = vL31_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_156 : Dense.pack (L.drop 156) 11443 21 3 1 0 = vL31_156 :=
  Dense.suffix (start := 156) (count := 12) qL31_168 pL31_156

private noncomputable def vL31_144 : Nat :=
  sevenBlock! L 11443 21 3 1 144 12 vL31_156

private theorem pL31_144 :
    Dense.pack ((L.drop 144).take 12) 11443 21 3 1 vL31_156 = vL31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_144 : Dense.pack (L.drop 144) 11443 21 3 1 0 = vL31_144 :=
  Dense.suffix (start := 144) (count := 12) qL31_156 pL31_144

private noncomputable def vL31_132 : Nat :=
  sevenBlock! L 11443 21 3 1 132 12 vL31_144

private theorem pL31_132 :
    Dense.pack ((L.drop 132).take 12) 11443 21 3 1 vL31_144 = vL31_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_132 : Dense.pack (L.drop 132) 11443 21 3 1 0 = vL31_132 :=
  Dense.suffix (start := 132) (count := 12) qL31_144 pL31_132

private noncomputable def vL31_120 : Nat :=
  sevenBlock! L 11443 21 3 1 120 12 vL31_132

private theorem pL31_120 :
    Dense.pack ((L.drop 120).take 12) 11443 21 3 1 vL31_132 = vL31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_120 : Dense.pack (L.drop 120) 11443 21 3 1 0 = vL31_120 :=
  Dense.suffix (start := 120) (count := 12) qL31_132 pL31_120

private noncomputable def vL31_108 : Nat :=
  sevenBlock! L 11443 21 3 1 108 12 vL31_120

private theorem pL31_108 :
    Dense.pack ((L.drop 108).take 12) 11443 21 3 1 vL31_120 = vL31_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_108 : Dense.pack (L.drop 108) 11443 21 3 1 0 = vL31_108 :=
  Dense.suffix (start := 108) (count := 12) qL31_120 pL31_108

private noncomputable def vL31_96 : Nat :=
  sevenBlock! L 11443 21 3 1 96 12 vL31_108

private theorem pL31_96 :
    Dense.pack ((L.drop 96).take 12) 11443 21 3 1 vL31_108 = vL31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_96 : Dense.pack (L.drop 96) 11443 21 3 1 0 = vL31_96 :=
  Dense.suffix (start := 96) (count := 12) qL31_108 pL31_96

private noncomputable def vL31_84 : Nat :=
  sevenBlock! L 11443 21 3 1 84 12 vL31_96

private theorem pL31_84 :
    Dense.pack ((L.drop 84).take 12) 11443 21 3 1 vL31_96 = vL31_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_84 : Dense.pack (L.drop 84) 11443 21 3 1 0 = vL31_84 :=
  Dense.suffix (start := 84) (count := 12) qL31_96 pL31_84

private noncomputable def vL31_72 : Nat :=
  sevenBlock! L 11443 21 3 1 72 12 vL31_84

private theorem pL31_72 :
    Dense.pack ((L.drop 72).take 12) 11443 21 3 1 vL31_84 = vL31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_72 : Dense.pack (L.drop 72) 11443 21 3 1 0 = vL31_72 :=
  Dense.suffix (start := 72) (count := 12) qL31_84 pL31_72

private noncomputable def vL31_60 : Nat :=
  sevenBlock! L 11443 21 3 1 60 12 vL31_72

private theorem pL31_60 :
    Dense.pack ((L.drop 60).take 12) 11443 21 3 1 vL31_72 = vL31_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_60 : Dense.pack (L.drop 60) 11443 21 3 1 0 = vL31_60 :=
  Dense.suffix (start := 60) (count := 12) qL31_72 pL31_60

private noncomputable def vL31_48 : Nat :=
  sevenBlock! L 11443 21 3 1 48 12 vL31_60

private theorem pL31_48 :
    Dense.pack ((L.drop 48).take 12) 11443 21 3 1 vL31_60 = vL31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_48 : Dense.pack (L.drop 48) 11443 21 3 1 0 = vL31_48 :=
  Dense.suffix (start := 48) (count := 12) qL31_60 pL31_48

private noncomputable def vL31_36 : Nat :=
  sevenBlock! L 11443 21 3 1 36 12 vL31_48

private theorem pL31_36 :
    Dense.pack ((L.drop 36).take 12) 11443 21 3 1 vL31_48 = vL31_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_36 : Dense.pack (L.drop 36) 11443 21 3 1 0 = vL31_36 :=
  Dense.suffix (start := 36) (count := 12) qL31_48 pL31_36

private noncomputable def vL31_24 : Nat :=
  sevenBlock! L 11443 21 3 1 24 12 vL31_36

private theorem pL31_24 :
    Dense.pack ((L.drop 24).take 12) 11443 21 3 1 vL31_36 = vL31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_24 : Dense.pack (L.drop 24) 11443 21 3 1 0 = vL31_24 :=
  Dense.suffix (start := 24) (count := 12) qL31_36 pL31_24

private noncomputable def vL31_12 : Nat :=
  sevenBlock! L 11443 21 3 1 12 12 vL31_24

private theorem pL31_12 :
    Dense.pack ((L.drop 12).take 12) 11443 21 3 1 vL31_24 = vL31_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_12 : Dense.pack (L.drop 12) 11443 21 3 1 0 = vL31_12 :=
  Dense.suffix (start := 12) (count := 12) qL31_24 pL31_12

private noncomputable def result31 : Nat :=
  sevenBlock! L 11443 21 3 1 0 12 vL31_12

private theorem pL31_0 :
    Dense.pack (L.take 12) 11443 21 3 1 vL31_12 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_0 : Dense.pack L 11443 21 3 1 0 = result31 :=
  Dense.first (count := 12) qL31_12 pL31_0

private noncomputable def vR31_180 : Nat :=
  sevenBlock! R 11443 21 3 1 180 2 0

private theorem qR31_180 : Dense.pack (R.drop 180) 11443 21 3 1 0 = vR31_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR31_168 : Nat :=
  sevenBlock! R 11443 21 3 1 168 12 vR31_180

private theorem pR31_168 :
    Dense.pack ((R.drop 168).take 12) 11443 21 3 1 vR31_180 = vR31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_168 : Dense.pack (R.drop 168) 11443 21 3 1 0 = vR31_168 :=
  Dense.suffix (start := 168) (count := 12) qR31_180 pR31_168

private noncomputable def vR31_156 : Nat :=
  sevenBlock! R 11443 21 3 1 156 12 vR31_168

private theorem pR31_156 :
    Dense.pack ((R.drop 156).take 12) 11443 21 3 1 vR31_168 = vR31_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_156 : Dense.pack (R.drop 156) 11443 21 3 1 0 = vR31_156 :=
  Dense.suffix (start := 156) (count := 12) qR31_168 pR31_156

private noncomputable def vR31_144 : Nat :=
  sevenBlock! R 11443 21 3 1 144 12 vR31_156

private theorem pR31_144 :
    Dense.pack ((R.drop 144).take 12) 11443 21 3 1 vR31_156 = vR31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_144 : Dense.pack (R.drop 144) 11443 21 3 1 0 = vR31_144 :=
  Dense.suffix (start := 144) (count := 12) qR31_156 pR31_144

private noncomputable def vR31_132 : Nat :=
  sevenBlock! R 11443 21 3 1 132 12 vR31_144

private theorem pR31_132 :
    Dense.pack ((R.drop 132).take 12) 11443 21 3 1 vR31_144 = vR31_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_132 : Dense.pack (R.drop 132) 11443 21 3 1 0 = vR31_132 :=
  Dense.suffix (start := 132) (count := 12) qR31_144 pR31_132

private noncomputable def vR31_120 : Nat :=
  sevenBlock! R 11443 21 3 1 120 12 vR31_132

private theorem pR31_120 :
    Dense.pack ((R.drop 120).take 12) 11443 21 3 1 vR31_132 = vR31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_120 : Dense.pack (R.drop 120) 11443 21 3 1 0 = vR31_120 :=
  Dense.suffix (start := 120) (count := 12) qR31_132 pR31_120

private noncomputable def vR31_108 : Nat :=
  sevenBlock! R 11443 21 3 1 108 12 vR31_120

private theorem pR31_108 :
    Dense.pack ((R.drop 108).take 12) 11443 21 3 1 vR31_120 = vR31_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_108 : Dense.pack (R.drop 108) 11443 21 3 1 0 = vR31_108 :=
  Dense.suffix (start := 108) (count := 12) qR31_120 pR31_108

private noncomputable def vR31_96 : Nat :=
  sevenBlock! R 11443 21 3 1 96 12 vR31_108

private theorem pR31_96 :
    Dense.pack ((R.drop 96).take 12) 11443 21 3 1 vR31_108 = vR31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_96 : Dense.pack (R.drop 96) 11443 21 3 1 0 = vR31_96 :=
  Dense.suffix (start := 96) (count := 12) qR31_108 pR31_96

private noncomputable def vR31_84 : Nat :=
  sevenBlock! R 11443 21 3 1 84 12 vR31_96

private theorem pR31_84 :
    Dense.pack ((R.drop 84).take 12) 11443 21 3 1 vR31_96 = vR31_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_84 : Dense.pack (R.drop 84) 11443 21 3 1 0 = vR31_84 :=
  Dense.suffix (start := 84) (count := 12) qR31_96 pR31_84

private noncomputable def vR31_72 : Nat :=
  sevenBlock! R 11443 21 3 1 72 12 vR31_84

private theorem pR31_72 :
    Dense.pack ((R.drop 72).take 12) 11443 21 3 1 vR31_84 = vR31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_72 : Dense.pack (R.drop 72) 11443 21 3 1 0 = vR31_72 :=
  Dense.suffix (start := 72) (count := 12) qR31_84 pR31_72

private noncomputable def vR31_60 : Nat :=
  sevenBlock! R 11443 21 3 1 60 12 vR31_72

private theorem pR31_60 :
    Dense.pack ((R.drop 60).take 12) 11443 21 3 1 vR31_72 = vR31_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_60 : Dense.pack (R.drop 60) 11443 21 3 1 0 = vR31_60 :=
  Dense.suffix (start := 60) (count := 12) qR31_72 pR31_60

private noncomputable def vR31_48 : Nat :=
  sevenBlock! R 11443 21 3 1 48 12 vR31_60

private theorem pR31_48 :
    Dense.pack ((R.drop 48).take 12) 11443 21 3 1 vR31_60 = vR31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_48 : Dense.pack (R.drop 48) 11443 21 3 1 0 = vR31_48 :=
  Dense.suffix (start := 48) (count := 12) qR31_60 pR31_48

private noncomputable def vR31_36 : Nat :=
  sevenBlock! R 11443 21 3 1 36 12 vR31_48

private theorem pR31_36 :
    Dense.pack ((R.drop 36).take 12) 11443 21 3 1 vR31_48 = vR31_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_36 : Dense.pack (R.drop 36) 11443 21 3 1 0 = vR31_36 :=
  Dense.suffix (start := 36) (count := 12) qR31_48 pR31_36

private noncomputable def vR31_24 : Nat :=
  sevenBlock! R 11443 21 3 1 24 12 vR31_36

private theorem pR31_24 :
    Dense.pack ((R.drop 24).take 12) 11443 21 3 1 vR31_36 = vR31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_24 : Dense.pack (R.drop 24) 11443 21 3 1 0 = vR31_24 :=
  Dense.suffix (start := 24) (count := 12) qR31_36 pR31_24

private noncomputable def vR31_12 : Nat :=
  sevenBlock! R 11443 21 3 1 12 12 vR31_24

private theorem pR31_12 :
    Dense.pack ((R.drop 12).take 12) 11443 21 3 1 vR31_24 = vR31_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_12 : Dense.pack (R.drop 12) 11443 21 3 1 0 = vR31_12 :=
  Dense.suffix (start := 12) (count := 12) qR31_24 pR31_12

private theorem pR31_0 :
    Dense.pack (R.take 12) 11443 21 3 1 vR31_12 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_0 : Dense.pack R 11443 21 3 1 0 = result31 :=
  Dense.first (count := 12) qR31_12 pR31_0

theorem lightA31 : Dense.widePack L 11443 21 3 1 0 = Dense.widePack R 11443 21 3 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL31_0,qR31_0]

end Erdos699.Peaks.Eight.Ord1340.P181
