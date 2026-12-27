module

public import Erdos699.EightOrd1340Poly181BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 3 for the smaller multiplicities of form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.P181
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP30_180 : Nat :=
  sevenBlock! P 11443 17 3 0 180 2 0

private theorem qP30_180 : Dense.pack (P.drop 180) 11443 17 3 0 0 = vP30_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP30_168 : Nat :=
  sevenBlock! P 11443 17 3 0 168 12 vP30_180

private theorem pP30_168 :
    Dense.pack ((P.drop 168).take 12) 11443 17 3 0 vP30_180 = vP30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_168 : Dense.pack (P.drop 168) 11443 17 3 0 0 = vP30_168 :=
  Dense.suffix (start := 168) (count := 12) qP30_180 pP30_168

private noncomputable def vP30_156 : Nat :=
  sevenBlock! P 11443 17 3 0 156 12 vP30_168

private theorem pP30_156 :
    Dense.pack ((P.drop 156).take 12) 11443 17 3 0 vP30_168 = vP30_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_156 : Dense.pack (P.drop 156) 11443 17 3 0 0 = vP30_156 :=
  Dense.suffix (start := 156) (count := 12) qP30_168 pP30_156

private noncomputable def vP30_144 : Nat :=
  sevenBlock! P 11443 17 3 0 144 12 vP30_156

private theorem pP30_144 :
    Dense.pack ((P.drop 144).take 12) 11443 17 3 0 vP30_156 = vP30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_144 : Dense.pack (P.drop 144) 11443 17 3 0 0 = vP30_144 :=
  Dense.suffix (start := 144) (count := 12) qP30_156 pP30_144

private noncomputable def vP30_132 : Nat :=
  sevenBlock! P 11443 17 3 0 132 12 vP30_144

private theorem pP30_132 :
    Dense.pack ((P.drop 132).take 12) 11443 17 3 0 vP30_144 = vP30_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_132 : Dense.pack (P.drop 132) 11443 17 3 0 0 = vP30_132 :=
  Dense.suffix (start := 132) (count := 12) qP30_144 pP30_132

private noncomputable def vP30_120 : Nat :=
  sevenBlock! P 11443 17 3 0 120 12 vP30_132

private theorem pP30_120 :
    Dense.pack ((P.drop 120).take 12) 11443 17 3 0 vP30_132 = vP30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_120 : Dense.pack (P.drop 120) 11443 17 3 0 0 = vP30_120 :=
  Dense.suffix (start := 120) (count := 12) qP30_132 pP30_120

private noncomputable def vP30_108 : Nat :=
  sevenBlock! P 11443 17 3 0 108 12 vP30_120

private theorem pP30_108 :
    Dense.pack ((P.drop 108).take 12) 11443 17 3 0 vP30_120 = vP30_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_108 : Dense.pack (P.drop 108) 11443 17 3 0 0 = vP30_108 :=
  Dense.suffix (start := 108) (count := 12) qP30_120 pP30_108

private noncomputable def vP30_96 : Nat :=
  sevenBlock! P 11443 17 3 0 96 12 vP30_108

private theorem pP30_96 :
    Dense.pack ((P.drop 96).take 12) 11443 17 3 0 vP30_108 = vP30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_96 : Dense.pack (P.drop 96) 11443 17 3 0 0 = vP30_96 :=
  Dense.suffix (start := 96) (count := 12) qP30_108 pP30_96

private noncomputable def vP30_84 : Nat :=
  sevenBlock! P 11443 17 3 0 84 12 vP30_96

private theorem pP30_84 :
    Dense.pack ((P.drop 84).take 12) 11443 17 3 0 vP30_96 = vP30_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_84 : Dense.pack (P.drop 84) 11443 17 3 0 0 = vP30_84 :=
  Dense.suffix (start := 84) (count := 12) qP30_96 pP30_84

private noncomputable def vP30_72 : Nat :=
  sevenBlock! P 11443 17 3 0 72 12 vP30_84

private theorem pP30_72 :
    Dense.pack ((P.drop 72).take 12) 11443 17 3 0 vP30_84 = vP30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_72 : Dense.pack (P.drop 72) 11443 17 3 0 0 = vP30_72 :=
  Dense.suffix (start := 72) (count := 12) qP30_84 pP30_72

private noncomputable def vP30_60 : Nat :=
  sevenBlock! P 11443 17 3 0 60 12 vP30_72

private theorem pP30_60 :
    Dense.pack ((P.drop 60).take 12) 11443 17 3 0 vP30_72 = vP30_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_60 : Dense.pack (P.drop 60) 11443 17 3 0 0 = vP30_60 :=
  Dense.suffix (start := 60) (count := 12) qP30_72 pP30_60

private noncomputable def vP30_48 : Nat :=
  sevenBlock! P 11443 17 3 0 48 12 vP30_60

private theorem pP30_48 :
    Dense.pack ((P.drop 48).take 12) 11443 17 3 0 vP30_60 = vP30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_48 : Dense.pack (P.drop 48) 11443 17 3 0 0 = vP30_48 :=
  Dense.suffix (start := 48) (count := 12) qP30_60 pP30_48

private noncomputable def vP30_36 : Nat :=
  sevenBlock! P 11443 17 3 0 36 12 vP30_48

private theorem pP30_36 :
    Dense.pack ((P.drop 36).take 12) 11443 17 3 0 vP30_48 = vP30_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_36 : Dense.pack (P.drop 36) 11443 17 3 0 0 = vP30_36 :=
  Dense.suffix (start := 36) (count := 12) qP30_48 pP30_36

private noncomputable def vP30_24 : Nat :=
  sevenBlock! P 11443 17 3 0 24 12 vP30_36

private theorem pP30_24 :
    Dense.pack ((P.drop 24).take 12) 11443 17 3 0 vP30_36 = vP30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_24 : Dense.pack (P.drop 24) 11443 17 3 0 0 = vP30_24 :=
  Dense.suffix (start := 24) (count := 12) qP30_36 pP30_24

private noncomputable def vP30_12 : Nat :=
  sevenBlock! P 11443 17 3 0 12 12 vP30_24

private theorem pP30_12 :
    Dense.pack ((P.drop 12).take 12) 11443 17 3 0 vP30_24 = vP30_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_12 : Dense.pack (P.drop 12) 11443 17 3 0 0 = vP30_12 :=
  Dense.suffix (start := 12) (count := 12) qP30_24 pP30_12

private noncomputable def result30 : Nat :=
  sevenBlock! P 11443 17 3 0 0 12 vP30_12

private theorem pP30_0 :
    Dense.pack (P.take 12) 11443 17 3 0 vP30_12 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_0 : Dense.pack P 11443 17 3 0 0 = result30 :=
  Dense.first (count := 12) qP30_12 pP30_0

private noncomputable def vQ30_180 : Nat :=
  sevenBlock! Q 11443 17 3 0 180 2 0

private theorem qQ30_180 : Dense.pack (Q.drop 180) 11443 17 3 0 0 = vQ30_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ30_168 : Nat :=
  sevenBlock! Q 11443 17 3 0 168 12 vQ30_180

private theorem pQ30_168 :
    Dense.pack ((Q.drop 168).take 12) 11443 17 3 0 vQ30_180 = vQ30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_168 : Dense.pack (Q.drop 168) 11443 17 3 0 0 = vQ30_168 :=
  Dense.suffix (start := 168) (count := 12) qQ30_180 pQ30_168

private noncomputable def vQ30_156 : Nat :=
  sevenBlock! Q 11443 17 3 0 156 12 vQ30_168

private theorem pQ30_156 :
    Dense.pack ((Q.drop 156).take 12) 11443 17 3 0 vQ30_168 = vQ30_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_156 : Dense.pack (Q.drop 156) 11443 17 3 0 0 = vQ30_156 :=
  Dense.suffix (start := 156) (count := 12) qQ30_168 pQ30_156

private noncomputable def vQ30_144 : Nat :=
  sevenBlock! Q 11443 17 3 0 144 12 vQ30_156

private theorem pQ30_144 :
    Dense.pack ((Q.drop 144).take 12) 11443 17 3 0 vQ30_156 = vQ30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_144 : Dense.pack (Q.drop 144) 11443 17 3 0 0 = vQ30_144 :=
  Dense.suffix (start := 144) (count := 12) qQ30_156 pQ30_144

private noncomputable def vQ30_132 : Nat :=
  sevenBlock! Q 11443 17 3 0 132 12 vQ30_144

private theorem pQ30_132 :
    Dense.pack ((Q.drop 132).take 12) 11443 17 3 0 vQ30_144 = vQ30_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_132 : Dense.pack (Q.drop 132) 11443 17 3 0 0 = vQ30_132 :=
  Dense.suffix (start := 132) (count := 12) qQ30_144 pQ30_132

private noncomputable def vQ30_120 : Nat :=
  sevenBlock! Q 11443 17 3 0 120 12 vQ30_132

private theorem pQ30_120 :
    Dense.pack ((Q.drop 120).take 12) 11443 17 3 0 vQ30_132 = vQ30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_120 : Dense.pack (Q.drop 120) 11443 17 3 0 0 = vQ30_120 :=
  Dense.suffix (start := 120) (count := 12) qQ30_132 pQ30_120

private noncomputable def vQ30_108 : Nat :=
  sevenBlock! Q 11443 17 3 0 108 12 vQ30_120

private theorem pQ30_108 :
    Dense.pack ((Q.drop 108).take 12) 11443 17 3 0 vQ30_120 = vQ30_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_108 : Dense.pack (Q.drop 108) 11443 17 3 0 0 = vQ30_108 :=
  Dense.suffix (start := 108) (count := 12) qQ30_120 pQ30_108

private noncomputable def vQ30_96 : Nat :=
  sevenBlock! Q 11443 17 3 0 96 12 vQ30_108

private theorem pQ30_96 :
    Dense.pack ((Q.drop 96).take 12) 11443 17 3 0 vQ30_108 = vQ30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_96 : Dense.pack (Q.drop 96) 11443 17 3 0 0 = vQ30_96 :=
  Dense.suffix (start := 96) (count := 12) qQ30_108 pQ30_96

private noncomputable def vQ30_84 : Nat :=
  sevenBlock! Q 11443 17 3 0 84 12 vQ30_96

private theorem pQ30_84 :
    Dense.pack ((Q.drop 84).take 12) 11443 17 3 0 vQ30_96 = vQ30_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_84 : Dense.pack (Q.drop 84) 11443 17 3 0 0 = vQ30_84 :=
  Dense.suffix (start := 84) (count := 12) qQ30_96 pQ30_84

private noncomputable def vQ30_72 : Nat :=
  sevenBlock! Q 11443 17 3 0 72 12 vQ30_84

private theorem pQ30_72 :
    Dense.pack ((Q.drop 72).take 12) 11443 17 3 0 vQ30_84 = vQ30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_72 : Dense.pack (Q.drop 72) 11443 17 3 0 0 = vQ30_72 :=
  Dense.suffix (start := 72) (count := 12) qQ30_84 pQ30_72

private noncomputable def vQ30_60 : Nat :=
  sevenBlock! Q 11443 17 3 0 60 12 vQ30_72

private theorem pQ30_60 :
    Dense.pack ((Q.drop 60).take 12) 11443 17 3 0 vQ30_72 = vQ30_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_60 : Dense.pack (Q.drop 60) 11443 17 3 0 0 = vQ30_60 :=
  Dense.suffix (start := 60) (count := 12) qQ30_72 pQ30_60

private noncomputable def vQ30_48 : Nat :=
  sevenBlock! Q 11443 17 3 0 48 12 vQ30_60

private theorem pQ30_48 :
    Dense.pack ((Q.drop 48).take 12) 11443 17 3 0 vQ30_60 = vQ30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_48 : Dense.pack (Q.drop 48) 11443 17 3 0 0 = vQ30_48 :=
  Dense.suffix (start := 48) (count := 12) qQ30_60 pQ30_48

private noncomputable def vQ30_36 : Nat :=
  sevenBlock! Q 11443 17 3 0 36 12 vQ30_48

private theorem pQ30_36 :
    Dense.pack ((Q.drop 36).take 12) 11443 17 3 0 vQ30_48 = vQ30_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_36 : Dense.pack (Q.drop 36) 11443 17 3 0 0 = vQ30_36 :=
  Dense.suffix (start := 36) (count := 12) qQ30_48 pQ30_36

private noncomputable def vQ30_24 : Nat :=
  sevenBlock! Q 11443 17 3 0 24 12 vQ30_36

private theorem pQ30_24 :
    Dense.pack ((Q.drop 24).take 12) 11443 17 3 0 vQ30_36 = vQ30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_24 : Dense.pack (Q.drop 24) 11443 17 3 0 0 = vQ30_24 :=
  Dense.suffix (start := 24) (count := 12) qQ30_36 pQ30_24

private noncomputable def vQ30_12 : Nat :=
  sevenBlock! Q 11443 17 3 0 12 12 vQ30_24

private theorem pQ30_12 :
    Dense.pack ((Q.drop 12).take 12) 11443 17 3 0 vQ30_24 = vQ30_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_12 : Dense.pack (Q.drop 12) 11443 17 3 0 0 = vQ30_12 :=
  Dense.suffix (start := 12) (count := 12) qQ30_24 pQ30_12

private theorem pQ30_0 :
    Dense.pack (Q.take 12) 11443 17 3 0 vQ30_12 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_0 : Dense.pack Q 11443 17 3 0 0 = result30 :=
  Dense.first (count := 12) qQ30_12 pQ30_0

theorem lightB30 : Dense.widePack P 11443 17 3 0 0 = Dense.widePack Q 11443 17 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP30_0,qQ30_0]

private noncomputable def vP31_180 : Nat :=
  sevenBlock! P 11443 21 3 1 180 2 0

private theorem qP31_180 : Dense.pack (P.drop 180) 11443 21 3 1 0 = vP31_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP31_168 : Nat :=
  sevenBlock! P 11443 21 3 1 168 12 vP31_180

private theorem pP31_168 :
    Dense.pack ((P.drop 168).take 12) 11443 21 3 1 vP31_180 = vP31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_168 : Dense.pack (P.drop 168) 11443 21 3 1 0 = vP31_168 :=
  Dense.suffix (start := 168) (count := 12) qP31_180 pP31_168

private noncomputable def vP31_156 : Nat :=
  sevenBlock! P 11443 21 3 1 156 12 vP31_168

private theorem pP31_156 :
    Dense.pack ((P.drop 156).take 12) 11443 21 3 1 vP31_168 = vP31_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_156 : Dense.pack (P.drop 156) 11443 21 3 1 0 = vP31_156 :=
  Dense.suffix (start := 156) (count := 12) qP31_168 pP31_156

private noncomputable def vP31_144 : Nat :=
  sevenBlock! P 11443 21 3 1 144 12 vP31_156

private theorem pP31_144 :
    Dense.pack ((P.drop 144).take 12) 11443 21 3 1 vP31_156 = vP31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_144 : Dense.pack (P.drop 144) 11443 21 3 1 0 = vP31_144 :=
  Dense.suffix (start := 144) (count := 12) qP31_156 pP31_144

private noncomputable def vP31_132 : Nat :=
  sevenBlock! P 11443 21 3 1 132 12 vP31_144

private theorem pP31_132 :
    Dense.pack ((P.drop 132).take 12) 11443 21 3 1 vP31_144 = vP31_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_132 : Dense.pack (P.drop 132) 11443 21 3 1 0 = vP31_132 :=
  Dense.suffix (start := 132) (count := 12) qP31_144 pP31_132

private noncomputable def vP31_120 : Nat :=
  sevenBlock! P 11443 21 3 1 120 12 vP31_132

private theorem pP31_120 :
    Dense.pack ((P.drop 120).take 12) 11443 21 3 1 vP31_132 = vP31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_120 : Dense.pack (P.drop 120) 11443 21 3 1 0 = vP31_120 :=
  Dense.suffix (start := 120) (count := 12) qP31_132 pP31_120

private noncomputable def vP31_108 : Nat :=
  sevenBlock! P 11443 21 3 1 108 12 vP31_120

private theorem pP31_108 :
    Dense.pack ((P.drop 108).take 12) 11443 21 3 1 vP31_120 = vP31_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_108 : Dense.pack (P.drop 108) 11443 21 3 1 0 = vP31_108 :=
  Dense.suffix (start := 108) (count := 12) qP31_120 pP31_108

private noncomputable def vP31_96 : Nat :=
  sevenBlock! P 11443 21 3 1 96 12 vP31_108

private theorem pP31_96 :
    Dense.pack ((P.drop 96).take 12) 11443 21 3 1 vP31_108 = vP31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_96 : Dense.pack (P.drop 96) 11443 21 3 1 0 = vP31_96 :=
  Dense.suffix (start := 96) (count := 12) qP31_108 pP31_96

private noncomputable def vP31_84 : Nat :=
  sevenBlock! P 11443 21 3 1 84 12 vP31_96

private theorem pP31_84 :
    Dense.pack ((P.drop 84).take 12) 11443 21 3 1 vP31_96 = vP31_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_84 : Dense.pack (P.drop 84) 11443 21 3 1 0 = vP31_84 :=
  Dense.suffix (start := 84) (count := 12) qP31_96 pP31_84

private noncomputable def vP31_72 : Nat :=
  sevenBlock! P 11443 21 3 1 72 12 vP31_84

private theorem pP31_72 :
    Dense.pack ((P.drop 72).take 12) 11443 21 3 1 vP31_84 = vP31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_72 : Dense.pack (P.drop 72) 11443 21 3 1 0 = vP31_72 :=
  Dense.suffix (start := 72) (count := 12) qP31_84 pP31_72

private noncomputable def vP31_60 : Nat :=
  sevenBlock! P 11443 21 3 1 60 12 vP31_72

private theorem pP31_60 :
    Dense.pack ((P.drop 60).take 12) 11443 21 3 1 vP31_72 = vP31_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_60 : Dense.pack (P.drop 60) 11443 21 3 1 0 = vP31_60 :=
  Dense.suffix (start := 60) (count := 12) qP31_72 pP31_60

private noncomputable def vP31_48 : Nat :=
  sevenBlock! P 11443 21 3 1 48 12 vP31_60

private theorem pP31_48 :
    Dense.pack ((P.drop 48).take 12) 11443 21 3 1 vP31_60 = vP31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_48 : Dense.pack (P.drop 48) 11443 21 3 1 0 = vP31_48 :=
  Dense.suffix (start := 48) (count := 12) qP31_60 pP31_48

private noncomputable def vP31_36 : Nat :=
  sevenBlock! P 11443 21 3 1 36 12 vP31_48

private theorem pP31_36 :
    Dense.pack ((P.drop 36).take 12) 11443 21 3 1 vP31_48 = vP31_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_36 : Dense.pack (P.drop 36) 11443 21 3 1 0 = vP31_36 :=
  Dense.suffix (start := 36) (count := 12) qP31_48 pP31_36

private noncomputable def vP31_24 : Nat :=
  sevenBlock! P 11443 21 3 1 24 12 vP31_36

private theorem pP31_24 :
    Dense.pack ((P.drop 24).take 12) 11443 21 3 1 vP31_36 = vP31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_24 : Dense.pack (P.drop 24) 11443 21 3 1 0 = vP31_24 :=
  Dense.suffix (start := 24) (count := 12) qP31_36 pP31_24

private noncomputable def vP31_12 : Nat :=
  sevenBlock! P 11443 21 3 1 12 12 vP31_24

private theorem pP31_12 :
    Dense.pack ((P.drop 12).take 12) 11443 21 3 1 vP31_24 = vP31_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_12 : Dense.pack (P.drop 12) 11443 21 3 1 0 = vP31_12 :=
  Dense.suffix (start := 12) (count := 12) qP31_24 pP31_12

private noncomputable def result31 : Nat :=
  sevenBlock! P 11443 21 3 1 0 12 vP31_12

private theorem pP31_0 :
    Dense.pack (P.take 12) 11443 21 3 1 vP31_12 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_0 : Dense.pack P 11443 21 3 1 0 = result31 :=
  Dense.first (count := 12) qP31_12 pP31_0

private noncomputable def vQ31_180 : Nat :=
  sevenBlock! Q 11443 21 3 1 180 2 0

private theorem qQ31_180 : Dense.pack (Q.drop 180) 11443 21 3 1 0 = vQ31_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ31_168 : Nat :=
  sevenBlock! Q 11443 21 3 1 168 12 vQ31_180

private theorem pQ31_168 :
    Dense.pack ((Q.drop 168).take 12) 11443 21 3 1 vQ31_180 = vQ31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_168 : Dense.pack (Q.drop 168) 11443 21 3 1 0 = vQ31_168 :=
  Dense.suffix (start := 168) (count := 12) qQ31_180 pQ31_168

private noncomputable def vQ31_156 : Nat :=
  sevenBlock! Q 11443 21 3 1 156 12 vQ31_168

private theorem pQ31_156 :
    Dense.pack ((Q.drop 156).take 12) 11443 21 3 1 vQ31_168 = vQ31_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_156 : Dense.pack (Q.drop 156) 11443 21 3 1 0 = vQ31_156 :=
  Dense.suffix (start := 156) (count := 12) qQ31_168 pQ31_156

private noncomputable def vQ31_144 : Nat :=
  sevenBlock! Q 11443 21 3 1 144 12 vQ31_156

private theorem pQ31_144 :
    Dense.pack ((Q.drop 144).take 12) 11443 21 3 1 vQ31_156 = vQ31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_144 : Dense.pack (Q.drop 144) 11443 21 3 1 0 = vQ31_144 :=
  Dense.suffix (start := 144) (count := 12) qQ31_156 pQ31_144

private noncomputable def vQ31_132 : Nat :=
  sevenBlock! Q 11443 21 3 1 132 12 vQ31_144

private theorem pQ31_132 :
    Dense.pack ((Q.drop 132).take 12) 11443 21 3 1 vQ31_144 = vQ31_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_132 : Dense.pack (Q.drop 132) 11443 21 3 1 0 = vQ31_132 :=
  Dense.suffix (start := 132) (count := 12) qQ31_144 pQ31_132

private noncomputable def vQ31_120 : Nat :=
  sevenBlock! Q 11443 21 3 1 120 12 vQ31_132

private theorem pQ31_120 :
    Dense.pack ((Q.drop 120).take 12) 11443 21 3 1 vQ31_132 = vQ31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_120 : Dense.pack (Q.drop 120) 11443 21 3 1 0 = vQ31_120 :=
  Dense.suffix (start := 120) (count := 12) qQ31_132 pQ31_120

private noncomputable def vQ31_108 : Nat :=
  sevenBlock! Q 11443 21 3 1 108 12 vQ31_120

private theorem pQ31_108 :
    Dense.pack ((Q.drop 108).take 12) 11443 21 3 1 vQ31_120 = vQ31_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_108 : Dense.pack (Q.drop 108) 11443 21 3 1 0 = vQ31_108 :=
  Dense.suffix (start := 108) (count := 12) qQ31_120 pQ31_108

private noncomputable def vQ31_96 : Nat :=
  sevenBlock! Q 11443 21 3 1 96 12 vQ31_108

private theorem pQ31_96 :
    Dense.pack ((Q.drop 96).take 12) 11443 21 3 1 vQ31_108 = vQ31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_96 : Dense.pack (Q.drop 96) 11443 21 3 1 0 = vQ31_96 :=
  Dense.suffix (start := 96) (count := 12) qQ31_108 pQ31_96

private noncomputable def vQ31_84 : Nat :=
  sevenBlock! Q 11443 21 3 1 84 12 vQ31_96

private theorem pQ31_84 :
    Dense.pack ((Q.drop 84).take 12) 11443 21 3 1 vQ31_96 = vQ31_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_84 : Dense.pack (Q.drop 84) 11443 21 3 1 0 = vQ31_84 :=
  Dense.suffix (start := 84) (count := 12) qQ31_96 pQ31_84

private noncomputable def vQ31_72 : Nat :=
  sevenBlock! Q 11443 21 3 1 72 12 vQ31_84

private theorem pQ31_72 :
    Dense.pack ((Q.drop 72).take 12) 11443 21 3 1 vQ31_84 = vQ31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_72 : Dense.pack (Q.drop 72) 11443 21 3 1 0 = vQ31_72 :=
  Dense.suffix (start := 72) (count := 12) qQ31_84 pQ31_72

private noncomputable def vQ31_60 : Nat :=
  sevenBlock! Q 11443 21 3 1 60 12 vQ31_72

private theorem pQ31_60 :
    Dense.pack ((Q.drop 60).take 12) 11443 21 3 1 vQ31_72 = vQ31_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_60 : Dense.pack (Q.drop 60) 11443 21 3 1 0 = vQ31_60 :=
  Dense.suffix (start := 60) (count := 12) qQ31_72 pQ31_60

private noncomputable def vQ31_48 : Nat :=
  sevenBlock! Q 11443 21 3 1 48 12 vQ31_60

private theorem pQ31_48 :
    Dense.pack ((Q.drop 48).take 12) 11443 21 3 1 vQ31_60 = vQ31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_48 : Dense.pack (Q.drop 48) 11443 21 3 1 0 = vQ31_48 :=
  Dense.suffix (start := 48) (count := 12) qQ31_60 pQ31_48

private noncomputable def vQ31_36 : Nat :=
  sevenBlock! Q 11443 21 3 1 36 12 vQ31_48

private theorem pQ31_36 :
    Dense.pack ((Q.drop 36).take 12) 11443 21 3 1 vQ31_48 = vQ31_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_36 : Dense.pack (Q.drop 36) 11443 21 3 1 0 = vQ31_36 :=
  Dense.suffix (start := 36) (count := 12) qQ31_48 pQ31_36

private noncomputable def vQ31_24 : Nat :=
  sevenBlock! Q 11443 21 3 1 24 12 vQ31_36

private theorem pQ31_24 :
    Dense.pack ((Q.drop 24).take 12) 11443 21 3 1 vQ31_36 = vQ31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_24 : Dense.pack (Q.drop 24) 11443 21 3 1 0 = vQ31_24 :=
  Dense.suffix (start := 24) (count := 12) qQ31_36 pQ31_24

private noncomputable def vQ31_12 : Nat :=
  sevenBlock! Q 11443 21 3 1 12 12 vQ31_24

private theorem pQ31_12 :
    Dense.pack ((Q.drop 12).take 12) 11443 21 3 1 vQ31_24 = vQ31_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_12 : Dense.pack (Q.drop 12) 11443 21 3 1 0 = vQ31_12 :=
  Dense.suffix (start := 12) (count := 12) qQ31_24 pQ31_12

private theorem pQ31_0 :
    Dense.pack (Q.take 12) 11443 21 3 1 vQ31_12 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_0 : Dense.pack Q 11443 21 3 1 0 = result31 :=
  Dense.first (count := 12) qQ31_12 pQ31_0

theorem lightB31 : Dense.widePack P 11443 21 3 1 0 = Dense.widePack Q 11443 21 3 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP31_0,qQ31_0]

end Erdos699.Peaks.Eight.Ord1340.P181
