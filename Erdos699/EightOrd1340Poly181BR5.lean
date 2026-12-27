module

public import Erdos699.EightOrd1340Poly181BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinates 5 through 7 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.P181
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP50_180 : Nat :=
  sevenBlock! P 11443 20 5 0 180 2 0

private theorem qP50_180 : Dense.pack (P.drop 180) 11443 20 5 0 0 = vP50_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP50_168 : Nat :=
  sevenBlock! P 11443 20 5 0 168 12 vP50_180

private theorem pP50_168 :
    Dense.pack ((P.drop 168).take 12) 11443 20 5 0 vP50_180 = vP50_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_168 : Dense.pack (P.drop 168) 11443 20 5 0 0 = vP50_168 :=
  Dense.suffix (start := 168) (count := 12) qP50_180 pP50_168

private noncomputable def vP50_156 : Nat :=
  sevenBlock! P 11443 20 5 0 156 12 vP50_168

private theorem pP50_156 :
    Dense.pack ((P.drop 156).take 12) 11443 20 5 0 vP50_168 = vP50_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_156 : Dense.pack (P.drop 156) 11443 20 5 0 0 = vP50_156 :=
  Dense.suffix (start := 156) (count := 12) qP50_168 pP50_156

private noncomputable def vP50_144 : Nat :=
  sevenBlock! P 11443 20 5 0 144 12 vP50_156

private theorem pP50_144 :
    Dense.pack ((P.drop 144).take 12) 11443 20 5 0 vP50_156 = vP50_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_144 : Dense.pack (P.drop 144) 11443 20 5 0 0 = vP50_144 :=
  Dense.suffix (start := 144) (count := 12) qP50_156 pP50_144

private noncomputable def vP50_132 : Nat :=
  sevenBlock! P 11443 20 5 0 132 12 vP50_144

private theorem pP50_132 :
    Dense.pack ((P.drop 132).take 12) 11443 20 5 0 vP50_144 = vP50_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_132 : Dense.pack (P.drop 132) 11443 20 5 0 0 = vP50_132 :=
  Dense.suffix (start := 132) (count := 12) qP50_144 pP50_132

private noncomputable def vP50_120 : Nat :=
  sevenBlock! P 11443 20 5 0 120 12 vP50_132

private theorem pP50_120 :
    Dense.pack ((P.drop 120).take 12) 11443 20 5 0 vP50_132 = vP50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_120 : Dense.pack (P.drop 120) 11443 20 5 0 0 = vP50_120 :=
  Dense.suffix (start := 120) (count := 12) qP50_132 pP50_120

private noncomputable def vP50_108 : Nat :=
  sevenBlock! P 11443 20 5 0 108 12 vP50_120

private theorem pP50_108 :
    Dense.pack ((P.drop 108).take 12) 11443 20 5 0 vP50_120 = vP50_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_108 : Dense.pack (P.drop 108) 11443 20 5 0 0 = vP50_108 :=
  Dense.suffix (start := 108) (count := 12) qP50_120 pP50_108

private noncomputable def vP50_96 : Nat :=
  sevenBlock! P 11443 20 5 0 96 12 vP50_108

private theorem pP50_96 :
    Dense.pack ((P.drop 96).take 12) 11443 20 5 0 vP50_108 = vP50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_96 : Dense.pack (P.drop 96) 11443 20 5 0 0 = vP50_96 :=
  Dense.suffix (start := 96) (count := 12) qP50_108 pP50_96

private noncomputable def vP50_84 : Nat :=
  sevenBlock! P 11443 20 5 0 84 12 vP50_96

private theorem pP50_84 :
    Dense.pack ((P.drop 84).take 12) 11443 20 5 0 vP50_96 = vP50_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_84 : Dense.pack (P.drop 84) 11443 20 5 0 0 = vP50_84 :=
  Dense.suffix (start := 84) (count := 12) qP50_96 pP50_84

private noncomputable def vP50_72 : Nat :=
  sevenBlock! P 11443 20 5 0 72 12 vP50_84

private theorem pP50_72 :
    Dense.pack ((P.drop 72).take 12) 11443 20 5 0 vP50_84 = vP50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_72 : Dense.pack (P.drop 72) 11443 20 5 0 0 = vP50_72 :=
  Dense.suffix (start := 72) (count := 12) qP50_84 pP50_72

private noncomputable def vP50_60 : Nat :=
  sevenBlock! P 11443 20 5 0 60 12 vP50_72

private theorem pP50_60 :
    Dense.pack ((P.drop 60).take 12) 11443 20 5 0 vP50_72 = vP50_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_60 : Dense.pack (P.drop 60) 11443 20 5 0 0 = vP50_60 :=
  Dense.suffix (start := 60) (count := 12) qP50_72 pP50_60

private noncomputable def vP50_48 : Nat :=
  sevenBlock! P 11443 20 5 0 48 12 vP50_60

private theorem pP50_48 :
    Dense.pack ((P.drop 48).take 12) 11443 20 5 0 vP50_60 = vP50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_48 : Dense.pack (P.drop 48) 11443 20 5 0 0 = vP50_48 :=
  Dense.suffix (start := 48) (count := 12) qP50_60 pP50_48

private noncomputable def vP50_36 : Nat :=
  sevenBlock! P 11443 20 5 0 36 12 vP50_48

private theorem pP50_36 :
    Dense.pack ((P.drop 36).take 12) 11443 20 5 0 vP50_48 = vP50_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_36 : Dense.pack (P.drop 36) 11443 20 5 0 0 = vP50_36 :=
  Dense.suffix (start := 36) (count := 12) qP50_48 pP50_36

private noncomputable def vP50_24 : Nat :=
  sevenBlock! P 11443 20 5 0 24 12 vP50_36

private theorem pP50_24 :
    Dense.pack ((P.drop 24).take 12) 11443 20 5 0 vP50_36 = vP50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_24 : Dense.pack (P.drop 24) 11443 20 5 0 0 = vP50_24 :=
  Dense.suffix (start := 24) (count := 12) qP50_36 pP50_24

private noncomputable def vP50_12 : Nat :=
  sevenBlock! P 11443 20 5 0 12 12 vP50_24

private theorem pP50_12 :
    Dense.pack ((P.drop 12).take 12) 11443 20 5 0 vP50_24 = vP50_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_12 : Dense.pack (P.drop 12) 11443 20 5 0 0 = vP50_12 :=
  Dense.suffix (start := 12) (count := 12) qP50_24 pP50_12

private noncomputable def result50 : Nat :=
  sevenBlock! P 11443 20 5 0 0 12 vP50_12

private theorem pP50_0 :
    Dense.pack (P.take 12) 11443 20 5 0 vP50_12 = result50 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_0 : Dense.pack P 11443 20 5 0 0 = result50 :=
  Dense.first (count := 12) qP50_12 pP50_0

private noncomputable def vQ50_180 : Nat :=
  sevenBlock! Q 11443 20 5 0 180 2 0

private theorem qQ50_180 : Dense.pack (Q.drop 180) 11443 20 5 0 0 = vQ50_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ50_168 : Nat :=
  sevenBlock! Q 11443 20 5 0 168 12 vQ50_180

private theorem pQ50_168 :
    Dense.pack ((Q.drop 168).take 12) 11443 20 5 0 vQ50_180 = vQ50_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_168 : Dense.pack (Q.drop 168) 11443 20 5 0 0 = vQ50_168 :=
  Dense.suffix (start := 168) (count := 12) qQ50_180 pQ50_168

private noncomputable def vQ50_156 : Nat :=
  sevenBlock! Q 11443 20 5 0 156 12 vQ50_168

private theorem pQ50_156 :
    Dense.pack ((Q.drop 156).take 12) 11443 20 5 0 vQ50_168 = vQ50_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_156 : Dense.pack (Q.drop 156) 11443 20 5 0 0 = vQ50_156 :=
  Dense.suffix (start := 156) (count := 12) qQ50_168 pQ50_156

private noncomputable def vQ50_144 : Nat :=
  sevenBlock! Q 11443 20 5 0 144 12 vQ50_156

private theorem pQ50_144 :
    Dense.pack ((Q.drop 144).take 12) 11443 20 5 0 vQ50_156 = vQ50_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_144 : Dense.pack (Q.drop 144) 11443 20 5 0 0 = vQ50_144 :=
  Dense.suffix (start := 144) (count := 12) qQ50_156 pQ50_144

private noncomputable def vQ50_132 : Nat :=
  sevenBlock! Q 11443 20 5 0 132 12 vQ50_144

private theorem pQ50_132 :
    Dense.pack ((Q.drop 132).take 12) 11443 20 5 0 vQ50_144 = vQ50_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_132 : Dense.pack (Q.drop 132) 11443 20 5 0 0 = vQ50_132 :=
  Dense.suffix (start := 132) (count := 12) qQ50_144 pQ50_132

private noncomputable def vQ50_120 : Nat :=
  sevenBlock! Q 11443 20 5 0 120 12 vQ50_132

private theorem pQ50_120 :
    Dense.pack ((Q.drop 120).take 12) 11443 20 5 0 vQ50_132 = vQ50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_120 : Dense.pack (Q.drop 120) 11443 20 5 0 0 = vQ50_120 :=
  Dense.suffix (start := 120) (count := 12) qQ50_132 pQ50_120

private noncomputable def vQ50_108 : Nat :=
  sevenBlock! Q 11443 20 5 0 108 12 vQ50_120

private theorem pQ50_108 :
    Dense.pack ((Q.drop 108).take 12) 11443 20 5 0 vQ50_120 = vQ50_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_108 : Dense.pack (Q.drop 108) 11443 20 5 0 0 = vQ50_108 :=
  Dense.suffix (start := 108) (count := 12) qQ50_120 pQ50_108

private noncomputable def vQ50_96 : Nat :=
  sevenBlock! Q 11443 20 5 0 96 12 vQ50_108

private theorem pQ50_96 :
    Dense.pack ((Q.drop 96).take 12) 11443 20 5 0 vQ50_108 = vQ50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_96 : Dense.pack (Q.drop 96) 11443 20 5 0 0 = vQ50_96 :=
  Dense.suffix (start := 96) (count := 12) qQ50_108 pQ50_96

private noncomputable def vQ50_84 : Nat :=
  sevenBlock! Q 11443 20 5 0 84 12 vQ50_96

private theorem pQ50_84 :
    Dense.pack ((Q.drop 84).take 12) 11443 20 5 0 vQ50_96 = vQ50_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_84 : Dense.pack (Q.drop 84) 11443 20 5 0 0 = vQ50_84 :=
  Dense.suffix (start := 84) (count := 12) qQ50_96 pQ50_84

private noncomputable def vQ50_72 : Nat :=
  sevenBlock! Q 11443 20 5 0 72 12 vQ50_84

private theorem pQ50_72 :
    Dense.pack ((Q.drop 72).take 12) 11443 20 5 0 vQ50_84 = vQ50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_72 : Dense.pack (Q.drop 72) 11443 20 5 0 0 = vQ50_72 :=
  Dense.suffix (start := 72) (count := 12) qQ50_84 pQ50_72

private noncomputable def vQ50_60 : Nat :=
  sevenBlock! Q 11443 20 5 0 60 12 vQ50_72

private theorem pQ50_60 :
    Dense.pack ((Q.drop 60).take 12) 11443 20 5 0 vQ50_72 = vQ50_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_60 : Dense.pack (Q.drop 60) 11443 20 5 0 0 = vQ50_60 :=
  Dense.suffix (start := 60) (count := 12) qQ50_72 pQ50_60

private noncomputable def vQ50_48 : Nat :=
  sevenBlock! Q 11443 20 5 0 48 12 vQ50_60

private theorem pQ50_48 :
    Dense.pack ((Q.drop 48).take 12) 11443 20 5 0 vQ50_60 = vQ50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_48 : Dense.pack (Q.drop 48) 11443 20 5 0 0 = vQ50_48 :=
  Dense.suffix (start := 48) (count := 12) qQ50_60 pQ50_48

private noncomputable def vQ50_36 : Nat :=
  sevenBlock! Q 11443 20 5 0 36 12 vQ50_48

private theorem pQ50_36 :
    Dense.pack ((Q.drop 36).take 12) 11443 20 5 0 vQ50_48 = vQ50_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_36 : Dense.pack (Q.drop 36) 11443 20 5 0 0 = vQ50_36 :=
  Dense.suffix (start := 36) (count := 12) qQ50_48 pQ50_36

private noncomputable def vQ50_24 : Nat :=
  sevenBlock! Q 11443 20 5 0 24 12 vQ50_36

private theorem pQ50_24 :
    Dense.pack ((Q.drop 24).take 12) 11443 20 5 0 vQ50_36 = vQ50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_24 : Dense.pack (Q.drop 24) 11443 20 5 0 0 = vQ50_24 :=
  Dense.suffix (start := 24) (count := 12) qQ50_36 pQ50_24

private noncomputable def vQ50_12 : Nat :=
  sevenBlock! Q 11443 20 5 0 12 12 vQ50_24

private theorem pQ50_12 :
    Dense.pack ((Q.drop 12).take 12) 11443 20 5 0 vQ50_24 = vQ50_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_12 : Dense.pack (Q.drop 12) 11443 20 5 0 0 = vQ50_12 :=
  Dense.suffix (start := 12) (count := 12) qQ50_24 pQ50_12

private theorem pQ50_0 :
    Dense.pack (Q.take 12) 11443 20 5 0 vQ50_12 = result50 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_0 : Dense.pack Q 11443 20 5 0 0 = result50 :=
  Dense.first (count := 12) qQ50_12 pQ50_0

private theorem check50 : Dense.widePack P 11443 20 5 0 0 = Dense.widePack Q 11443 20 5 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP50_0,qQ50_0]

private noncomputable def vP51_180 : Nat :=
  sevenBlock! P 11443 20 5 1 180 2 0

private theorem qP51_180 : Dense.pack (P.drop 180) 11443 20 5 1 0 = vP51_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP51_168 : Nat :=
  sevenBlock! P 11443 20 5 1 168 12 vP51_180

private theorem pP51_168 :
    Dense.pack ((P.drop 168).take 12) 11443 20 5 1 vP51_180 = vP51_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_168 : Dense.pack (P.drop 168) 11443 20 5 1 0 = vP51_168 :=
  Dense.suffix (start := 168) (count := 12) qP51_180 pP51_168

private noncomputable def vP51_156 : Nat :=
  sevenBlock! P 11443 20 5 1 156 12 vP51_168

private theorem pP51_156 :
    Dense.pack ((P.drop 156).take 12) 11443 20 5 1 vP51_168 = vP51_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_156 : Dense.pack (P.drop 156) 11443 20 5 1 0 = vP51_156 :=
  Dense.suffix (start := 156) (count := 12) qP51_168 pP51_156

private noncomputable def vP51_144 : Nat :=
  sevenBlock! P 11443 20 5 1 144 12 vP51_156

private theorem pP51_144 :
    Dense.pack ((P.drop 144).take 12) 11443 20 5 1 vP51_156 = vP51_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_144 : Dense.pack (P.drop 144) 11443 20 5 1 0 = vP51_144 :=
  Dense.suffix (start := 144) (count := 12) qP51_156 pP51_144

private noncomputable def vP51_132 : Nat :=
  sevenBlock! P 11443 20 5 1 132 12 vP51_144

private theorem pP51_132 :
    Dense.pack ((P.drop 132).take 12) 11443 20 5 1 vP51_144 = vP51_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_132 : Dense.pack (P.drop 132) 11443 20 5 1 0 = vP51_132 :=
  Dense.suffix (start := 132) (count := 12) qP51_144 pP51_132

private noncomputable def vP51_120 : Nat :=
  sevenBlock! P 11443 20 5 1 120 12 vP51_132

private theorem pP51_120 :
    Dense.pack ((P.drop 120).take 12) 11443 20 5 1 vP51_132 = vP51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_120 : Dense.pack (P.drop 120) 11443 20 5 1 0 = vP51_120 :=
  Dense.suffix (start := 120) (count := 12) qP51_132 pP51_120

private noncomputable def vP51_108 : Nat :=
  sevenBlock! P 11443 20 5 1 108 12 vP51_120

private theorem pP51_108 :
    Dense.pack ((P.drop 108).take 12) 11443 20 5 1 vP51_120 = vP51_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_108 : Dense.pack (P.drop 108) 11443 20 5 1 0 = vP51_108 :=
  Dense.suffix (start := 108) (count := 12) qP51_120 pP51_108

private noncomputable def vP51_96 : Nat :=
  sevenBlock! P 11443 20 5 1 96 12 vP51_108

private theorem pP51_96 :
    Dense.pack ((P.drop 96).take 12) 11443 20 5 1 vP51_108 = vP51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_96 : Dense.pack (P.drop 96) 11443 20 5 1 0 = vP51_96 :=
  Dense.suffix (start := 96) (count := 12) qP51_108 pP51_96

private noncomputable def vP51_84 : Nat :=
  sevenBlock! P 11443 20 5 1 84 12 vP51_96

private theorem pP51_84 :
    Dense.pack ((P.drop 84).take 12) 11443 20 5 1 vP51_96 = vP51_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_84 : Dense.pack (P.drop 84) 11443 20 5 1 0 = vP51_84 :=
  Dense.suffix (start := 84) (count := 12) qP51_96 pP51_84

private noncomputable def vP51_72 : Nat :=
  sevenBlock! P 11443 20 5 1 72 12 vP51_84

private theorem pP51_72 :
    Dense.pack ((P.drop 72).take 12) 11443 20 5 1 vP51_84 = vP51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_72 : Dense.pack (P.drop 72) 11443 20 5 1 0 = vP51_72 :=
  Dense.suffix (start := 72) (count := 12) qP51_84 pP51_72

private noncomputable def vP51_60 : Nat :=
  sevenBlock! P 11443 20 5 1 60 12 vP51_72

private theorem pP51_60 :
    Dense.pack ((P.drop 60).take 12) 11443 20 5 1 vP51_72 = vP51_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_60 : Dense.pack (P.drop 60) 11443 20 5 1 0 = vP51_60 :=
  Dense.suffix (start := 60) (count := 12) qP51_72 pP51_60

private noncomputable def vP51_48 : Nat :=
  sevenBlock! P 11443 20 5 1 48 12 vP51_60

private theorem pP51_48 :
    Dense.pack ((P.drop 48).take 12) 11443 20 5 1 vP51_60 = vP51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_48 : Dense.pack (P.drop 48) 11443 20 5 1 0 = vP51_48 :=
  Dense.suffix (start := 48) (count := 12) qP51_60 pP51_48

private noncomputable def vP51_36 : Nat :=
  sevenBlock! P 11443 20 5 1 36 12 vP51_48

private theorem pP51_36 :
    Dense.pack ((P.drop 36).take 12) 11443 20 5 1 vP51_48 = vP51_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_36 : Dense.pack (P.drop 36) 11443 20 5 1 0 = vP51_36 :=
  Dense.suffix (start := 36) (count := 12) qP51_48 pP51_36

private noncomputable def vP51_24 : Nat :=
  sevenBlock! P 11443 20 5 1 24 12 vP51_36

private theorem pP51_24 :
    Dense.pack ((P.drop 24).take 12) 11443 20 5 1 vP51_36 = vP51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_24 : Dense.pack (P.drop 24) 11443 20 5 1 0 = vP51_24 :=
  Dense.suffix (start := 24) (count := 12) qP51_36 pP51_24

private noncomputable def vP51_12 : Nat :=
  sevenBlock! P 11443 20 5 1 12 12 vP51_24

private theorem pP51_12 :
    Dense.pack ((P.drop 12).take 12) 11443 20 5 1 vP51_24 = vP51_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_12 : Dense.pack (P.drop 12) 11443 20 5 1 0 = vP51_12 :=
  Dense.suffix (start := 12) (count := 12) qP51_24 pP51_12

private noncomputable def result51 : Nat :=
  sevenBlock! P 11443 20 5 1 0 12 vP51_12

private theorem pP51_0 :
    Dense.pack (P.take 12) 11443 20 5 1 vP51_12 = result51 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_0 : Dense.pack P 11443 20 5 1 0 = result51 :=
  Dense.first (count := 12) qP51_12 pP51_0

private noncomputable def vQ51_180 : Nat :=
  sevenBlock! Q 11443 20 5 1 180 2 0

private theorem qQ51_180 : Dense.pack (Q.drop 180) 11443 20 5 1 0 = vQ51_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ51_168 : Nat :=
  sevenBlock! Q 11443 20 5 1 168 12 vQ51_180

private theorem pQ51_168 :
    Dense.pack ((Q.drop 168).take 12) 11443 20 5 1 vQ51_180 = vQ51_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_168 : Dense.pack (Q.drop 168) 11443 20 5 1 0 = vQ51_168 :=
  Dense.suffix (start := 168) (count := 12) qQ51_180 pQ51_168

private noncomputable def vQ51_156 : Nat :=
  sevenBlock! Q 11443 20 5 1 156 12 vQ51_168

private theorem pQ51_156 :
    Dense.pack ((Q.drop 156).take 12) 11443 20 5 1 vQ51_168 = vQ51_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_156 : Dense.pack (Q.drop 156) 11443 20 5 1 0 = vQ51_156 :=
  Dense.suffix (start := 156) (count := 12) qQ51_168 pQ51_156

private noncomputable def vQ51_144 : Nat :=
  sevenBlock! Q 11443 20 5 1 144 12 vQ51_156

private theorem pQ51_144 :
    Dense.pack ((Q.drop 144).take 12) 11443 20 5 1 vQ51_156 = vQ51_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_144 : Dense.pack (Q.drop 144) 11443 20 5 1 0 = vQ51_144 :=
  Dense.suffix (start := 144) (count := 12) qQ51_156 pQ51_144

private noncomputable def vQ51_132 : Nat :=
  sevenBlock! Q 11443 20 5 1 132 12 vQ51_144

private theorem pQ51_132 :
    Dense.pack ((Q.drop 132).take 12) 11443 20 5 1 vQ51_144 = vQ51_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_132 : Dense.pack (Q.drop 132) 11443 20 5 1 0 = vQ51_132 :=
  Dense.suffix (start := 132) (count := 12) qQ51_144 pQ51_132

private noncomputable def vQ51_120 : Nat :=
  sevenBlock! Q 11443 20 5 1 120 12 vQ51_132

private theorem pQ51_120 :
    Dense.pack ((Q.drop 120).take 12) 11443 20 5 1 vQ51_132 = vQ51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_120 : Dense.pack (Q.drop 120) 11443 20 5 1 0 = vQ51_120 :=
  Dense.suffix (start := 120) (count := 12) qQ51_132 pQ51_120

private noncomputable def vQ51_108 : Nat :=
  sevenBlock! Q 11443 20 5 1 108 12 vQ51_120

private theorem pQ51_108 :
    Dense.pack ((Q.drop 108).take 12) 11443 20 5 1 vQ51_120 = vQ51_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_108 : Dense.pack (Q.drop 108) 11443 20 5 1 0 = vQ51_108 :=
  Dense.suffix (start := 108) (count := 12) qQ51_120 pQ51_108

private noncomputable def vQ51_96 : Nat :=
  sevenBlock! Q 11443 20 5 1 96 12 vQ51_108

private theorem pQ51_96 :
    Dense.pack ((Q.drop 96).take 12) 11443 20 5 1 vQ51_108 = vQ51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_96 : Dense.pack (Q.drop 96) 11443 20 5 1 0 = vQ51_96 :=
  Dense.suffix (start := 96) (count := 12) qQ51_108 pQ51_96

private noncomputable def vQ51_84 : Nat :=
  sevenBlock! Q 11443 20 5 1 84 12 vQ51_96

private theorem pQ51_84 :
    Dense.pack ((Q.drop 84).take 12) 11443 20 5 1 vQ51_96 = vQ51_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_84 : Dense.pack (Q.drop 84) 11443 20 5 1 0 = vQ51_84 :=
  Dense.suffix (start := 84) (count := 12) qQ51_96 pQ51_84

private noncomputable def vQ51_72 : Nat :=
  sevenBlock! Q 11443 20 5 1 72 12 vQ51_84

private theorem pQ51_72 :
    Dense.pack ((Q.drop 72).take 12) 11443 20 5 1 vQ51_84 = vQ51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_72 : Dense.pack (Q.drop 72) 11443 20 5 1 0 = vQ51_72 :=
  Dense.suffix (start := 72) (count := 12) qQ51_84 pQ51_72

private noncomputable def vQ51_60 : Nat :=
  sevenBlock! Q 11443 20 5 1 60 12 vQ51_72

private theorem pQ51_60 :
    Dense.pack ((Q.drop 60).take 12) 11443 20 5 1 vQ51_72 = vQ51_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_60 : Dense.pack (Q.drop 60) 11443 20 5 1 0 = vQ51_60 :=
  Dense.suffix (start := 60) (count := 12) qQ51_72 pQ51_60

private noncomputable def vQ51_48 : Nat :=
  sevenBlock! Q 11443 20 5 1 48 12 vQ51_60

private theorem pQ51_48 :
    Dense.pack ((Q.drop 48).take 12) 11443 20 5 1 vQ51_60 = vQ51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_48 : Dense.pack (Q.drop 48) 11443 20 5 1 0 = vQ51_48 :=
  Dense.suffix (start := 48) (count := 12) qQ51_60 pQ51_48

private noncomputable def vQ51_36 : Nat :=
  sevenBlock! Q 11443 20 5 1 36 12 vQ51_48

private theorem pQ51_36 :
    Dense.pack ((Q.drop 36).take 12) 11443 20 5 1 vQ51_48 = vQ51_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_36 : Dense.pack (Q.drop 36) 11443 20 5 1 0 = vQ51_36 :=
  Dense.suffix (start := 36) (count := 12) qQ51_48 pQ51_36

private noncomputable def vQ51_24 : Nat :=
  sevenBlock! Q 11443 20 5 1 24 12 vQ51_36

private theorem pQ51_24 :
    Dense.pack ((Q.drop 24).take 12) 11443 20 5 1 vQ51_36 = vQ51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_24 : Dense.pack (Q.drop 24) 11443 20 5 1 0 = vQ51_24 :=
  Dense.suffix (start := 24) (count := 12) qQ51_36 pQ51_24

private noncomputable def vQ51_12 : Nat :=
  sevenBlock! Q 11443 20 5 1 12 12 vQ51_24

private theorem pQ51_12 :
    Dense.pack ((Q.drop 12).take 12) 11443 20 5 1 vQ51_24 = vQ51_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_12 : Dense.pack (Q.drop 12) 11443 20 5 1 0 = vQ51_12 :=
  Dense.suffix (start := 12) (count := 12) qQ51_24 pQ51_12

private theorem pQ51_0 :
    Dense.pack (Q.take 12) 11443 20 5 1 vQ51_12 = result51 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_0 : Dense.pack Q 11443 20 5 1 0 = result51 :=
  Dense.first (count := 12) qQ51_12 pQ51_0

private theorem check51 : Dense.widePack P 11443 20 5 1 0 = Dense.widePack Q 11443 20 5 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP51_0,qQ51_0]

private noncomputable def vP52_176 : Nat :=
  sevenBlock! P 11443 25 5 2 176 6 0

private theorem qP52_176 : Dense.pack (P.drop 176) 11443 25 5 2 0 = vP52_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP52_168 : Nat :=
  sevenBlock! P 11443 25 5 2 168 8 vP52_176

private theorem pP52_168 :
    Dense.pack ((P.drop 168).take 8) 11443 25 5 2 vP52_176 = vP52_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_168 : Dense.pack (P.drop 168) 11443 25 5 2 0 = vP52_168 :=
  Dense.suffix (start := 168) (count := 8) qP52_176 pP52_168

private noncomputable def vP52_160 : Nat :=
  sevenBlock! P 11443 25 5 2 160 8 vP52_168

private theorem pP52_160 :
    Dense.pack ((P.drop 160).take 8) 11443 25 5 2 vP52_168 = vP52_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_160 : Dense.pack (P.drop 160) 11443 25 5 2 0 = vP52_160 :=
  Dense.suffix (start := 160) (count := 8) qP52_168 pP52_160

private noncomputable def vP52_152 : Nat :=
  sevenBlock! P 11443 25 5 2 152 8 vP52_160

private theorem pP52_152 :
    Dense.pack ((P.drop 152).take 8) 11443 25 5 2 vP52_160 = vP52_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_152 : Dense.pack (P.drop 152) 11443 25 5 2 0 = vP52_152 :=
  Dense.suffix (start := 152) (count := 8) qP52_160 pP52_152

private noncomputable def vP52_144 : Nat :=
  sevenBlock! P 11443 25 5 2 144 8 vP52_152

private theorem pP52_144 :
    Dense.pack ((P.drop 144).take 8) 11443 25 5 2 vP52_152 = vP52_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_144 : Dense.pack (P.drop 144) 11443 25 5 2 0 = vP52_144 :=
  Dense.suffix (start := 144) (count := 8) qP52_152 pP52_144

private noncomputable def vP52_136 : Nat :=
  sevenBlock! P 11443 25 5 2 136 8 vP52_144

private theorem pP52_136 :
    Dense.pack ((P.drop 136).take 8) 11443 25 5 2 vP52_144 = vP52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_136 : Dense.pack (P.drop 136) 11443 25 5 2 0 = vP52_136 :=
  Dense.suffix (start := 136) (count := 8) qP52_144 pP52_136

private noncomputable def vP52_128 : Nat :=
  sevenBlock! P 11443 25 5 2 128 8 vP52_136

private theorem pP52_128 :
    Dense.pack ((P.drop 128).take 8) 11443 25 5 2 vP52_136 = vP52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_128 : Dense.pack (P.drop 128) 11443 25 5 2 0 = vP52_128 :=
  Dense.suffix (start := 128) (count := 8) qP52_136 pP52_128

private noncomputable def vP52_120 : Nat :=
  sevenBlock! P 11443 25 5 2 120 8 vP52_128

private theorem pP52_120 :
    Dense.pack ((P.drop 120).take 8) 11443 25 5 2 vP52_128 = vP52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_120 : Dense.pack (P.drop 120) 11443 25 5 2 0 = vP52_120 :=
  Dense.suffix (start := 120) (count := 8) qP52_128 pP52_120

private noncomputable def vP52_112 : Nat :=
  sevenBlock! P 11443 25 5 2 112 8 vP52_120

private theorem pP52_112 :
    Dense.pack ((P.drop 112).take 8) 11443 25 5 2 vP52_120 = vP52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_112 : Dense.pack (P.drop 112) 11443 25 5 2 0 = vP52_112 :=
  Dense.suffix (start := 112) (count := 8) qP52_120 pP52_112

private noncomputable def vP52_104 : Nat :=
  sevenBlock! P 11443 25 5 2 104 8 vP52_112

private theorem pP52_104 :
    Dense.pack ((P.drop 104).take 8) 11443 25 5 2 vP52_112 = vP52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_104 : Dense.pack (P.drop 104) 11443 25 5 2 0 = vP52_104 :=
  Dense.suffix (start := 104) (count := 8) qP52_112 pP52_104

private noncomputable def vP52_96 : Nat :=
  sevenBlock! P 11443 25 5 2 96 8 vP52_104

private theorem pP52_96 :
    Dense.pack ((P.drop 96).take 8) 11443 25 5 2 vP52_104 = vP52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_96 : Dense.pack (P.drop 96) 11443 25 5 2 0 = vP52_96 :=
  Dense.suffix (start := 96) (count := 8) qP52_104 pP52_96

private noncomputable def vP52_88 : Nat :=
  sevenBlock! P 11443 25 5 2 88 8 vP52_96

private theorem pP52_88 :
    Dense.pack ((P.drop 88).take 8) 11443 25 5 2 vP52_96 = vP52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_88 : Dense.pack (P.drop 88) 11443 25 5 2 0 = vP52_88 :=
  Dense.suffix (start := 88) (count := 8) qP52_96 pP52_88

private noncomputable def vP52_80 : Nat :=
  sevenBlock! P 11443 25 5 2 80 8 vP52_88

private theorem pP52_80 :
    Dense.pack ((P.drop 80).take 8) 11443 25 5 2 vP52_88 = vP52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_80 : Dense.pack (P.drop 80) 11443 25 5 2 0 = vP52_80 :=
  Dense.suffix (start := 80) (count := 8) qP52_88 pP52_80

private noncomputable def vP52_72 : Nat :=
  sevenBlock! P 11443 25 5 2 72 8 vP52_80

private theorem pP52_72 :
    Dense.pack ((P.drop 72).take 8) 11443 25 5 2 vP52_80 = vP52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_72 : Dense.pack (P.drop 72) 11443 25 5 2 0 = vP52_72 :=
  Dense.suffix (start := 72) (count := 8) qP52_80 pP52_72

private noncomputable def vP52_64 : Nat :=
  sevenBlock! P 11443 25 5 2 64 8 vP52_72

private theorem pP52_64 :
    Dense.pack ((P.drop 64).take 8) 11443 25 5 2 vP52_72 = vP52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_64 : Dense.pack (P.drop 64) 11443 25 5 2 0 = vP52_64 :=
  Dense.suffix (start := 64) (count := 8) qP52_72 pP52_64

private noncomputable def vP52_56 : Nat :=
  sevenBlock! P 11443 25 5 2 56 8 vP52_64

private theorem pP52_56 :
    Dense.pack ((P.drop 56).take 8) 11443 25 5 2 vP52_64 = vP52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_56 : Dense.pack (P.drop 56) 11443 25 5 2 0 = vP52_56 :=
  Dense.suffix (start := 56) (count := 8) qP52_64 pP52_56

private noncomputable def vP52_48 : Nat :=
  sevenBlock! P 11443 25 5 2 48 8 vP52_56

private theorem pP52_48 :
    Dense.pack ((P.drop 48).take 8) 11443 25 5 2 vP52_56 = vP52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_48 : Dense.pack (P.drop 48) 11443 25 5 2 0 = vP52_48 :=
  Dense.suffix (start := 48) (count := 8) qP52_56 pP52_48

private noncomputable def vP52_40 : Nat :=
  sevenBlock! P 11443 25 5 2 40 8 vP52_48

private theorem pP52_40 :
    Dense.pack ((P.drop 40).take 8) 11443 25 5 2 vP52_48 = vP52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_40 : Dense.pack (P.drop 40) 11443 25 5 2 0 = vP52_40 :=
  Dense.suffix (start := 40) (count := 8) qP52_48 pP52_40

private noncomputable def vP52_32 : Nat :=
  sevenBlock! P 11443 25 5 2 32 8 vP52_40

private theorem pP52_32 :
    Dense.pack ((P.drop 32).take 8) 11443 25 5 2 vP52_40 = vP52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_32 : Dense.pack (P.drop 32) 11443 25 5 2 0 = vP52_32 :=
  Dense.suffix (start := 32) (count := 8) qP52_40 pP52_32

private noncomputable def vP52_24 : Nat :=
  sevenBlock! P 11443 25 5 2 24 8 vP52_32

private theorem pP52_24 :
    Dense.pack ((P.drop 24).take 8) 11443 25 5 2 vP52_32 = vP52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_24 : Dense.pack (P.drop 24) 11443 25 5 2 0 = vP52_24 :=
  Dense.suffix (start := 24) (count := 8) qP52_32 pP52_24

private noncomputable def vP52_16 : Nat :=
  sevenBlock! P 11443 25 5 2 16 8 vP52_24

private theorem pP52_16 :
    Dense.pack ((P.drop 16).take 8) 11443 25 5 2 vP52_24 = vP52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_16 : Dense.pack (P.drop 16) 11443 25 5 2 0 = vP52_16 :=
  Dense.suffix (start := 16) (count := 8) qP52_24 pP52_16

private noncomputable def vP52_8 : Nat :=
  sevenBlock! P 11443 25 5 2 8 8 vP52_16

private theorem pP52_8 :
    Dense.pack ((P.drop 8).take 8) 11443 25 5 2 vP52_16 = vP52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_8 : Dense.pack (P.drop 8) 11443 25 5 2 0 = vP52_8 :=
  Dense.suffix (start := 8) (count := 8) qP52_16 pP52_8

private noncomputable def result52 : Nat :=
  sevenBlock! P 11443 25 5 2 0 8 vP52_8

private theorem pP52_0 :
    Dense.pack (P.take 8) 11443 25 5 2 vP52_8 = result52 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_0 : Dense.pack P 11443 25 5 2 0 = result52 :=
  Dense.first (count := 8) qP52_8 pP52_0

private noncomputable def vQ52_176 : Nat :=
  sevenBlock! Q 11443 25 5 2 176 6 0

private theorem qQ52_176 : Dense.pack (Q.drop 176) 11443 25 5 2 0 = vQ52_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ52_168 : Nat :=
  sevenBlock! Q 11443 25 5 2 168 8 vQ52_176

private theorem pQ52_168 :
    Dense.pack ((Q.drop 168).take 8) 11443 25 5 2 vQ52_176 = vQ52_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_168 : Dense.pack (Q.drop 168) 11443 25 5 2 0 = vQ52_168 :=
  Dense.suffix (start := 168) (count := 8) qQ52_176 pQ52_168

private noncomputable def vQ52_160 : Nat :=
  sevenBlock! Q 11443 25 5 2 160 8 vQ52_168

private theorem pQ52_160 :
    Dense.pack ((Q.drop 160).take 8) 11443 25 5 2 vQ52_168 = vQ52_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_160 : Dense.pack (Q.drop 160) 11443 25 5 2 0 = vQ52_160 :=
  Dense.suffix (start := 160) (count := 8) qQ52_168 pQ52_160

private noncomputable def vQ52_152 : Nat :=
  sevenBlock! Q 11443 25 5 2 152 8 vQ52_160

private theorem pQ52_152 :
    Dense.pack ((Q.drop 152).take 8) 11443 25 5 2 vQ52_160 = vQ52_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_152 : Dense.pack (Q.drop 152) 11443 25 5 2 0 = vQ52_152 :=
  Dense.suffix (start := 152) (count := 8) qQ52_160 pQ52_152

private noncomputable def vQ52_144 : Nat :=
  sevenBlock! Q 11443 25 5 2 144 8 vQ52_152

private theorem pQ52_144 :
    Dense.pack ((Q.drop 144).take 8) 11443 25 5 2 vQ52_152 = vQ52_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_144 : Dense.pack (Q.drop 144) 11443 25 5 2 0 = vQ52_144 :=
  Dense.suffix (start := 144) (count := 8) qQ52_152 pQ52_144

private noncomputable def vQ52_136 : Nat :=
  sevenBlock! Q 11443 25 5 2 136 8 vQ52_144

private theorem pQ52_136 :
    Dense.pack ((Q.drop 136).take 8) 11443 25 5 2 vQ52_144 = vQ52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_136 : Dense.pack (Q.drop 136) 11443 25 5 2 0 = vQ52_136 :=
  Dense.suffix (start := 136) (count := 8) qQ52_144 pQ52_136

private noncomputable def vQ52_128 : Nat :=
  sevenBlock! Q 11443 25 5 2 128 8 vQ52_136

private theorem pQ52_128 :
    Dense.pack ((Q.drop 128).take 8) 11443 25 5 2 vQ52_136 = vQ52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_128 : Dense.pack (Q.drop 128) 11443 25 5 2 0 = vQ52_128 :=
  Dense.suffix (start := 128) (count := 8) qQ52_136 pQ52_128

private noncomputable def vQ52_120 : Nat :=
  sevenBlock! Q 11443 25 5 2 120 8 vQ52_128

private theorem pQ52_120 :
    Dense.pack ((Q.drop 120).take 8) 11443 25 5 2 vQ52_128 = vQ52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_120 : Dense.pack (Q.drop 120) 11443 25 5 2 0 = vQ52_120 :=
  Dense.suffix (start := 120) (count := 8) qQ52_128 pQ52_120

private noncomputable def vQ52_112 : Nat :=
  sevenBlock! Q 11443 25 5 2 112 8 vQ52_120

private theorem pQ52_112 :
    Dense.pack ((Q.drop 112).take 8) 11443 25 5 2 vQ52_120 = vQ52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_112 : Dense.pack (Q.drop 112) 11443 25 5 2 0 = vQ52_112 :=
  Dense.suffix (start := 112) (count := 8) qQ52_120 pQ52_112

private noncomputable def vQ52_104 : Nat :=
  sevenBlock! Q 11443 25 5 2 104 8 vQ52_112

private theorem pQ52_104 :
    Dense.pack ((Q.drop 104).take 8) 11443 25 5 2 vQ52_112 = vQ52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_104 : Dense.pack (Q.drop 104) 11443 25 5 2 0 = vQ52_104 :=
  Dense.suffix (start := 104) (count := 8) qQ52_112 pQ52_104

private noncomputable def vQ52_96 : Nat :=
  sevenBlock! Q 11443 25 5 2 96 8 vQ52_104

private theorem pQ52_96 :
    Dense.pack ((Q.drop 96).take 8) 11443 25 5 2 vQ52_104 = vQ52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_96 : Dense.pack (Q.drop 96) 11443 25 5 2 0 = vQ52_96 :=
  Dense.suffix (start := 96) (count := 8) qQ52_104 pQ52_96

private noncomputable def vQ52_88 : Nat :=
  sevenBlock! Q 11443 25 5 2 88 8 vQ52_96

private theorem pQ52_88 :
    Dense.pack ((Q.drop 88).take 8) 11443 25 5 2 vQ52_96 = vQ52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_88 : Dense.pack (Q.drop 88) 11443 25 5 2 0 = vQ52_88 :=
  Dense.suffix (start := 88) (count := 8) qQ52_96 pQ52_88

private noncomputable def vQ52_80 : Nat :=
  sevenBlock! Q 11443 25 5 2 80 8 vQ52_88

private theorem pQ52_80 :
    Dense.pack ((Q.drop 80).take 8) 11443 25 5 2 vQ52_88 = vQ52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_80 : Dense.pack (Q.drop 80) 11443 25 5 2 0 = vQ52_80 :=
  Dense.suffix (start := 80) (count := 8) qQ52_88 pQ52_80

private noncomputable def vQ52_72 : Nat :=
  sevenBlock! Q 11443 25 5 2 72 8 vQ52_80

private theorem pQ52_72 :
    Dense.pack ((Q.drop 72).take 8) 11443 25 5 2 vQ52_80 = vQ52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_72 : Dense.pack (Q.drop 72) 11443 25 5 2 0 = vQ52_72 :=
  Dense.suffix (start := 72) (count := 8) qQ52_80 pQ52_72

private noncomputable def vQ52_64 : Nat :=
  sevenBlock! Q 11443 25 5 2 64 8 vQ52_72

private theorem pQ52_64 :
    Dense.pack ((Q.drop 64).take 8) 11443 25 5 2 vQ52_72 = vQ52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_64 : Dense.pack (Q.drop 64) 11443 25 5 2 0 = vQ52_64 :=
  Dense.suffix (start := 64) (count := 8) qQ52_72 pQ52_64

private noncomputable def vQ52_56 : Nat :=
  sevenBlock! Q 11443 25 5 2 56 8 vQ52_64

private theorem pQ52_56 :
    Dense.pack ((Q.drop 56).take 8) 11443 25 5 2 vQ52_64 = vQ52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_56 : Dense.pack (Q.drop 56) 11443 25 5 2 0 = vQ52_56 :=
  Dense.suffix (start := 56) (count := 8) qQ52_64 pQ52_56

private noncomputable def vQ52_48 : Nat :=
  sevenBlock! Q 11443 25 5 2 48 8 vQ52_56

private theorem pQ52_48 :
    Dense.pack ((Q.drop 48).take 8) 11443 25 5 2 vQ52_56 = vQ52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_48 : Dense.pack (Q.drop 48) 11443 25 5 2 0 = vQ52_48 :=
  Dense.suffix (start := 48) (count := 8) qQ52_56 pQ52_48

private noncomputable def vQ52_40 : Nat :=
  sevenBlock! Q 11443 25 5 2 40 8 vQ52_48

private theorem pQ52_40 :
    Dense.pack ((Q.drop 40).take 8) 11443 25 5 2 vQ52_48 = vQ52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_40 : Dense.pack (Q.drop 40) 11443 25 5 2 0 = vQ52_40 :=
  Dense.suffix (start := 40) (count := 8) qQ52_48 pQ52_40

private noncomputable def vQ52_32 : Nat :=
  sevenBlock! Q 11443 25 5 2 32 8 vQ52_40

private theorem pQ52_32 :
    Dense.pack ((Q.drop 32).take 8) 11443 25 5 2 vQ52_40 = vQ52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_32 : Dense.pack (Q.drop 32) 11443 25 5 2 0 = vQ52_32 :=
  Dense.suffix (start := 32) (count := 8) qQ52_40 pQ52_32

private noncomputable def vQ52_24 : Nat :=
  sevenBlock! Q 11443 25 5 2 24 8 vQ52_32

private theorem pQ52_24 :
    Dense.pack ((Q.drop 24).take 8) 11443 25 5 2 vQ52_32 = vQ52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_24 : Dense.pack (Q.drop 24) 11443 25 5 2 0 = vQ52_24 :=
  Dense.suffix (start := 24) (count := 8) qQ52_32 pQ52_24

private noncomputable def vQ52_16 : Nat :=
  sevenBlock! Q 11443 25 5 2 16 8 vQ52_24

private theorem pQ52_16 :
    Dense.pack ((Q.drop 16).take 8) 11443 25 5 2 vQ52_24 = vQ52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_16 : Dense.pack (Q.drop 16) 11443 25 5 2 0 = vQ52_16 :=
  Dense.suffix (start := 16) (count := 8) qQ52_24 pQ52_16

private noncomputable def vQ52_8 : Nat :=
  sevenBlock! Q 11443 25 5 2 8 8 vQ52_16

private theorem pQ52_8 :
    Dense.pack ((Q.drop 8).take 8) 11443 25 5 2 vQ52_16 = vQ52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_8 : Dense.pack (Q.drop 8) 11443 25 5 2 0 = vQ52_8 :=
  Dense.suffix (start := 8) (count := 8) qQ52_16 pQ52_8

private theorem pQ52_0 :
    Dense.pack (Q.take 8) 11443 25 5 2 vQ52_8 = result52 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_0 : Dense.pack Q 11443 25 5 2 0 = result52 :=
  Dense.first (count := 8) qQ52_8 pQ52_0

private theorem check52 : Dense.widePack P 11443 25 5 2 0 = Dense.widePack Q 11443 25 5 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP52_0,qQ52_0]

theorem rowB5 : Signed.testRow P Q 11443 m axis 5 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 3 := ht
  interval_cases t
  · exact Or.inr check50
  · exact Or.inr check51
  · exact Or.inr check52

private noncomputable def vP60_180 : Nat :=
  sevenBlock! P 11443 11 6 0 180 2 0

private theorem qP60_180 : Dense.pack (P.drop 180) 11443 11 6 0 0 = vP60_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP60_168 : Nat :=
  sevenBlock! P 11443 11 6 0 168 12 vP60_180

private theorem pP60_168 :
    Dense.pack ((P.drop 168).take 12) 11443 11 6 0 vP60_180 = vP60_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_168 : Dense.pack (P.drop 168) 11443 11 6 0 0 = vP60_168 :=
  Dense.suffix (start := 168) (count := 12) qP60_180 pP60_168

private noncomputable def vP60_156 : Nat :=
  sevenBlock! P 11443 11 6 0 156 12 vP60_168

private theorem pP60_156 :
    Dense.pack ((P.drop 156).take 12) 11443 11 6 0 vP60_168 = vP60_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_156 : Dense.pack (P.drop 156) 11443 11 6 0 0 = vP60_156 :=
  Dense.suffix (start := 156) (count := 12) qP60_168 pP60_156

private noncomputable def vP60_144 : Nat :=
  sevenBlock! P 11443 11 6 0 144 12 vP60_156

private theorem pP60_144 :
    Dense.pack ((P.drop 144).take 12) 11443 11 6 0 vP60_156 = vP60_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_144 : Dense.pack (P.drop 144) 11443 11 6 0 0 = vP60_144 :=
  Dense.suffix (start := 144) (count := 12) qP60_156 pP60_144

private noncomputable def vP60_132 : Nat :=
  sevenBlock! P 11443 11 6 0 132 12 vP60_144

private theorem pP60_132 :
    Dense.pack ((P.drop 132).take 12) 11443 11 6 0 vP60_144 = vP60_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_132 : Dense.pack (P.drop 132) 11443 11 6 0 0 = vP60_132 :=
  Dense.suffix (start := 132) (count := 12) qP60_144 pP60_132

private noncomputable def vP60_120 : Nat :=
  sevenBlock! P 11443 11 6 0 120 12 vP60_132

private theorem pP60_120 :
    Dense.pack ((P.drop 120).take 12) 11443 11 6 0 vP60_132 = vP60_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_120 : Dense.pack (P.drop 120) 11443 11 6 0 0 = vP60_120 :=
  Dense.suffix (start := 120) (count := 12) qP60_132 pP60_120

private noncomputable def vP60_108 : Nat :=
  sevenBlock! P 11443 11 6 0 108 12 vP60_120

private theorem pP60_108 :
    Dense.pack ((P.drop 108).take 12) 11443 11 6 0 vP60_120 = vP60_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_108 : Dense.pack (P.drop 108) 11443 11 6 0 0 = vP60_108 :=
  Dense.suffix (start := 108) (count := 12) qP60_120 pP60_108

private noncomputable def vP60_96 : Nat :=
  sevenBlock! P 11443 11 6 0 96 12 vP60_108

private theorem pP60_96 :
    Dense.pack ((P.drop 96).take 12) 11443 11 6 0 vP60_108 = vP60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_96 : Dense.pack (P.drop 96) 11443 11 6 0 0 = vP60_96 :=
  Dense.suffix (start := 96) (count := 12) qP60_108 pP60_96

private noncomputable def vP60_84 : Nat :=
  sevenBlock! P 11443 11 6 0 84 12 vP60_96

private theorem pP60_84 :
    Dense.pack ((P.drop 84).take 12) 11443 11 6 0 vP60_96 = vP60_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_84 : Dense.pack (P.drop 84) 11443 11 6 0 0 = vP60_84 :=
  Dense.suffix (start := 84) (count := 12) qP60_96 pP60_84

private noncomputable def vP60_72 : Nat :=
  sevenBlock! P 11443 11 6 0 72 12 vP60_84

private theorem pP60_72 :
    Dense.pack ((P.drop 72).take 12) 11443 11 6 0 vP60_84 = vP60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_72 : Dense.pack (P.drop 72) 11443 11 6 0 0 = vP60_72 :=
  Dense.suffix (start := 72) (count := 12) qP60_84 pP60_72

private noncomputable def vP60_60 : Nat :=
  sevenBlock! P 11443 11 6 0 60 12 vP60_72

private theorem pP60_60 :
    Dense.pack ((P.drop 60).take 12) 11443 11 6 0 vP60_72 = vP60_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_60 : Dense.pack (P.drop 60) 11443 11 6 0 0 = vP60_60 :=
  Dense.suffix (start := 60) (count := 12) qP60_72 pP60_60

private noncomputable def vP60_48 : Nat :=
  sevenBlock! P 11443 11 6 0 48 12 vP60_60

private theorem pP60_48 :
    Dense.pack ((P.drop 48).take 12) 11443 11 6 0 vP60_60 = vP60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_48 : Dense.pack (P.drop 48) 11443 11 6 0 0 = vP60_48 :=
  Dense.suffix (start := 48) (count := 12) qP60_60 pP60_48

private noncomputable def vP60_36 : Nat :=
  sevenBlock! P 11443 11 6 0 36 12 vP60_48

private theorem pP60_36 :
    Dense.pack ((P.drop 36).take 12) 11443 11 6 0 vP60_48 = vP60_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_36 : Dense.pack (P.drop 36) 11443 11 6 0 0 = vP60_36 :=
  Dense.suffix (start := 36) (count := 12) qP60_48 pP60_36

private noncomputable def vP60_24 : Nat :=
  sevenBlock! P 11443 11 6 0 24 12 vP60_36

private theorem pP60_24 :
    Dense.pack ((P.drop 24).take 12) 11443 11 6 0 vP60_36 = vP60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_24 : Dense.pack (P.drop 24) 11443 11 6 0 0 = vP60_24 :=
  Dense.suffix (start := 24) (count := 12) qP60_36 pP60_24

private noncomputable def vP60_12 : Nat :=
  sevenBlock! P 11443 11 6 0 12 12 vP60_24

private theorem pP60_12 :
    Dense.pack ((P.drop 12).take 12) 11443 11 6 0 vP60_24 = vP60_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_12 : Dense.pack (P.drop 12) 11443 11 6 0 0 = vP60_12 :=
  Dense.suffix (start := 12) (count := 12) qP60_24 pP60_12

private noncomputable def result60 : Nat :=
  sevenBlock! P 11443 11 6 0 0 12 vP60_12

private theorem pP60_0 :
    Dense.pack (P.take 12) 11443 11 6 0 vP60_12 = result60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_0 : Dense.pack P 11443 11 6 0 0 = result60 :=
  Dense.first (count := 12) qP60_12 pP60_0

private noncomputable def vQ60_180 : Nat :=
  sevenBlock! Q 11443 11 6 0 180 2 0

private theorem qQ60_180 : Dense.pack (Q.drop 180) 11443 11 6 0 0 = vQ60_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ60_168 : Nat :=
  sevenBlock! Q 11443 11 6 0 168 12 vQ60_180

private theorem pQ60_168 :
    Dense.pack ((Q.drop 168).take 12) 11443 11 6 0 vQ60_180 = vQ60_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_168 : Dense.pack (Q.drop 168) 11443 11 6 0 0 = vQ60_168 :=
  Dense.suffix (start := 168) (count := 12) qQ60_180 pQ60_168

private noncomputable def vQ60_156 : Nat :=
  sevenBlock! Q 11443 11 6 0 156 12 vQ60_168

private theorem pQ60_156 :
    Dense.pack ((Q.drop 156).take 12) 11443 11 6 0 vQ60_168 = vQ60_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_156 : Dense.pack (Q.drop 156) 11443 11 6 0 0 = vQ60_156 :=
  Dense.suffix (start := 156) (count := 12) qQ60_168 pQ60_156

private noncomputable def vQ60_144 : Nat :=
  sevenBlock! Q 11443 11 6 0 144 12 vQ60_156

private theorem pQ60_144 :
    Dense.pack ((Q.drop 144).take 12) 11443 11 6 0 vQ60_156 = vQ60_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_144 : Dense.pack (Q.drop 144) 11443 11 6 0 0 = vQ60_144 :=
  Dense.suffix (start := 144) (count := 12) qQ60_156 pQ60_144

private noncomputable def vQ60_132 : Nat :=
  sevenBlock! Q 11443 11 6 0 132 12 vQ60_144

private theorem pQ60_132 :
    Dense.pack ((Q.drop 132).take 12) 11443 11 6 0 vQ60_144 = vQ60_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_132 : Dense.pack (Q.drop 132) 11443 11 6 0 0 = vQ60_132 :=
  Dense.suffix (start := 132) (count := 12) qQ60_144 pQ60_132

private noncomputable def vQ60_120 : Nat :=
  sevenBlock! Q 11443 11 6 0 120 12 vQ60_132

private theorem pQ60_120 :
    Dense.pack ((Q.drop 120).take 12) 11443 11 6 0 vQ60_132 = vQ60_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_120 : Dense.pack (Q.drop 120) 11443 11 6 0 0 = vQ60_120 :=
  Dense.suffix (start := 120) (count := 12) qQ60_132 pQ60_120

private noncomputable def vQ60_108 : Nat :=
  sevenBlock! Q 11443 11 6 0 108 12 vQ60_120

private theorem pQ60_108 :
    Dense.pack ((Q.drop 108).take 12) 11443 11 6 0 vQ60_120 = vQ60_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_108 : Dense.pack (Q.drop 108) 11443 11 6 0 0 = vQ60_108 :=
  Dense.suffix (start := 108) (count := 12) qQ60_120 pQ60_108

private noncomputable def vQ60_96 : Nat :=
  sevenBlock! Q 11443 11 6 0 96 12 vQ60_108

private theorem pQ60_96 :
    Dense.pack ((Q.drop 96).take 12) 11443 11 6 0 vQ60_108 = vQ60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_96 : Dense.pack (Q.drop 96) 11443 11 6 0 0 = vQ60_96 :=
  Dense.suffix (start := 96) (count := 12) qQ60_108 pQ60_96

private noncomputable def vQ60_84 : Nat :=
  sevenBlock! Q 11443 11 6 0 84 12 vQ60_96

private theorem pQ60_84 :
    Dense.pack ((Q.drop 84).take 12) 11443 11 6 0 vQ60_96 = vQ60_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_84 : Dense.pack (Q.drop 84) 11443 11 6 0 0 = vQ60_84 :=
  Dense.suffix (start := 84) (count := 12) qQ60_96 pQ60_84

private noncomputable def vQ60_72 : Nat :=
  sevenBlock! Q 11443 11 6 0 72 12 vQ60_84

private theorem pQ60_72 :
    Dense.pack ((Q.drop 72).take 12) 11443 11 6 0 vQ60_84 = vQ60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_72 : Dense.pack (Q.drop 72) 11443 11 6 0 0 = vQ60_72 :=
  Dense.suffix (start := 72) (count := 12) qQ60_84 pQ60_72

private noncomputable def vQ60_60 : Nat :=
  sevenBlock! Q 11443 11 6 0 60 12 vQ60_72

private theorem pQ60_60 :
    Dense.pack ((Q.drop 60).take 12) 11443 11 6 0 vQ60_72 = vQ60_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_60 : Dense.pack (Q.drop 60) 11443 11 6 0 0 = vQ60_60 :=
  Dense.suffix (start := 60) (count := 12) qQ60_72 pQ60_60

private noncomputable def vQ60_48 : Nat :=
  sevenBlock! Q 11443 11 6 0 48 12 vQ60_60

private theorem pQ60_48 :
    Dense.pack ((Q.drop 48).take 12) 11443 11 6 0 vQ60_60 = vQ60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_48 : Dense.pack (Q.drop 48) 11443 11 6 0 0 = vQ60_48 :=
  Dense.suffix (start := 48) (count := 12) qQ60_60 pQ60_48

private noncomputable def vQ60_36 : Nat :=
  sevenBlock! Q 11443 11 6 0 36 12 vQ60_48

private theorem pQ60_36 :
    Dense.pack ((Q.drop 36).take 12) 11443 11 6 0 vQ60_48 = vQ60_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_36 : Dense.pack (Q.drop 36) 11443 11 6 0 0 = vQ60_36 :=
  Dense.suffix (start := 36) (count := 12) qQ60_48 pQ60_36

private noncomputable def vQ60_24 : Nat :=
  sevenBlock! Q 11443 11 6 0 24 12 vQ60_36

private theorem pQ60_24 :
    Dense.pack ((Q.drop 24).take 12) 11443 11 6 0 vQ60_36 = vQ60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_24 : Dense.pack (Q.drop 24) 11443 11 6 0 0 = vQ60_24 :=
  Dense.suffix (start := 24) (count := 12) qQ60_36 pQ60_24

private noncomputable def vQ60_12 : Nat :=
  sevenBlock! Q 11443 11 6 0 12 12 vQ60_24

private theorem pQ60_12 :
    Dense.pack ((Q.drop 12).take 12) 11443 11 6 0 vQ60_24 = vQ60_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_12 : Dense.pack (Q.drop 12) 11443 11 6 0 0 = vQ60_12 :=
  Dense.suffix (start := 12) (count := 12) qQ60_24 pQ60_12

private theorem pQ60_0 :
    Dense.pack (Q.take 12) 11443 11 6 0 vQ60_12 = result60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_0 : Dense.pack Q 11443 11 6 0 0 = result60 :=
  Dense.first (count := 12) qQ60_12 pQ60_0

private theorem check60 : Dense.widePack P 11443 11 6 0 0 = Dense.widePack Q 11443 11 6 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP60_0,qQ60_0]

private noncomputable def vP61_180 : Nat :=
  sevenBlock! P 11443 13 6 1 180 2 0

private theorem qP61_180 : Dense.pack (P.drop 180) 11443 13 6 1 0 = vP61_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP61_168 : Nat :=
  sevenBlock! P 11443 13 6 1 168 12 vP61_180

private theorem pP61_168 :
    Dense.pack ((P.drop 168).take 12) 11443 13 6 1 vP61_180 = vP61_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_168 : Dense.pack (P.drop 168) 11443 13 6 1 0 = vP61_168 :=
  Dense.suffix (start := 168) (count := 12) qP61_180 pP61_168

private noncomputable def vP61_156 : Nat :=
  sevenBlock! P 11443 13 6 1 156 12 vP61_168

private theorem pP61_156 :
    Dense.pack ((P.drop 156).take 12) 11443 13 6 1 vP61_168 = vP61_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_156 : Dense.pack (P.drop 156) 11443 13 6 1 0 = vP61_156 :=
  Dense.suffix (start := 156) (count := 12) qP61_168 pP61_156

private noncomputable def vP61_144 : Nat :=
  sevenBlock! P 11443 13 6 1 144 12 vP61_156

private theorem pP61_144 :
    Dense.pack ((P.drop 144).take 12) 11443 13 6 1 vP61_156 = vP61_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_144 : Dense.pack (P.drop 144) 11443 13 6 1 0 = vP61_144 :=
  Dense.suffix (start := 144) (count := 12) qP61_156 pP61_144

private noncomputable def vP61_132 : Nat :=
  sevenBlock! P 11443 13 6 1 132 12 vP61_144

private theorem pP61_132 :
    Dense.pack ((P.drop 132).take 12) 11443 13 6 1 vP61_144 = vP61_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_132 : Dense.pack (P.drop 132) 11443 13 6 1 0 = vP61_132 :=
  Dense.suffix (start := 132) (count := 12) qP61_144 pP61_132

private noncomputable def vP61_120 : Nat :=
  sevenBlock! P 11443 13 6 1 120 12 vP61_132

private theorem pP61_120 :
    Dense.pack ((P.drop 120).take 12) 11443 13 6 1 vP61_132 = vP61_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_120 : Dense.pack (P.drop 120) 11443 13 6 1 0 = vP61_120 :=
  Dense.suffix (start := 120) (count := 12) qP61_132 pP61_120

private noncomputable def vP61_108 : Nat :=
  sevenBlock! P 11443 13 6 1 108 12 vP61_120

private theorem pP61_108 :
    Dense.pack ((P.drop 108).take 12) 11443 13 6 1 vP61_120 = vP61_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_108 : Dense.pack (P.drop 108) 11443 13 6 1 0 = vP61_108 :=
  Dense.suffix (start := 108) (count := 12) qP61_120 pP61_108

private noncomputable def vP61_96 : Nat :=
  sevenBlock! P 11443 13 6 1 96 12 vP61_108

private theorem pP61_96 :
    Dense.pack ((P.drop 96).take 12) 11443 13 6 1 vP61_108 = vP61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_96 : Dense.pack (P.drop 96) 11443 13 6 1 0 = vP61_96 :=
  Dense.suffix (start := 96) (count := 12) qP61_108 pP61_96

private noncomputable def vP61_84 : Nat :=
  sevenBlock! P 11443 13 6 1 84 12 vP61_96

private theorem pP61_84 :
    Dense.pack ((P.drop 84).take 12) 11443 13 6 1 vP61_96 = vP61_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_84 : Dense.pack (P.drop 84) 11443 13 6 1 0 = vP61_84 :=
  Dense.suffix (start := 84) (count := 12) qP61_96 pP61_84

private noncomputable def vP61_72 : Nat :=
  sevenBlock! P 11443 13 6 1 72 12 vP61_84

private theorem pP61_72 :
    Dense.pack ((P.drop 72).take 12) 11443 13 6 1 vP61_84 = vP61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_72 : Dense.pack (P.drop 72) 11443 13 6 1 0 = vP61_72 :=
  Dense.suffix (start := 72) (count := 12) qP61_84 pP61_72

private noncomputable def vP61_60 : Nat :=
  sevenBlock! P 11443 13 6 1 60 12 vP61_72

private theorem pP61_60 :
    Dense.pack ((P.drop 60).take 12) 11443 13 6 1 vP61_72 = vP61_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_60 : Dense.pack (P.drop 60) 11443 13 6 1 0 = vP61_60 :=
  Dense.suffix (start := 60) (count := 12) qP61_72 pP61_60

private noncomputable def vP61_48 : Nat :=
  sevenBlock! P 11443 13 6 1 48 12 vP61_60

private theorem pP61_48 :
    Dense.pack ((P.drop 48).take 12) 11443 13 6 1 vP61_60 = vP61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_48 : Dense.pack (P.drop 48) 11443 13 6 1 0 = vP61_48 :=
  Dense.suffix (start := 48) (count := 12) qP61_60 pP61_48

private noncomputable def vP61_36 : Nat :=
  sevenBlock! P 11443 13 6 1 36 12 vP61_48

private theorem pP61_36 :
    Dense.pack ((P.drop 36).take 12) 11443 13 6 1 vP61_48 = vP61_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_36 : Dense.pack (P.drop 36) 11443 13 6 1 0 = vP61_36 :=
  Dense.suffix (start := 36) (count := 12) qP61_48 pP61_36

private noncomputable def vP61_24 : Nat :=
  sevenBlock! P 11443 13 6 1 24 12 vP61_36

private theorem pP61_24 :
    Dense.pack ((P.drop 24).take 12) 11443 13 6 1 vP61_36 = vP61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_24 : Dense.pack (P.drop 24) 11443 13 6 1 0 = vP61_24 :=
  Dense.suffix (start := 24) (count := 12) qP61_36 pP61_24

private noncomputable def vP61_12 : Nat :=
  sevenBlock! P 11443 13 6 1 12 12 vP61_24

private theorem pP61_12 :
    Dense.pack ((P.drop 12).take 12) 11443 13 6 1 vP61_24 = vP61_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_12 : Dense.pack (P.drop 12) 11443 13 6 1 0 = vP61_12 :=
  Dense.suffix (start := 12) (count := 12) qP61_24 pP61_12

private noncomputable def result61 : Nat :=
  sevenBlock! P 11443 13 6 1 0 12 vP61_12

private theorem pP61_0 :
    Dense.pack (P.take 12) 11443 13 6 1 vP61_12 = result61 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_0 : Dense.pack P 11443 13 6 1 0 = result61 :=
  Dense.first (count := 12) qP61_12 pP61_0

private noncomputable def vQ61_180 : Nat :=
  sevenBlock! Q 11443 13 6 1 180 2 0

private theorem qQ61_180 : Dense.pack (Q.drop 180) 11443 13 6 1 0 = vQ61_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ61_168 : Nat :=
  sevenBlock! Q 11443 13 6 1 168 12 vQ61_180

private theorem pQ61_168 :
    Dense.pack ((Q.drop 168).take 12) 11443 13 6 1 vQ61_180 = vQ61_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_168 : Dense.pack (Q.drop 168) 11443 13 6 1 0 = vQ61_168 :=
  Dense.suffix (start := 168) (count := 12) qQ61_180 pQ61_168

private noncomputable def vQ61_156 : Nat :=
  sevenBlock! Q 11443 13 6 1 156 12 vQ61_168

private theorem pQ61_156 :
    Dense.pack ((Q.drop 156).take 12) 11443 13 6 1 vQ61_168 = vQ61_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_156 : Dense.pack (Q.drop 156) 11443 13 6 1 0 = vQ61_156 :=
  Dense.suffix (start := 156) (count := 12) qQ61_168 pQ61_156

private noncomputable def vQ61_144 : Nat :=
  sevenBlock! Q 11443 13 6 1 144 12 vQ61_156

private theorem pQ61_144 :
    Dense.pack ((Q.drop 144).take 12) 11443 13 6 1 vQ61_156 = vQ61_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_144 : Dense.pack (Q.drop 144) 11443 13 6 1 0 = vQ61_144 :=
  Dense.suffix (start := 144) (count := 12) qQ61_156 pQ61_144

private noncomputable def vQ61_132 : Nat :=
  sevenBlock! Q 11443 13 6 1 132 12 vQ61_144

private theorem pQ61_132 :
    Dense.pack ((Q.drop 132).take 12) 11443 13 6 1 vQ61_144 = vQ61_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_132 : Dense.pack (Q.drop 132) 11443 13 6 1 0 = vQ61_132 :=
  Dense.suffix (start := 132) (count := 12) qQ61_144 pQ61_132

private noncomputable def vQ61_120 : Nat :=
  sevenBlock! Q 11443 13 6 1 120 12 vQ61_132

private theorem pQ61_120 :
    Dense.pack ((Q.drop 120).take 12) 11443 13 6 1 vQ61_132 = vQ61_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_120 : Dense.pack (Q.drop 120) 11443 13 6 1 0 = vQ61_120 :=
  Dense.suffix (start := 120) (count := 12) qQ61_132 pQ61_120

private noncomputable def vQ61_108 : Nat :=
  sevenBlock! Q 11443 13 6 1 108 12 vQ61_120

private theorem pQ61_108 :
    Dense.pack ((Q.drop 108).take 12) 11443 13 6 1 vQ61_120 = vQ61_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_108 : Dense.pack (Q.drop 108) 11443 13 6 1 0 = vQ61_108 :=
  Dense.suffix (start := 108) (count := 12) qQ61_120 pQ61_108

private noncomputable def vQ61_96 : Nat :=
  sevenBlock! Q 11443 13 6 1 96 12 vQ61_108

private theorem pQ61_96 :
    Dense.pack ((Q.drop 96).take 12) 11443 13 6 1 vQ61_108 = vQ61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_96 : Dense.pack (Q.drop 96) 11443 13 6 1 0 = vQ61_96 :=
  Dense.suffix (start := 96) (count := 12) qQ61_108 pQ61_96

private noncomputable def vQ61_84 : Nat :=
  sevenBlock! Q 11443 13 6 1 84 12 vQ61_96

private theorem pQ61_84 :
    Dense.pack ((Q.drop 84).take 12) 11443 13 6 1 vQ61_96 = vQ61_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_84 : Dense.pack (Q.drop 84) 11443 13 6 1 0 = vQ61_84 :=
  Dense.suffix (start := 84) (count := 12) qQ61_96 pQ61_84

private noncomputable def vQ61_72 : Nat :=
  sevenBlock! Q 11443 13 6 1 72 12 vQ61_84

private theorem pQ61_72 :
    Dense.pack ((Q.drop 72).take 12) 11443 13 6 1 vQ61_84 = vQ61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_72 : Dense.pack (Q.drop 72) 11443 13 6 1 0 = vQ61_72 :=
  Dense.suffix (start := 72) (count := 12) qQ61_84 pQ61_72

private noncomputable def vQ61_60 : Nat :=
  sevenBlock! Q 11443 13 6 1 60 12 vQ61_72

private theorem pQ61_60 :
    Dense.pack ((Q.drop 60).take 12) 11443 13 6 1 vQ61_72 = vQ61_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_60 : Dense.pack (Q.drop 60) 11443 13 6 1 0 = vQ61_60 :=
  Dense.suffix (start := 60) (count := 12) qQ61_72 pQ61_60

private noncomputable def vQ61_48 : Nat :=
  sevenBlock! Q 11443 13 6 1 48 12 vQ61_60

private theorem pQ61_48 :
    Dense.pack ((Q.drop 48).take 12) 11443 13 6 1 vQ61_60 = vQ61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_48 : Dense.pack (Q.drop 48) 11443 13 6 1 0 = vQ61_48 :=
  Dense.suffix (start := 48) (count := 12) qQ61_60 pQ61_48

private noncomputable def vQ61_36 : Nat :=
  sevenBlock! Q 11443 13 6 1 36 12 vQ61_48

private theorem pQ61_36 :
    Dense.pack ((Q.drop 36).take 12) 11443 13 6 1 vQ61_48 = vQ61_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_36 : Dense.pack (Q.drop 36) 11443 13 6 1 0 = vQ61_36 :=
  Dense.suffix (start := 36) (count := 12) qQ61_48 pQ61_36

private noncomputable def vQ61_24 : Nat :=
  sevenBlock! Q 11443 13 6 1 24 12 vQ61_36

private theorem pQ61_24 :
    Dense.pack ((Q.drop 24).take 12) 11443 13 6 1 vQ61_36 = vQ61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_24 : Dense.pack (Q.drop 24) 11443 13 6 1 0 = vQ61_24 :=
  Dense.suffix (start := 24) (count := 12) qQ61_36 pQ61_24

private noncomputable def vQ61_12 : Nat :=
  sevenBlock! Q 11443 13 6 1 12 12 vQ61_24

private theorem pQ61_12 :
    Dense.pack ((Q.drop 12).take 12) 11443 13 6 1 vQ61_24 = vQ61_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_12 : Dense.pack (Q.drop 12) 11443 13 6 1 0 = vQ61_12 :=
  Dense.suffix (start := 12) (count := 12) qQ61_24 pQ61_12

private theorem pQ61_0 :
    Dense.pack (Q.take 12) 11443 13 6 1 vQ61_12 = result61 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_0 : Dense.pack Q 11443 13 6 1 0 = result61 :=
  Dense.first (count := 12) qQ61_12 pQ61_0

private theorem check61 : Dense.widePack P 11443 13 6 1 0 = Dense.widePack Q 11443 13 6 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP61_0,qQ61_0]

theorem rowB6 : Signed.testRow P Q 11443 m axis 6 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 2 := ht
  interval_cases t
  · exact Or.inr check60
  · exact Or.inr check61

private noncomputable def vP70_180 : Nat :=
  sevenBlock! P 11443 4 7 0 180 2 0

private theorem qP70_180 : Dense.pack (P.drop 180) 11443 4 7 0 0 = vP70_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP70_168 : Nat :=
  sevenBlock! P 11443 4 7 0 168 12 vP70_180

private theorem pP70_168 :
    Dense.pack ((P.drop 168).take 12) 11443 4 7 0 vP70_180 = vP70_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_168 : Dense.pack (P.drop 168) 11443 4 7 0 0 = vP70_168 :=
  Dense.suffix (start := 168) (count := 12) qP70_180 pP70_168

private noncomputable def vP70_156 : Nat :=
  sevenBlock! P 11443 4 7 0 156 12 vP70_168

private theorem pP70_156 :
    Dense.pack ((P.drop 156).take 12) 11443 4 7 0 vP70_168 = vP70_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_156 : Dense.pack (P.drop 156) 11443 4 7 0 0 = vP70_156 :=
  Dense.suffix (start := 156) (count := 12) qP70_168 pP70_156

private noncomputable def vP70_144 : Nat :=
  sevenBlock! P 11443 4 7 0 144 12 vP70_156

private theorem pP70_144 :
    Dense.pack ((P.drop 144).take 12) 11443 4 7 0 vP70_156 = vP70_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_144 : Dense.pack (P.drop 144) 11443 4 7 0 0 = vP70_144 :=
  Dense.suffix (start := 144) (count := 12) qP70_156 pP70_144

private noncomputable def vP70_132 : Nat :=
  sevenBlock! P 11443 4 7 0 132 12 vP70_144

private theorem pP70_132 :
    Dense.pack ((P.drop 132).take 12) 11443 4 7 0 vP70_144 = vP70_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_132 : Dense.pack (P.drop 132) 11443 4 7 0 0 = vP70_132 :=
  Dense.suffix (start := 132) (count := 12) qP70_144 pP70_132

private noncomputable def vP70_120 : Nat :=
  sevenBlock! P 11443 4 7 0 120 12 vP70_132

private theorem pP70_120 :
    Dense.pack ((P.drop 120).take 12) 11443 4 7 0 vP70_132 = vP70_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_120 : Dense.pack (P.drop 120) 11443 4 7 0 0 = vP70_120 :=
  Dense.suffix (start := 120) (count := 12) qP70_132 pP70_120

private noncomputable def vP70_108 : Nat :=
  sevenBlock! P 11443 4 7 0 108 12 vP70_120

private theorem pP70_108 :
    Dense.pack ((P.drop 108).take 12) 11443 4 7 0 vP70_120 = vP70_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_108 : Dense.pack (P.drop 108) 11443 4 7 0 0 = vP70_108 :=
  Dense.suffix (start := 108) (count := 12) qP70_120 pP70_108

private noncomputable def vP70_96 : Nat :=
  sevenBlock! P 11443 4 7 0 96 12 vP70_108

private theorem pP70_96 :
    Dense.pack ((P.drop 96).take 12) 11443 4 7 0 vP70_108 = vP70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_96 : Dense.pack (P.drop 96) 11443 4 7 0 0 = vP70_96 :=
  Dense.suffix (start := 96) (count := 12) qP70_108 pP70_96

private noncomputable def vP70_84 : Nat :=
  sevenBlock! P 11443 4 7 0 84 12 vP70_96

private theorem pP70_84 :
    Dense.pack ((P.drop 84).take 12) 11443 4 7 0 vP70_96 = vP70_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_84 : Dense.pack (P.drop 84) 11443 4 7 0 0 = vP70_84 :=
  Dense.suffix (start := 84) (count := 12) qP70_96 pP70_84

private noncomputable def vP70_72 : Nat :=
  sevenBlock! P 11443 4 7 0 72 12 vP70_84

private theorem pP70_72 :
    Dense.pack ((P.drop 72).take 12) 11443 4 7 0 vP70_84 = vP70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_72 : Dense.pack (P.drop 72) 11443 4 7 0 0 = vP70_72 :=
  Dense.suffix (start := 72) (count := 12) qP70_84 pP70_72

private noncomputable def vP70_60 : Nat :=
  sevenBlock! P 11443 4 7 0 60 12 vP70_72

private theorem pP70_60 :
    Dense.pack ((P.drop 60).take 12) 11443 4 7 0 vP70_72 = vP70_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_60 : Dense.pack (P.drop 60) 11443 4 7 0 0 = vP70_60 :=
  Dense.suffix (start := 60) (count := 12) qP70_72 pP70_60

private noncomputable def vP70_48 : Nat :=
  sevenBlock! P 11443 4 7 0 48 12 vP70_60

private theorem pP70_48 :
    Dense.pack ((P.drop 48).take 12) 11443 4 7 0 vP70_60 = vP70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_48 : Dense.pack (P.drop 48) 11443 4 7 0 0 = vP70_48 :=
  Dense.suffix (start := 48) (count := 12) qP70_60 pP70_48

private noncomputable def vP70_36 : Nat :=
  sevenBlock! P 11443 4 7 0 36 12 vP70_48

private theorem pP70_36 :
    Dense.pack ((P.drop 36).take 12) 11443 4 7 0 vP70_48 = vP70_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_36 : Dense.pack (P.drop 36) 11443 4 7 0 0 = vP70_36 :=
  Dense.suffix (start := 36) (count := 12) qP70_48 pP70_36

private noncomputable def vP70_24 : Nat :=
  sevenBlock! P 11443 4 7 0 24 12 vP70_36

private theorem pP70_24 :
    Dense.pack ((P.drop 24).take 12) 11443 4 7 0 vP70_36 = vP70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_24 : Dense.pack (P.drop 24) 11443 4 7 0 0 = vP70_24 :=
  Dense.suffix (start := 24) (count := 12) qP70_36 pP70_24

private noncomputable def vP70_12 : Nat :=
  sevenBlock! P 11443 4 7 0 12 12 vP70_24

private theorem pP70_12 :
    Dense.pack ((P.drop 12).take 12) 11443 4 7 0 vP70_24 = vP70_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_12 : Dense.pack (P.drop 12) 11443 4 7 0 0 = vP70_12 :=
  Dense.suffix (start := 12) (count := 12) qP70_24 pP70_12

private noncomputable def result70 : Nat :=
  sevenBlock! P 11443 4 7 0 0 12 vP70_12

private theorem pP70_0 :
    Dense.pack (P.take 12) 11443 4 7 0 vP70_12 = result70 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_0 : Dense.pack P 11443 4 7 0 0 = result70 :=
  Dense.first (count := 12) qP70_12 pP70_0

private noncomputable def vQ70_180 : Nat :=
  sevenBlock! Q 11443 4 7 0 180 2 0

private theorem qQ70_180 : Dense.pack (Q.drop 180) 11443 4 7 0 0 = vQ70_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ70_168 : Nat :=
  sevenBlock! Q 11443 4 7 0 168 12 vQ70_180

private theorem pQ70_168 :
    Dense.pack ((Q.drop 168).take 12) 11443 4 7 0 vQ70_180 = vQ70_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_168 : Dense.pack (Q.drop 168) 11443 4 7 0 0 = vQ70_168 :=
  Dense.suffix (start := 168) (count := 12) qQ70_180 pQ70_168

private noncomputable def vQ70_156 : Nat :=
  sevenBlock! Q 11443 4 7 0 156 12 vQ70_168

private theorem pQ70_156 :
    Dense.pack ((Q.drop 156).take 12) 11443 4 7 0 vQ70_168 = vQ70_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_156 : Dense.pack (Q.drop 156) 11443 4 7 0 0 = vQ70_156 :=
  Dense.suffix (start := 156) (count := 12) qQ70_168 pQ70_156

private noncomputable def vQ70_144 : Nat :=
  sevenBlock! Q 11443 4 7 0 144 12 vQ70_156

private theorem pQ70_144 :
    Dense.pack ((Q.drop 144).take 12) 11443 4 7 0 vQ70_156 = vQ70_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_144 : Dense.pack (Q.drop 144) 11443 4 7 0 0 = vQ70_144 :=
  Dense.suffix (start := 144) (count := 12) qQ70_156 pQ70_144

private noncomputable def vQ70_132 : Nat :=
  sevenBlock! Q 11443 4 7 0 132 12 vQ70_144

private theorem pQ70_132 :
    Dense.pack ((Q.drop 132).take 12) 11443 4 7 0 vQ70_144 = vQ70_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_132 : Dense.pack (Q.drop 132) 11443 4 7 0 0 = vQ70_132 :=
  Dense.suffix (start := 132) (count := 12) qQ70_144 pQ70_132

private noncomputable def vQ70_120 : Nat :=
  sevenBlock! Q 11443 4 7 0 120 12 vQ70_132

private theorem pQ70_120 :
    Dense.pack ((Q.drop 120).take 12) 11443 4 7 0 vQ70_132 = vQ70_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_120 : Dense.pack (Q.drop 120) 11443 4 7 0 0 = vQ70_120 :=
  Dense.suffix (start := 120) (count := 12) qQ70_132 pQ70_120

private noncomputable def vQ70_108 : Nat :=
  sevenBlock! Q 11443 4 7 0 108 12 vQ70_120

private theorem pQ70_108 :
    Dense.pack ((Q.drop 108).take 12) 11443 4 7 0 vQ70_120 = vQ70_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_108 : Dense.pack (Q.drop 108) 11443 4 7 0 0 = vQ70_108 :=
  Dense.suffix (start := 108) (count := 12) qQ70_120 pQ70_108

private noncomputable def vQ70_96 : Nat :=
  sevenBlock! Q 11443 4 7 0 96 12 vQ70_108

private theorem pQ70_96 :
    Dense.pack ((Q.drop 96).take 12) 11443 4 7 0 vQ70_108 = vQ70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_96 : Dense.pack (Q.drop 96) 11443 4 7 0 0 = vQ70_96 :=
  Dense.suffix (start := 96) (count := 12) qQ70_108 pQ70_96

private noncomputable def vQ70_84 : Nat :=
  sevenBlock! Q 11443 4 7 0 84 12 vQ70_96

private theorem pQ70_84 :
    Dense.pack ((Q.drop 84).take 12) 11443 4 7 0 vQ70_96 = vQ70_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_84 : Dense.pack (Q.drop 84) 11443 4 7 0 0 = vQ70_84 :=
  Dense.suffix (start := 84) (count := 12) qQ70_96 pQ70_84

private noncomputable def vQ70_72 : Nat :=
  sevenBlock! Q 11443 4 7 0 72 12 vQ70_84

private theorem pQ70_72 :
    Dense.pack ((Q.drop 72).take 12) 11443 4 7 0 vQ70_84 = vQ70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_72 : Dense.pack (Q.drop 72) 11443 4 7 0 0 = vQ70_72 :=
  Dense.suffix (start := 72) (count := 12) qQ70_84 pQ70_72

private noncomputable def vQ70_60 : Nat :=
  sevenBlock! Q 11443 4 7 0 60 12 vQ70_72

private theorem pQ70_60 :
    Dense.pack ((Q.drop 60).take 12) 11443 4 7 0 vQ70_72 = vQ70_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_60 : Dense.pack (Q.drop 60) 11443 4 7 0 0 = vQ70_60 :=
  Dense.suffix (start := 60) (count := 12) qQ70_72 pQ70_60

private noncomputable def vQ70_48 : Nat :=
  sevenBlock! Q 11443 4 7 0 48 12 vQ70_60

private theorem pQ70_48 :
    Dense.pack ((Q.drop 48).take 12) 11443 4 7 0 vQ70_60 = vQ70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_48 : Dense.pack (Q.drop 48) 11443 4 7 0 0 = vQ70_48 :=
  Dense.suffix (start := 48) (count := 12) qQ70_60 pQ70_48

private noncomputable def vQ70_36 : Nat :=
  sevenBlock! Q 11443 4 7 0 36 12 vQ70_48

private theorem pQ70_36 :
    Dense.pack ((Q.drop 36).take 12) 11443 4 7 0 vQ70_48 = vQ70_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_36 : Dense.pack (Q.drop 36) 11443 4 7 0 0 = vQ70_36 :=
  Dense.suffix (start := 36) (count := 12) qQ70_48 pQ70_36

private noncomputable def vQ70_24 : Nat :=
  sevenBlock! Q 11443 4 7 0 24 12 vQ70_36

private theorem pQ70_24 :
    Dense.pack ((Q.drop 24).take 12) 11443 4 7 0 vQ70_36 = vQ70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_24 : Dense.pack (Q.drop 24) 11443 4 7 0 0 = vQ70_24 :=
  Dense.suffix (start := 24) (count := 12) qQ70_36 pQ70_24

private noncomputable def vQ70_12 : Nat :=
  sevenBlock! Q 11443 4 7 0 12 12 vQ70_24

private theorem pQ70_12 :
    Dense.pack ((Q.drop 12).take 12) 11443 4 7 0 vQ70_24 = vQ70_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_12 : Dense.pack (Q.drop 12) 11443 4 7 0 0 = vQ70_12 :=
  Dense.suffix (start := 12) (count := 12) qQ70_24 pQ70_12

private theorem pQ70_0 :
    Dense.pack (Q.take 12) 11443 4 7 0 vQ70_12 = result70 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_0 : Dense.pack Q 11443 4 7 0 0 = result70 :=
  Dense.first (count := 12) qQ70_12 pQ70_0

private theorem check70 : Dense.widePack P 11443 4 7 0 0 = Dense.widePack Q 11443 4 7 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP70_0,qQ70_0]

theorem rowB7 : Signed.testRow P Q 11443 m axis 7 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 1 := ht
  interval_cases t
  · exact Or.inr check70

end Erdos699.Peaks.Eight.Ord1340.P181
