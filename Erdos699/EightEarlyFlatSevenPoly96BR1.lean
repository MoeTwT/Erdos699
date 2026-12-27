module

public import Erdos699.EightEarlyFlatSevenPoly96BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatSeven.P96
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check10 : Dense.widePack P 3235 12 1 0 0 = Dense.widePack Q 3235 12 1 0 0 := by
  decide +kernel

private theorem check11 : Dense.widePack P 3235 12 1 1 0 = Dense.widePack Q 3235 12 1 1 0 := by
  decide +kernel

private noncomputable def vP12_96 : Nat :=
  sevenBlock! P 3235 24 1 2 96 1 0

private theorem qP12_96 : Dense.pack (P.drop 96) 3235 24 1 2 0 = vP12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP12_88 : Nat :=
  sevenBlock! P 3235 24 1 2 88 8 vP12_96

private theorem pP12_88 :
    Dense.pack ((P.drop 88).take 8) 3235 24 1 2 vP12_96 = vP12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_88 : Dense.pack (P.drop 88) 3235 24 1 2 0 = vP12_88 :=
  Dense.suffix (start := 88) (count := 8) qP12_96 pP12_88

private noncomputable def vP12_80 : Nat :=
  sevenBlock! P 3235 24 1 2 80 8 vP12_88

private theorem pP12_80 :
    Dense.pack ((P.drop 80).take 8) 3235 24 1 2 vP12_88 = vP12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_80 : Dense.pack (P.drop 80) 3235 24 1 2 0 = vP12_80 :=
  Dense.suffix (start := 80) (count := 8) qP12_88 pP12_80

private noncomputable def vP12_72 : Nat :=
  sevenBlock! P 3235 24 1 2 72 8 vP12_80

private theorem pP12_72 :
    Dense.pack ((P.drop 72).take 8) 3235 24 1 2 vP12_80 = vP12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_72 : Dense.pack (P.drop 72) 3235 24 1 2 0 = vP12_72 :=
  Dense.suffix (start := 72) (count := 8) qP12_80 pP12_72

private noncomputable def vP12_64 : Nat :=
  sevenBlock! P 3235 24 1 2 64 8 vP12_72

private theorem pP12_64 :
    Dense.pack ((P.drop 64).take 8) 3235 24 1 2 vP12_72 = vP12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_64 : Dense.pack (P.drop 64) 3235 24 1 2 0 = vP12_64 :=
  Dense.suffix (start := 64) (count := 8) qP12_72 pP12_64

private noncomputable def vP12_56 : Nat :=
  sevenBlock! P 3235 24 1 2 56 8 vP12_64

private theorem pP12_56 :
    Dense.pack ((P.drop 56).take 8) 3235 24 1 2 vP12_64 = vP12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_56 : Dense.pack (P.drop 56) 3235 24 1 2 0 = vP12_56 :=
  Dense.suffix (start := 56) (count := 8) qP12_64 pP12_56

private noncomputable def vP12_48 : Nat :=
  sevenBlock! P 3235 24 1 2 48 8 vP12_56

private theorem pP12_48 :
    Dense.pack ((P.drop 48).take 8) 3235 24 1 2 vP12_56 = vP12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_48 : Dense.pack (P.drop 48) 3235 24 1 2 0 = vP12_48 :=
  Dense.suffix (start := 48) (count := 8) qP12_56 pP12_48

private noncomputable def vP12_40 : Nat :=
  sevenBlock! P 3235 24 1 2 40 8 vP12_48

private theorem pP12_40 :
    Dense.pack ((P.drop 40).take 8) 3235 24 1 2 vP12_48 = vP12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_40 : Dense.pack (P.drop 40) 3235 24 1 2 0 = vP12_40 :=
  Dense.suffix (start := 40) (count := 8) qP12_48 pP12_40

private noncomputable def vP12_32 : Nat :=
  sevenBlock! P 3235 24 1 2 32 8 vP12_40

private theorem pP12_32 :
    Dense.pack ((P.drop 32).take 8) 3235 24 1 2 vP12_40 = vP12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_32 : Dense.pack (P.drop 32) 3235 24 1 2 0 = vP12_32 :=
  Dense.suffix (start := 32) (count := 8) qP12_40 pP12_32

private noncomputable def vP12_24 : Nat :=
  sevenBlock! P 3235 24 1 2 24 8 vP12_32

private theorem pP12_24 :
    Dense.pack ((P.drop 24).take 8) 3235 24 1 2 vP12_32 = vP12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_24 : Dense.pack (P.drop 24) 3235 24 1 2 0 = vP12_24 :=
  Dense.suffix (start := 24) (count := 8) qP12_32 pP12_24

private noncomputable def vP12_16 : Nat :=
  sevenBlock! P 3235 24 1 2 16 8 vP12_24

private theorem pP12_16 :
    Dense.pack ((P.drop 16).take 8) 3235 24 1 2 vP12_24 = vP12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_16 : Dense.pack (P.drop 16) 3235 24 1 2 0 = vP12_16 :=
  Dense.suffix (start := 16) (count := 8) qP12_24 pP12_16

private noncomputable def vP12_8 : Nat :=
  sevenBlock! P 3235 24 1 2 8 8 vP12_16

private theorem pP12_8 :
    Dense.pack ((P.drop 8).take 8) 3235 24 1 2 vP12_16 = vP12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_8 : Dense.pack (P.drop 8) 3235 24 1 2 0 = vP12_8 :=
  Dense.suffix (start := 8) (count := 8) qP12_16 pP12_8

private noncomputable def result12 : Nat :=
  sevenBlock! P 3235 24 1 2 0 8 vP12_8

private theorem pP12_0 :
    Dense.pack (P.take 8) 3235 24 1 2 vP12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_0 : Dense.pack P 3235 24 1 2 0 = result12 :=
  Dense.first (count := 8) qP12_8 pP12_0

private noncomputable def vQ12_96 : Nat :=
  sevenBlock! Q 3235 24 1 2 96 1 0

private theorem qQ12_96 : Dense.pack (Q.drop 96) 3235 24 1 2 0 = vQ12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ12_88 : Nat :=
  sevenBlock! Q 3235 24 1 2 88 8 vQ12_96

private theorem pQ12_88 :
    Dense.pack ((Q.drop 88).take 8) 3235 24 1 2 vQ12_96 = vQ12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_88 : Dense.pack (Q.drop 88) 3235 24 1 2 0 = vQ12_88 :=
  Dense.suffix (start := 88) (count := 8) qQ12_96 pQ12_88

private noncomputable def vQ12_80 : Nat :=
  sevenBlock! Q 3235 24 1 2 80 8 vQ12_88

private theorem pQ12_80 :
    Dense.pack ((Q.drop 80).take 8) 3235 24 1 2 vQ12_88 = vQ12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_80 : Dense.pack (Q.drop 80) 3235 24 1 2 0 = vQ12_80 :=
  Dense.suffix (start := 80) (count := 8) qQ12_88 pQ12_80

private noncomputable def vQ12_72 : Nat :=
  sevenBlock! Q 3235 24 1 2 72 8 vQ12_80

private theorem pQ12_72 :
    Dense.pack ((Q.drop 72).take 8) 3235 24 1 2 vQ12_80 = vQ12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_72 : Dense.pack (Q.drop 72) 3235 24 1 2 0 = vQ12_72 :=
  Dense.suffix (start := 72) (count := 8) qQ12_80 pQ12_72

private noncomputable def vQ12_64 : Nat :=
  sevenBlock! Q 3235 24 1 2 64 8 vQ12_72

private theorem pQ12_64 :
    Dense.pack ((Q.drop 64).take 8) 3235 24 1 2 vQ12_72 = vQ12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_64 : Dense.pack (Q.drop 64) 3235 24 1 2 0 = vQ12_64 :=
  Dense.suffix (start := 64) (count := 8) qQ12_72 pQ12_64

private noncomputable def vQ12_56 : Nat :=
  sevenBlock! Q 3235 24 1 2 56 8 vQ12_64

private theorem pQ12_56 :
    Dense.pack ((Q.drop 56).take 8) 3235 24 1 2 vQ12_64 = vQ12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_56 : Dense.pack (Q.drop 56) 3235 24 1 2 0 = vQ12_56 :=
  Dense.suffix (start := 56) (count := 8) qQ12_64 pQ12_56

private noncomputable def vQ12_48 : Nat :=
  sevenBlock! Q 3235 24 1 2 48 8 vQ12_56

private theorem pQ12_48 :
    Dense.pack ((Q.drop 48).take 8) 3235 24 1 2 vQ12_56 = vQ12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_48 : Dense.pack (Q.drop 48) 3235 24 1 2 0 = vQ12_48 :=
  Dense.suffix (start := 48) (count := 8) qQ12_56 pQ12_48

private noncomputable def vQ12_40 : Nat :=
  sevenBlock! Q 3235 24 1 2 40 8 vQ12_48

private theorem pQ12_40 :
    Dense.pack ((Q.drop 40).take 8) 3235 24 1 2 vQ12_48 = vQ12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_40 : Dense.pack (Q.drop 40) 3235 24 1 2 0 = vQ12_40 :=
  Dense.suffix (start := 40) (count := 8) qQ12_48 pQ12_40

private noncomputable def vQ12_32 : Nat :=
  sevenBlock! Q 3235 24 1 2 32 8 vQ12_40

private theorem pQ12_32 :
    Dense.pack ((Q.drop 32).take 8) 3235 24 1 2 vQ12_40 = vQ12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_32 : Dense.pack (Q.drop 32) 3235 24 1 2 0 = vQ12_32 :=
  Dense.suffix (start := 32) (count := 8) qQ12_40 pQ12_32

private noncomputable def vQ12_24 : Nat :=
  sevenBlock! Q 3235 24 1 2 24 8 vQ12_32

private theorem pQ12_24 :
    Dense.pack ((Q.drop 24).take 8) 3235 24 1 2 vQ12_32 = vQ12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_24 : Dense.pack (Q.drop 24) 3235 24 1 2 0 = vQ12_24 :=
  Dense.suffix (start := 24) (count := 8) qQ12_32 pQ12_24

private noncomputable def vQ12_16 : Nat :=
  sevenBlock! Q 3235 24 1 2 16 8 vQ12_24

private theorem pQ12_16 :
    Dense.pack ((Q.drop 16).take 8) 3235 24 1 2 vQ12_24 = vQ12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_16 : Dense.pack (Q.drop 16) 3235 24 1 2 0 = vQ12_16 :=
  Dense.suffix (start := 16) (count := 8) qQ12_24 pQ12_16

private noncomputable def vQ12_8 : Nat :=
  sevenBlock! Q 3235 24 1 2 8 8 vQ12_16

private theorem pQ12_8 :
    Dense.pack ((Q.drop 8).take 8) 3235 24 1 2 vQ12_16 = vQ12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_8 : Dense.pack (Q.drop 8) 3235 24 1 2 0 = vQ12_8 :=
  Dense.suffix (start := 8) (count := 8) qQ12_16 pQ12_8

private theorem pQ12_0 :
    Dense.pack (Q.take 8) 3235 24 1 2 vQ12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_0 : Dense.pack Q 3235 24 1 2 0 = result12 :=
  Dense.first (count := 8) qQ12_8 pQ12_0

private theorem check12 : Dense.widePack P 3235 24 1 2 0 = Dense.widePack Q 3235 24 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP12_0,qQ12_0]

private theorem check13 : Dense.widePack P 3235 6 1 3 0 = Dense.widePack Q 3235 6 1 3 0 := by
  decide +kernel

private noncomputable def vP14_96 : Nat :=
  sevenBlock! P 3235 20 1 4 96 1 0

private theorem qP14_96 : Dense.pack (P.drop 96) 3235 20 1 4 0 = vP14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP14_84 : Nat :=
  sevenBlock! P 3235 20 1 4 84 12 vP14_96

private theorem pP14_84 :
    Dense.pack ((P.drop 84).take 12) 3235 20 1 4 vP14_96 = vP14_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_84 : Dense.pack (P.drop 84) 3235 20 1 4 0 = vP14_84 :=
  Dense.suffix (start := 84) (count := 12) qP14_96 pP14_84

private noncomputable def vP14_72 : Nat :=
  sevenBlock! P 3235 20 1 4 72 12 vP14_84

private theorem pP14_72 :
    Dense.pack ((P.drop 72).take 12) 3235 20 1 4 vP14_84 = vP14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_72 : Dense.pack (P.drop 72) 3235 20 1 4 0 = vP14_72 :=
  Dense.suffix (start := 72) (count := 12) qP14_84 pP14_72

private noncomputable def vP14_60 : Nat :=
  sevenBlock! P 3235 20 1 4 60 12 vP14_72

private theorem pP14_60 :
    Dense.pack ((P.drop 60).take 12) 3235 20 1 4 vP14_72 = vP14_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_60 : Dense.pack (P.drop 60) 3235 20 1 4 0 = vP14_60 :=
  Dense.suffix (start := 60) (count := 12) qP14_72 pP14_60

private noncomputable def vP14_48 : Nat :=
  sevenBlock! P 3235 20 1 4 48 12 vP14_60

private theorem pP14_48 :
    Dense.pack ((P.drop 48).take 12) 3235 20 1 4 vP14_60 = vP14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_48 : Dense.pack (P.drop 48) 3235 20 1 4 0 = vP14_48 :=
  Dense.suffix (start := 48) (count := 12) qP14_60 pP14_48

private noncomputable def vP14_36 : Nat :=
  sevenBlock! P 3235 20 1 4 36 12 vP14_48

private theorem pP14_36 :
    Dense.pack ((P.drop 36).take 12) 3235 20 1 4 vP14_48 = vP14_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_36 : Dense.pack (P.drop 36) 3235 20 1 4 0 = vP14_36 :=
  Dense.suffix (start := 36) (count := 12) qP14_48 pP14_36

private noncomputable def vP14_24 : Nat :=
  sevenBlock! P 3235 20 1 4 24 12 vP14_36

private theorem pP14_24 :
    Dense.pack ((P.drop 24).take 12) 3235 20 1 4 vP14_36 = vP14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_24 : Dense.pack (P.drop 24) 3235 20 1 4 0 = vP14_24 :=
  Dense.suffix (start := 24) (count := 12) qP14_36 pP14_24

private noncomputable def vP14_12 : Nat :=
  sevenBlock! P 3235 20 1 4 12 12 vP14_24

private theorem pP14_12 :
    Dense.pack ((P.drop 12).take 12) 3235 20 1 4 vP14_24 = vP14_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_12 : Dense.pack (P.drop 12) 3235 20 1 4 0 = vP14_12 :=
  Dense.suffix (start := 12) (count := 12) qP14_24 pP14_12

private noncomputable def result14 : Nat :=
  sevenBlock! P 3235 20 1 4 0 12 vP14_12

private theorem pP14_0 :
    Dense.pack (P.take 12) 3235 20 1 4 vP14_12 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_0 : Dense.pack P 3235 20 1 4 0 = result14 :=
  Dense.first (count := 12) qP14_12 pP14_0

private noncomputable def vQ14_96 : Nat :=
  sevenBlock! Q 3235 20 1 4 96 1 0

private theorem qQ14_96 : Dense.pack (Q.drop 96) 3235 20 1 4 0 = vQ14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ14_84 : Nat :=
  sevenBlock! Q 3235 20 1 4 84 12 vQ14_96

private theorem pQ14_84 :
    Dense.pack ((Q.drop 84).take 12) 3235 20 1 4 vQ14_96 = vQ14_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_84 : Dense.pack (Q.drop 84) 3235 20 1 4 0 = vQ14_84 :=
  Dense.suffix (start := 84) (count := 12) qQ14_96 pQ14_84

private noncomputable def vQ14_72 : Nat :=
  sevenBlock! Q 3235 20 1 4 72 12 vQ14_84

private theorem pQ14_72 :
    Dense.pack ((Q.drop 72).take 12) 3235 20 1 4 vQ14_84 = vQ14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_72 : Dense.pack (Q.drop 72) 3235 20 1 4 0 = vQ14_72 :=
  Dense.suffix (start := 72) (count := 12) qQ14_84 pQ14_72

private noncomputable def vQ14_60 : Nat :=
  sevenBlock! Q 3235 20 1 4 60 12 vQ14_72

private theorem pQ14_60 :
    Dense.pack ((Q.drop 60).take 12) 3235 20 1 4 vQ14_72 = vQ14_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_60 : Dense.pack (Q.drop 60) 3235 20 1 4 0 = vQ14_60 :=
  Dense.suffix (start := 60) (count := 12) qQ14_72 pQ14_60

private noncomputable def vQ14_48 : Nat :=
  sevenBlock! Q 3235 20 1 4 48 12 vQ14_60

private theorem pQ14_48 :
    Dense.pack ((Q.drop 48).take 12) 3235 20 1 4 vQ14_60 = vQ14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_48 : Dense.pack (Q.drop 48) 3235 20 1 4 0 = vQ14_48 :=
  Dense.suffix (start := 48) (count := 12) qQ14_60 pQ14_48

private noncomputable def vQ14_36 : Nat :=
  sevenBlock! Q 3235 20 1 4 36 12 vQ14_48

private theorem pQ14_36 :
    Dense.pack ((Q.drop 36).take 12) 3235 20 1 4 vQ14_48 = vQ14_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_36 : Dense.pack (Q.drop 36) 3235 20 1 4 0 = vQ14_36 :=
  Dense.suffix (start := 36) (count := 12) qQ14_48 pQ14_36

private noncomputable def vQ14_24 : Nat :=
  sevenBlock! Q 3235 20 1 4 24 12 vQ14_36

private theorem pQ14_24 :
    Dense.pack ((Q.drop 24).take 12) 3235 20 1 4 vQ14_36 = vQ14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_24 : Dense.pack (Q.drop 24) 3235 20 1 4 0 = vQ14_24 :=
  Dense.suffix (start := 24) (count := 12) qQ14_36 pQ14_24

private noncomputable def vQ14_12 : Nat :=
  sevenBlock! Q 3235 20 1 4 12 12 vQ14_24

private theorem pQ14_12 :
    Dense.pack ((Q.drop 12).take 12) 3235 20 1 4 vQ14_24 = vQ14_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_12 : Dense.pack (Q.drop 12) 3235 20 1 4 0 = vQ14_12 :=
  Dense.suffix (start := 12) (count := 12) qQ14_24 pQ14_12

private theorem pQ14_0 :
    Dense.pack (Q.take 12) 3235 20 1 4 vQ14_12 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_0 : Dense.pack Q 3235 20 1 4 0 = result14 :=
  Dense.first (count := 12) qQ14_12 pQ14_0

private theorem check14 : Dense.widePack P 3235 20 1 4 0 = Dense.widePack Q 3235 20 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP14_0,qQ14_0]

private theorem check15 : Dense.widePack P 3235 12 1 5 0 = Dense.widePack Q 3235 12 1 5 0 := by
  decide +kernel

private theorem check16 : Dense.widePack P 3235 5 1 6 0 = Dense.widePack Q 3235 5 1 6 0 := by
  decide +kernel

theorem rowB1 : Signed.testRow P Q 3235 m axis 1 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 7 := ht
  interval_cases t
  · exact Or.inr check10
  · exact Or.inr check11
  · exact Or.inr check12
  · exact Or.inr check13
  · exact Or.inr check14
  · exact Or.inr check15
  · exact Or.inr check16

end Erdos699.Peaks.Eight.FlatSeven.P96
