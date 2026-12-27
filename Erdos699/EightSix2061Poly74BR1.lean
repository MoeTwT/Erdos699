module

public import Erdos699.EightSix2061Poly74BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check10 : Dense.widePack P 794 11 1 0 0 = Dense.widePack Q 794 11 1 0 0 := by
  decide +kernel

private theorem check11 : Dense.widePack P 794 7 1 1 0 = Dense.widePack Q 794 7 1 1 0 := by
  decide +kernel

private noncomputable def vP12_72 : Nat :=
  sevenBlock! P 794 17 1 2 72 3 0

private theorem qP12_72 : Dense.pack (P.drop 72) 794 17 1 2 0 = vP12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP12_60 : Nat :=
  sevenBlock! P 794 17 1 2 60 12 vP12_72

private theorem pP12_60 :
    Dense.pack ((P.drop 60).take 12) 794 17 1 2 vP12_72 = vP12_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_60 : Dense.pack (P.drop 60) 794 17 1 2 0 = vP12_60 :=
  Dense.suffix (start := 60) (count := 12) qP12_72 pP12_60

private noncomputable def vP12_48 : Nat :=
  sevenBlock! P 794 17 1 2 48 12 vP12_60

private theorem pP12_48 :
    Dense.pack ((P.drop 48).take 12) 794 17 1 2 vP12_60 = vP12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_48 : Dense.pack (P.drop 48) 794 17 1 2 0 = vP12_48 :=
  Dense.suffix (start := 48) (count := 12) qP12_60 pP12_48

private noncomputable def vP12_36 : Nat :=
  sevenBlock! P 794 17 1 2 36 12 vP12_48

private theorem pP12_36 :
    Dense.pack ((P.drop 36).take 12) 794 17 1 2 vP12_48 = vP12_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_36 : Dense.pack (P.drop 36) 794 17 1 2 0 = vP12_36 :=
  Dense.suffix (start := 36) (count := 12) qP12_48 pP12_36

private noncomputable def vP12_24 : Nat :=
  sevenBlock! P 794 17 1 2 24 12 vP12_36

private theorem pP12_24 :
    Dense.pack ((P.drop 24).take 12) 794 17 1 2 vP12_36 = vP12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_24 : Dense.pack (P.drop 24) 794 17 1 2 0 = vP12_24 :=
  Dense.suffix (start := 24) (count := 12) qP12_36 pP12_24

private noncomputable def vP12_12 : Nat :=
  sevenBlock! P 794 17 1 2 12 12 vP12_24

private theorem pP12_12 :
    Dense.pack ((P.drop 12).take 12) 794 17 1 2 vP12_24 = vP12_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_12 : Dense.pack (P.drop 12) 794 17 1 2 0 = vP12_12 :=
  Dense.suffix (start := 12) (count := 12) qP12_24 pP12_12

private noncomputable def result12 : Nat :=
  sevenBlock! P 794 17 1 2 0 12 vP12_12

private theorem pP12_0 :
    Dense.pack (P.take 12) 794 17 1 2 vP12_12 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_0 : Dense.pack P 794 17 1 2 0 = result12 :=
  Dense.first (count := 12) qP12_12 pP12_0

private noncomputable def vQ12_72 : Nat :=
  sevenBlock! Q 794 17 1 2 72 3 0

private theorem qQ12_72 : Dense.pack (Q.drop 72) 794 17 1 2 0 = vQ12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ12_60 : Nat :=
  sevenBlock! Q 794 17 1 2 60 12 vQ12_72

private theorem pQ12_60 :
    Dense.pack ((Q.drop 60).take 12) 794 17 1 2 vQ12_72 = vQ12_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_60 : Dense.pack (Q.drop 60) 794 17 1 2 0 = vQ12_60 :=
  Dense.suffix (start := 60) (count := 12) qQ12_72 pQ12_60

private noncomputable def vQ12_48 : Nat :=
  sevenBlock! Q 794 17 1 2 48 12 vQ12_60

private theorem pQ12_48 :
    Dense.pack ((Q.drop 48).take 12) 794 17 1 2 vQ12_60 = vQ12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_48 : Dense.pack (Q.drop 48) 794 17 1 2 0 = vQ12_48 :=
  Dense.suffix (start := 48) (count := 12) qQ12_60 pQ12_48

private noncomputable def vQ12_36 : Nat :=
  sevenBlock! Q 794 17 1 2 36 12 vQ12_48

private theorem pQ12_36 :
    Dense.pack ((Q.drop 36).take 12) 794 17 1 2 vQ12_48 = vQ12_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_36 : Dense.pack (Q.drop 36) 794 17 1 2 0 = vQ12_36 :=
  Dense.suffix (start := 36) (count := 12) qQ12_48 pQ12_36

private noncomputable def vQ12_24 : Nat :=
  sevenBlock! Q 794 17 1 2 24 12 vQ12_36

private theorem pQ12_24 :
    Dense.pack ((Q.drop 24).take 12) 794 17 1 2 vQ12_36 = vQ12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_24 : Dense.pack (Q.drop 24) 794 17 1 2 0 = vQ12_24 :=
  Dense.suffix (start := 24) (count := 12) qQ12_36 pQ12_24

private noncomputable def vQ12_12 : Nat :=
  sevenBlock! Q 794 17 1 2 12 12 vQ12_24

private theorem pQ12_12 :
    Dense.pack ((Q.drop 12).take 12) 794 17 1 2 vQ12_24 = vQ12_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_12 : Dense.pack (Q.drop 12) 794 17 1 2 0 = vQ12_12 :=
  Dense.suffix (start := 12) (count := 12) qQ12_24 pQ12_12

private theorem pQ12_0 :
    Dense.pack (Q.take 12) 794 17 1 2 vQ12_12 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_0 : Dense.pack Q 794 17 1 2 0 = result12 :=
  Dense.first (count := 12) qQ12_12 pQ12_0

private theorem check12 : Dense.widePack P 794 17 1 2 0 = Dense.widePack Q 794 17 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP12_0,qQ12_0]

private theorem check13 : Dense.widePack P 794 12 1 3 0 = Dense.widePack Q 794 12 1 3 0 := by
  decide +kernel

private noncomputable def vP14_72 : Nat :=
  sevenBlock! P 794 16 1 4 72 3 0

private theorem qP14_72 : Dense.pack (P.drop 72) 794 16 1 4 0 = vP14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP14_60 : Nat :=
  sevenBlock! P 794 16 1 4 60 12 vP14_72

private theorem pP14_60 :
    Dense.pack ((P.drop 60).take 12) 794 16 1 4 vP14_72 = vP14_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_60 : Dense.pack (P.drop 60) 794 16 1 4 0 = vP14_60 :=
  Dense.suffix (start := 60) (count := 12) qP14_72 pP14_60

private noncomputable def vP14_48 : Nat :=
  sevenBlock! P 794 16 1 4 48 12 vP14_60

private theorem pP14_48 :
    Dense.pack ((P.drop 48).take 12) 794 16 1 4 vP14_60 = vP14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_48 : Dense.pack (P.drop 48) 794 16 1 4 0 = vP14_48 :=
  Dense.suffix (start := 48) (count := 12) qP14_60 pP14_48

private noncomputable def vP14_36 : Nat :=
  sevenBlock! P 794 16 1 4 36 12 vP14_48

private theorem pP14_36 :
    Dense.pack ((P.drop 36).take 12) 794 16 1 4 vP14_48 = vP14_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_36 : Dense.pack (P.drop 36) 794 16 1 4 0 = vP14_36 :=
  Dense.suffix (start := 36) (count := 12) qP14_48 pP14_36

private noncomputable def vP14_24 : Nat :=
  sevenBlock! P 794 16 1 4 24 12 vP14_36

private theorem pP14_24 :
    Dense.pack ((P.drop 24).take 12) 794 16 1 4 vP14_36 = vP14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_24 : Dense.pack (P.drop 24) 794 16 1 4 0 = vP14_24 :=
  Dense.suffix (start := 24) (count := 12) qP14_36 pP14_24

private noncomputable def vP14_12 : Nat :=
  sevenBlock! P 794 16 1 4 12 12 vP14_24

private theorem pP14_12 :
    Dense.pack ((P.drop 12).take 12) 794 16 1 4 vP14_24 = vP14_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_12 : Dense.pack (P.drop 12) 794 16 1 4 0 = vP14_12 :=
  Dense.suffix (start := 12) (count := 12) qP14_24 pP14_12

private noncomputable def result14 : Nat :=
  sevenBlock! P 794 16 1 4 0 12 vP14_12

private theorem pP14_0 :
    Dense.pack (P.take 12) 794 16 1 4 vP14_12 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_0 : Dense.pack P 794 16 1 4 0 = result14 :=
  Dense.first (count := 12) qP14_12 pP14_0

private noncomputable def vQ14_72 : Nat :=
  sevenBlock! Q 794 16 1 4 72 3 0

private theorem qQ14_72 : Dense.pack (Q.drop 72) 794 16 1 4 0 = vQ14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ14_60 : Nat :=
  sevenBlock! Q 794 16 1 4 60 12 vQ14_72

private theorem pQ14_60 :
    Dense.pack ((Q.drop 60).take 12) 794 16 1 4 vQ14_72 = vQ14_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_60 : Dense.pack (Q.drop 60) 794 16 1 4 0 = vQ14_60 :=
  Dense.suffix (start := 60) (count := 12) qQ14_72 pQ14_60

private noncomputable def vQ14_48 : Nat :=
  sevenBlock! Q 794 16 1 4 48 12 vQ14_60

private theorem pQ14_48 :
    Dense.pack ((Q.drop 48).take 12) 794 16 1 4 vQ14_60 = vQ14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_48 : Dense.pack (Q.drop 48) 794 16 1 4 0 = vQ14_48 :=
  Dense.suffix (start := 48) (count := 12) qQ14_60 pQ14_48

private noncomputable def vQ14_36 : Nat :=
  sevenBlock! Q 794 16 1 4 36 12 vQ14_48

private theorem pQ14_36 :
    Dense.pack ((Q.drop 36).take 12) 794 16 1 4 vQ14_48 = vQ14_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_36 : Dense.pack (Q.drop 36) 794 16 1 4 0 = vQ14_36 :=
  Dense.suffix (start := 36) (count := 12) qQ14_48 pQ14_36

private noncomputable def vQ14_24 : Nat :=
  sevenBlock! Q 794 16 1 4 24 12 vQ14_36

private theorem pQ14_24 :
    Dense.pack ((Q.drop 24).take 12) 794 16 1 4 vQ14_36 = vQ14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_24 : Dense.pack (Q.drop 24) 794 16 1 4 0 = vQ14_24 :=
  Dense.suffix (start := 24) (count := 12) qQ14_36 pQ14_24

private noncomputable def vQ14_12 : Nat :=
  sevenBlock! Q 794 16 1 4 12 12 vQ14_24

private theorem pQ14_12 :
    Dense.pack ((Q.drop 12).take 12) 794 16 1 4 vQ14_24 = vQ14_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_12 : Dense.pack (Q.drop 12) 794 16 1 4 0 = vQ14_12 :=
  Dense.suffix (start := 12) (count := 12) qQ14_24 pQ14_12

private theorem pQ14_0 :
    Dense.pack (Q.take 12) 794 16 1 4 vQ14_12 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_0 : Dense.pack Q 794 16 1 4 0 = result14 :=
  Dense.first (count := 12) qQ14_12 pQ14_0

private theorem check14 : Dense.widePack P 794 16 1 4 0 = Dense.widePack Q 794 16 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP14_0,qQ14_0]

private theorem check15 : Dense.widePack P 794 2 1 5 0 = Dense.widePack Q 794 2 1 5 0 := by
  decide +kernel

private theorem check16 : Dense.widePack P 794 3 1 6 0 = Dense.widePack Q 794 3 1 6 0 := by
  decide +kernel

theorem rowB1 : Signed.testRow P Q 794 m axis 1 = true := by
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

end Erdos699.Peaks.Eight.Six2061.P74
