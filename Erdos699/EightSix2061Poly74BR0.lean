module

public import Erdos699.EightSix2061Poly74BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 0 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check00 : Dense.widePack P 794 11 0 0 0 = Dense.widePack Q 794 11 0 0 0 := by
  decide +kernel

private theorem check01 : Dense.widePack P 794 11 0 1 0 = Dense.widePack Q 794 11 0 1 0 := by
  decide +kernel

private theorem check02 : Dense.widePack P 794 8 0 2 0 = Dense.widePack Q 794 8 0 2 0 := by
  decide +kernel

private noncomputable def vP03_72 : Nat :=
  sevenBlock! P 794 19 0 3 72 3 0

private theorem qP03_72 : Dense.pack (P.drop 72) 794 19 0 3 0 = vP03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP03_60 : Nat :=
  sevenBlock! P 794 19 0 3 60 12 vP03_72

private theorem pP03_60 :
    Dense.pack ((P.drop 60).take 12) 794 19 0 3 vP03_72 = vP03_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_60 : Dense.pack (P.drop 60) 794 19 0 3 0 = vP03_60 :=
  Dense.suffix (start := 60) (count := 12) qP03_72 pP03_60

private noncomputable def vP03_48 : Nat :=
  sevenBlock! P 794 19 0 3 48 12 vP03_60

private theorem pP03_48 :
    Dense.pack ((P.drop 48).take 12) 794 19 0 3 vP03_60 = vP03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_48 : Dense.pack (P.drop 48) 794 19 0 3 0 = vP03_48 :=
  Dense.suffix (start := 48) (count := 12) qP03_60 pP03_48

private noncomputable def vP03_36 : Nat :=
  sevenBlock! P 794 19 0 3 36 12 vP03_48

private theorem pP03_36 :
    Dense.pack ((P.drop 36).take 12) 794 19 0 3 vP03_48 = vP03_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_36 : Dense.pack (P.drop 36) 794 19 0 3 0 = vP03_36 :=
  Dense.suffix (start := 36) (count := 12) qP03_48 pP03_36

private noncomputable def vP03_24 : Nat :=
  sevenBlock! P 794 19 0 3 24 12 vP03_36

private theorem pP03_24 :
    Dense.pack ((P.drop 24).take 12) 794 19 0 3 vP03_36 = vP03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_24 : Dense.pack (P.drop 24) 794 19 0 3 0 = vP03_24 :=
  Dense.suffix (start := 24) (count := 12) qP03_36 pP03_24

private noncomputable def vP03_12 : Nat :=
  sevenBlock! P 794 19 0 3 12 12 vP03_24

private theorem pP03_12 :
    Dense.pack ((P.drop 12).take 12) 794 19 0 3 vP03_24 = vP03_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_12 : Dense.pack (P.drop 12) 794 19 0 3 0 = vP03_12 :=
  Dense.suffix (start := 12) (count := 12) qP03_24 pP03_12

private noncomputable def result03 : Nat :=
  sevenBlock! P 794 19 0 3 0 12 vP03_12

private theorem pP03_0 :
    Dense.pack (P.take 12) 794 19 0 3 vP03_12 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_0 : Dense.pack P 794 19 0 3 0 = result03 :=
  Dense.first (count := 12) qP03_12 pP03_0

private noncomputable def vQ03_72 : Nat :=
  sevenBlock! Q 794 19 0 3 72 3 0

private theorem qQ03_72 : Dense.pack (Q.drop 72) 794 19 0 3 0 = vQ03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ03_60 : Nat :=
  sevenBlock! Q 794 19 0 3 60 12 vQ03_72

private theorem pQ03_60 :
    Dense.pack ((Q.drop 60).take 12) 794 19 0 3 vQ03_72 = vQ03_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_60 : Dense.pack (Q.drop 60) 794 19 0 3 0 = vQ03_60 :=
  Dense.suffix (start := 60) (count := 12) qQ03_72 pQ03_60

private noncomputable def vQ03_48 : Nat :=
  sevenBlock! Q 794 19 0 3 48 12 vQ03_60

private theorem pQ03_48 :
    Dense.pack ((Q.drop 48).take 12) 794 19 0 3 vQ03_60 = vQ03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_48 : Dense.pack (Q.drop 48) 794 19 0 3 0 = vQ03_48 :=
  Dense.suffix (start := 48) (count := 12) qQ03_60 pQ03_48

private noncomputable def vQ03_36 : Nat :=
  sevenBlock! Q 794 19 0 3 36 12 vQ03_48

private theorem pQ03_36 :
    Dense.pack ((Q.drop 36).take 12) 794 19 0 3 vQ03_48 = vQ03_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_36 : Dense.pack (Q.drop 36) 794 19 0 3 0 = vQ03_36 :=
  Dense.suffix (start := 36) (count := 12) qQ03_48 pQ03_36

private noncomputable def vQ03_24 : Nat :=
  sevenBlock! Q 794 19 0 3 24 12 vQ03_36

private theorem pQ03_24 :
    Dense.pack ((Q.drop 24).take 12) 794 19 0 3 vQ03_36 = vQ03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_24 : Dense.pack (Q.drop 24) 794 19 0 3 0 = vQ03_24 :=
  Dense.suffix (start := 24) (count := 12) qQ03_36 pQ03_24

private noncomputable def vQ03_12 : Nat :=
  sevenBlock! Q 794 19 0 3 12 12 vQ03_24

private theorem pQ03_12 :
    Dense.pack ((Q.drop 12).take 12) 794 19 0 3 vQ03_24 = vQ03_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_12 : Dense.pack (Q.drop 12) 794 19 0 3 0 = vQ03_12 :=
  Dense.suffix (start := 12) (count := 12) qQ03_24 pQ03_12

private theorem pQ03_0 :
    Dense.pack (Q.take 12) 794 19 0 3 vQ03_12 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_0 : Dense.pack Q 794 19 0 3 0 = result03 :=
  Dense.first (count := 12) qQ03_12 pQ03_0

private theorem check03 : Dense.widePack P 794 19 0 3 0 = Dense.widePack Q 794 19 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP03_0,qQ03_0]

private noncomputable def vP04_72 : Nat :=
  sevenBlock! P 794 17 0 4 72 3 0

private theorem qP04_72 : Dense.pack (P.drop 72) 794 17 0 4 0 = vP04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP04_60 : Nat :=
  sevenBlock! P 794 17 0 4 60 12 vP04_72

private theorem pP04_60 :
    Dense.pack ((P.drop 60).take 12) 794 17 0 4 vP04_72 = vP04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_60 : Dense.pack (P.drop 60) 794 17 0 4 0 = vP04_60 :=
  Dense.suffix (start := 60) (count := 12) qP04_72 pP04_60

private noncomputable def vP04_48 : Nat :=
  sevenBlock! P 794 17 0 4 48 12 vP04_60

private theorem pP04_48 :
    Dense.pack ((P.drop 48).take 12) 794 17 0 4 vP04_60 = vP04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_48 : Dense.pack (P.drop 48) 794 17 0 4 0 = vP04_48 :=
  Dense.suffix (start := 48) (count := 12) qP04_60 pP04_48

private noncomputable def vP04_36 : Nat :=
  sevenBlock! P 794 17 0 4 36 12 vP04_48

private theorem pP04_36 :
    Dense.pack ((P.drop 36).take 12) 794 17 0 4 vP04_48 = vP04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_36 : Dense.pack (P.drop 36) 794 17 0 4 0 = vP04_36 :=
  Dense.suffix (start := 36) (count := 12) qP04_48 pP04_36

private noncomputable def vP04_24 : Nat :=
  sevenBlock! P 794 17 0 4 24 12 vP04_36

private theorem pP04_24 :
    Dense.pack ((P.drop 24).take 12) 794 17 0 4 vP04_36 = vP04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_24 : Dense.pack (P.drop 24) 794 17 0 4 0 = vP04_24 :=
  Dense.suffix (start := 24) (count := 12) qP04_36 pP04_24

private noncomputable def vP04_12 : Nat :=
  sevenBlock! P 794 17 0 4 12 12 vP04_24

private theorem pP04_12 :
    Dense.pack ((P.drop 12).take 12) 794 17 0 4 vP04_24 = vP04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_12 : Dense.pack (P.drop 12) 794 17 0 4 0 = vP04_12 :=
  Dense.suffix (start := 12) (count := 12) qP04_24 pP04_12

private noncomputable def result04 : Nat :=
  sevenBlock! P 794 17 0 4 0 12 vP04_12

private theorem pP04_0 :
    Dense.pack (P.take 12) 794 17 0 4 vP04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_0 : Dense.pack P 794 17 0 4 0 = result04 :=
  Dense.first (count := 12) qP04_12 pP04_0

private noncomputable def vQ04_72 : Nat :=
  sevenBlock! Q 794 17 0 4 72 3 0

private theorem qQ04_72 : Dense.pack (Q.drop 72) 794 17 0 4 0 = vQ04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ04_60 : Nat :=
  sevenBlock! Q 794 17 0 4 60 12 vQ04_72

private theorem pQ04_60 :
    Dense.pack ((Q.drop 60).take 12) 794 17 0 4 vQ04_72 = vQ04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_60 : Dense.pack (Q.drop 60) 794 17 0 4 0 = vQ04_60 :=
  Dense.suffix (start := 60) (count := 12) qQ04_72 pQ04_60

private noncomputable def vQ04_48 : Nat :=
  sevenBlock! Q 794 17 0 4 48 12 vQ04_60

private theorem pQ04_48 :
    Dense.pack ((Q.drop 48).take 12) 794 17 0 4 vQ04_60 = vQ04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_48 : Dense.pack (Q.drop 48) 794 17 0 4 0 = vQ04_48 :=
  Dense.suffix (start := 48) (count := 12) qQ04_60 pQ04_48

private noncomputable def vQ04_36 : Nat :=
  sevenBlock! Q 794 17 0 4 36 12 vQ04_48

private theorem pQ04_36 :
    Dense.pack ((Q.drop 36).take 12) 794 17 0 4 vQ04_48 = vQ04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_36 : Dense.pack (Q.drop 36) 794 17 0 4 0 = vQ04_36 :=
  Dense.suffix (start := 36) (count := 12) qQ04_48 pQ04_36

private noncomputable def vQ04_24 : Nat :=
  sevenBlock! Q 794 17 0 4 24 12 vQ04_36

private theorem pQ04_24 :
    Dense.pack ((Q.drop 24).take 12) 794 17 0 4 vQ04_36 = vQ04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_24 : Dense.pack (Q.drop 24) 794 17 0 4 0 = vQ04_24 :=
  Dense.suffix (start := 24) (count := 12) qQ04_36 pQ04_24

private noncomputable def vQ04_12 : Nat :=
  sevenBlock! Q 794 17 0 4 12 12 vQ04_24

private theorem pQ04_12 :
    Dense.pack ((Q.drop 12).take 12) 794 17 0 4 vQ04_24 = vQ04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_12 : Dense.pack (Q.drop 12) 794 17 0 4 0 = vQ04_12 :=
  Dense.suffix (start := 12) (count := 12) qQ04_24 pQ04_12

private theorem pQ04_0 :
    Dense.pack (Q.take 12) 794 17 0 4 vQ04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_0 : Dense.pack Q 794 17 0 4 0 = result04 :=
  Dense.first (count := 12) qQ04_12 pQ04_0

private theorem check04 : Dense.widePack P 794 17 0 4 0 = Dense.widePack Q 794 17 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP04_0,qQ04_0]

private theorem check05 : Dense.widePack P 794 8 0 5 0 = Dense.widePack Q 794 8 0 5 0 := by
  decide +kernel

theorem rowB0 : Signed.testRow P Q 794 m axis 0 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 8 := ht
  interval_cases t
  · exact Or.inr check00
  · exact Or.inr check01
  · exact Or.inr check02
  · exact Or.inr check03
  · exact Or.inr check04
  · exact Or.inr check05
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)

end Erdos699.Peaks.Eight.Six2061.P74
