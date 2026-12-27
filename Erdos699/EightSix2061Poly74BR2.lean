module

public import Erdos699.EightSix2061Poly74BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check20 : Dense.widePack P 794 8 2 0 0 = Dense.widePack Q 794 8 2 0 0 := by
  decide +kernel

private noncomputable def vP21_72 : Nat :=
  sevenBlock! P 794 17 2 1 72 3 0

private theorem qP21_72 : Dense.pack (P.drop 72) 794 17 2 1 0 = vP21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP21_60 : Nat :=
  sevenBlock! P 794 17 2 1 60 12 vP21_72

private theorem pP21_60 :
    Dense.pack ((P.drop 60).take 12) 794 17 2 1 vP21_72 = vP21_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_60 : Dense.pack (P.drop 60) 794 17 2 1 0 = vP21_60 :=
  Dense.suffix (start := 60) (count := 12) qP21_72 pP21_60

private noncomputable def vP21_48 : Nat :=
  sevenBlock! P 794 17 2 1 48 12 vP21_60

private theorem pP21_48 :
    Dense.pack ((P.drop 48).take 12) 794 17 2 1 vP21_60 = vP21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_48 : Dense.pack (P.drop 48) 794 17 2 1 0 = vP21_48 :=
  Dense.suffix (start := 48) (count := 12) qP21_60 pP21_48

private noncomputable def vP21_36 : Nat :=
  sevenBlock! P 794 17 2 1 36 12 vP21_48

private theorem pP21_36 :
    Dense.pack ((P.drop 36).take 12) 794 17 2 1 vP21_48 = vP21_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_36 : Dense.pack (P.drop 36) 794 17 2 1 0 = vP21_36 :=
  Dense.suffix (start := 36) (count := 12) qP21_48 pP21_36

private noncomputable def vP21_24 : Nat :=
  sevenBlock! P 794 17 2 1 24 12 vP21_36

private theorem pP21_24 :
    Dense.pack ((P.drop 24).take 12) 794 17 2 1 vP21_36 = vP21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_24 : Dense.pack (P.drop 24) 794 17 2 1 0 = vP21_24 :=
  Dense.suffix (start := 24) (count := 12) qP21_36 pP21_24

private noncomputable def vP21_12 : Nat :=
  sevenBlock! P 794 17 2 1 12 12 vP21_24

private theorem pP21_12 :
    Dense.pack ((P.drop 12).take 12) 794 17 2 1 vP21_24 = vP21_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_12 : Dense.pack (P.drop 12) 794 17 2 1 0 = vP21_12 :=
  Dense.suffix (start := 12) (count := 12) qP21_24 pP21_12

private noncomputable def result21 : Nat :=
  sevenBlock! P 794 17 2 1 0 12 vP21_12

private theorem pP21_0 :
    Dense.pack (P.take 12) 794 17 2 1 vP21_12 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_0 : Dense.pack P 794 17 2 1 0 = result21 :=
  Dense.first (count := 12) qP21_12 pP21_0

private noncomputable def vQ21_72 : Nat :=
  sevenBlock! Q 794 17 2 1 72 3 0

private theorem qQ21_72 : Dense.pack (Q.drop 72) 794 17 2 1 0 = vQ21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ21_60 : Nat :=
  sevenBlock! Q 794 17 2 1 60 12 vQ21_72

private theorem pQ21_60 :
    Dense.pack ((Q.drop 60).take 12) 794 17 2 1 vQ21_72 = vQ21_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_60 : Dense.pack (Q.drop 60) 794 17 2 1 0 = vQ21_60 :=
  Dense.suffix (start := 60) (count := 12) qQ21_72 pQ21_60

private noncomputable def vQ21_48 : Nat :=
  sevenBlock! Q 794 17 2 1 48 12 vQ21_60

private theorem pQ21_48 :
    Dense.pack ((Q.drop 48).take 12) 794 17 2 1 vQ21_60 = vQ21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_48 : Dense.pack (Q.drop 48) 794 17 2 1 0 = vQ21_48 :=
  Dense.suffix (start := 48) (count := 12) qQ21_60 pQ21_48

private noncomputable def vQ21_36 : Nat :=
  sevenBlock! Q 794 17 2 1 36 12 vQ21_48

private theorem pQ21_36 :
    Dense.pack ((Q.drop 36).take 12) 794 17 2 1 vQ21_48 = vQ21_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_36 : Dense.pack (Q.drop 36) 794 17 2 1 0 = vQ21_36 :=
  Dense.suffix (start := 36) (count := 12) qQ21_48 pQ21_36

private noncomputable def vQ21_24 : Nat :=
  sevenBlock! Q 794 17 2 1 24 12 vQ21_36

private theorem pQ21_24 :
    Dense.pack ((Q.drop 24).take 12) 794 17 2 1 vQ21_36 = vQ21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_24 : Dense.pack (Q.drop 24) 794 17 2 1 0 = vQ21_24 :=
  Dense.suffix (start := 24) (count := 12) qQ21_36 pQ21_24

private noncomputable def vQ21_12 : Nat :=
  sevenBlock! Q 794 17 2 1 12 12 vQ21_24

private theorem pQ21_12 :
    Dense.pack ((Q.drop 12).take 12) 794 17 2 1 vQ21_24 = vQ21_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_12 : Dense.pack (Q.drop 12) 794 17 2 1 0 = vQ21_12 :=
  Dense.suffix (start := 12) (count := 12) qQ21_24 pQ21_12

private theorem pQ21_0 :
    Dense.pack (Q.take 12) 794 17 2 1 vQ21_12 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_0 : Dense.pack Q 794 17 2 1 0 = result21 :=
  Dense.first (count := 12) qQ21_12 pQ21_0

private theorem check21 : Dense.widePack P 794 17 2 1 0 = Dense.widePack Q 794 17 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP21_0,qQ21_0]

private theorem check22 : Dense.widePack P 794 11 2 2 0 = Dense.widePack Q 794 11 2 2 0 := by
  decide +kernel

private theorem check23 : Dense.widePack P 794 12 2 3 0 = Dense.widePack Q 794 12 2 3 0 := by
  decide +kernel

private theorem check24 : Dense.widePack P 794 11 2 4 0 = Dense.widePack Q 794 11 2 4 0 := by
  decide +kernel

private theorem check25 : Dense.widePack P 794 12 2 5 0 = Dense.widePack Q 794 12 2 5 0 := by
  decide +kernel

theorem rowB2 : Signed.testRow P Q 794 m axis 2 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 6 := ht
  interval_cases t
  · exact Or.inr check20
  · exact Or.inr check21
  · exact Or.inr check22
  · exact Or.inr check23
  · exact Or.inr check24
  · exact Or.inr check25

end Erdos699.Peaks.Eight.Six2061.P74
