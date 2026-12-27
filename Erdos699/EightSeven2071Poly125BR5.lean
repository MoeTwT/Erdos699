module

public import Erdos699.EightSeven2071Poly125BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinates 5 through 7 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071.P125
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP50_120 : Nat :=
  sevenBlock! P 2116 13 5 0 120 6 0

private theorem qP50_120 : Dense.pack (P.drop 120) 2116 13 5 0 0 = vP50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP50_108 : Nat :=
  sevenBlock! P 2116 13 5 0 108 12 vP50_120

private theorem pP50_108 :
    Dense.pack ((P.drop 108).take 12) 2116 13 5 0 vP50_120 = vP50_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_108 : Dense.pack (P.drop 108) 2116 13 5 0 0 = vP50_108 :=
  Dense.suffix (start := 108) (count := 12) qP50_120 pP50_108

private noncomputable def vP50_96 : Nat :=
  sevenBlock! P 2116 13 5 0 96 12 vP50_108

private theorem pP50_96 :
    Dense.pack ((P.drop 96).take 12) 2116 13 5 0 vP50_108 = vP50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_96 : Dense.pack (P.drop 96) 2116 13 5 0 0 = vP50_96 :=
  Dense.suffix (start := 96) (count := 12) qP50_108 pP50_96

private noncomputable def vP50_84 : Nat :=
  sevenBlock! P 2116 13 5 0 84 12 vP50_96

private theorem pP50_84 :
    Dense.pack ((P.drop 84).take 12) 2116 13 5 0 vP50_96 = vP50_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_84 : Dense.pack (P.drop 84) 2116 13 5 0 0 = vP50_84 :=
  Dense.suffix (start := 84) (count := 12) qP50_96 pP50_84

private noncomputable def vP50_72 : Nat :=
  sevenBlock! P 2116 13 5 0 72 12 vP50_84

private theorem pP50_72 :
    Dense.pack ((P.drop 72).take 12) 2116 13 5 0 vP50_84 = vP50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_72 : Dense.pack (P.drop 72) 2116 13 5 0 0 = vP50_72 :=
  Dense.suffix (start := 72) (count := 12) qP50_84 pP50_72

private noncomputable def vP50_60 : Nat :=
  sevenBlock! P 2116 13 5 0 60 12 vP50_72

private theorem pP50_60 :
    Dense.pack ((P.drop 60).take 12) 2116 13 5 0 vP50_72 = vP50_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_60 : Dense.pack (P.drop 60) 2116 13 5 0 0 = vP50_60 :=
  Dense.suffix (start := 60) (count := 12) qP50_72 pP50_60

private noncomputable def vP50_48 : Nat :=
  sevenBlock! P 2116 13 5 0 48 12 vP50_60

private theorem pP50_48 :
    Dense.pack ((P.drop 48).take 12) 2116 13 5 0 vP50_60 = vP50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_48 : Dense.pack (P.drop 48) 2116 13 5 0 0 = vP50_48 :=
  Dense.suffix (start := 48) (count := 12) qP50_60 pP50_48

private noncomputable def vP50_36 : Nat :=
  sevenBlock! P 2116 13 5 0 36 12 vP50_48

private theorem pP50_36 :
    Dense.pack ((P.drop 36).take 12) 2116 13 5 0 vP50_48 = vP50_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_36 : Dense.pack (P.drop 36) 2116 13 5 0 0 = vP50_36 :=
  Dense.suffix (start := 36) (count := 12) qP50_48 pP50_36

private noncomputable def vP50_24 : Nat :=
  sevenBlock! P 2116 13 5 0 24 12 vP50_36

private theorem pP50_24 :
    Dense.pack ((P.drop 24).take 12) 2116 13 5 0 vP50_36 = vP50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_24 : Dense.pack (P.drop 24) 2116 13 5 0 0 = vP50_24 :=
  Dense.suffix (start := 24) (count := 12) qP50_36 pP50_24

private noncomputable def vP50_12 : Nat :=
  sevenBlock! P 2116 13 5 0 12 12 vP50_24

private theorem pP50_12 :
    Dense.pack ((P.drop 12).take 12) 2116 13 5 0 vP50_24 = vP50_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_12 : Dense.pack (P.drop 12) 2116 13 5 0 0 = vP50_12 :=
  Dense.suffix (start := 12) (count := 12) qP50_24 pP50_12

private noncomputable def result50 : Nat :=
  sevenBlock! P 2116 13 5 0 0 12 vP50_12

private theorem pP50_0 :
    Dense.pack (P.take 12) 2116 13 5 0 vP50_12 = result50 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_0 : Dense.pack P 2116 13 5 0 0 = result50 :=
  Dense.first (count := 12) qP50_12 pP50_0

private noncomputable def vQ50_120 : Nat :=
  sevenBlock! Q 2116 13 5 0 120 6 0

private theorem qQ50_120 : Dense.pack (Q.drop 120) 2116 13 5 0 0 = vQ50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ50_108 : Nat :=
  sevenBlock! Q 2116 13 5 0 108 12 vQ50_120

private theorem pQ50_108 :
    Dense.pack ((Q.drop 108).take 12) 2116 13 5 0 vQ50_120 = vQ50_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_108 : Dense.pack (Q.drop 108) 2116 13 5 0 0 = vQ50_108 :=
  Dense.suffix (start := 108) (count := 12) qQ50_120 pQ50_108

private noncomputable def vQ50_96 : Nat :=
  sevenBlock! Q 2116 13 5 0 96 12 vQ50_108

private theorem pQ50_96 :
    Dense.pack ((Q.drop 96).take 12) 2116 13 5 0 vQ50_108 = vQ50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_96 : Dense.pack (Q.drop 96) 2116 13 5 0 0 = vQ50_96 :=
  Dense.suffix (start := 96) (count := 12) qQ50_108 pQ50_96

private noncomputable def vQ50_84 : Nat :=
  sevenBlock! Q 2116 13 5 0 84 12 vQ50_96

private theorem pQ50_84 :
    Dense.pack ((Q.drop 84).take 12) 2116 13 5 0 vQ50_96 = vQ50_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_84 : Dense.pack (Q.drop 84) 2116 13 5 0 0 = vQ50_84 :=
  Dense.suffix (start := 84) (count := 12) qQ50_96 pQ50_84

private noncomputable def vQ50_72 : Nat :=
  sevenBlock! Q 2116 13 5 0 72 12 vQ50_84

private theorem pQ50_72 :
    Dense.pack ((Q.drop 72).take 12) 2116 13 5 0 vQ50_84 = vQ50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_72 : Dense.pack (Q.drop 72) 2116 13 5 0 0 = vQ50_72 :=
  Dense.suffix (start := 72) (count := 12) qQ50_84 pQ50_72

private noncomputable def vQ50_60 : Nat :=
  sevenBlock! Q 2116 13 5 0 60 12 vQ50_72

private theorem pQ50_60 :
    Dense.pack ((Q.drop 60).take 12) 2116 13 5 0 vQ50_72 = vQ50_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_60 : Dense.pack (Q.drop 60) 2116 13 5 0 0 = vQ50_60 :=
  Dense.suffix (start := 60) (count := 12) qQ50_72 pQ50_60

private noncomputable def vQ50_48 : Nat :=
  sevenBlock! Q 2116 13 5 0 48 12 vQ50_60

private theorem pQ50_48 :
    Dense.pack ((Q.drop 48).take 12) 2116 13 5 0 vQ50_60 = vQ50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_48 : Dense.pack (Q.drop 48) 2116 13 5 0 0 = vQ50_48 :=
  Dense.suffix (start := 48) (count := 12) qQ50_60 pQ50_48

private noncomputable def vQ50_36 : Nat :=
  sevenBlock! Q 2116 13 5 0 36 12 vQ50_48

private theorem pQ50_36 :
    Dense.pack ((Q.drop 36).take 12) 2116 13 5 0 vQ50_48 = vQ50_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_36 : Dense.pack (Q.drop 36) 2116 13 5 0 0 = vQ50_36 :=
  Dense.suffix (start := 36) (count := 12) qQ50_48 pQ50_36

private noncomputable def vQ50_24 : Nat :=
  sevenBlock! Q 2116 13 5 0 24 12 vQ50_36

private theorem pQ50_24 :
    Dense.pack ((Q.drop 24).take 12) 2116 13 5 0 vQ50_36 = vQ50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_24 : Dense.pack (Q.drop 24) 2116 13 5 0 0 = vQ50_24 :=
  Dense.suffix (start := 24) (count := 12) qQ50_36 pQ50_24

private noncomputable def vQ50_12 : Nat :=
  sevenBlock! Q 2116 13 5 0 12 12 vQ50_24

private theorem pQ50_12 :
    Dense.pack ((Q.drop 12).take 12) 2116 13 5 0 vQ50_24 = vQ50_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_12 : Dense.pack (Q.drop 12) 2116 13 5 0 0 = vQ50_12 :=
  Dense.suffix (start := 12) (count := 12) qQ50_24 pQ50_12

private theorem pQ50_0 :
    Dense.pack (Q.take 12) 2116 13 5 0 vQ50_12 = result50 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_0 : Dense.pack Q 2116 13 5 0 0 = result50 :=
  Dense.first (count := 12) qQ50_12 pQ50_0

private theorem check50 : Dense.widePack P 2116 13 5 0 0 = Dense.widePack Q 2116 13 5 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP50_0,qQ50_0]

private noncomputable def vP51_120 : Nat :=
  sevenBlock! P 2116 16 5 1 120 6 0

private theorem qP51_120 : Dense.pack (P.drop 120) 2116 16 5 1 0 = vP51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP51_108 : Nat :=
  sevenBlock! P 2116 16 5 1 108 12 vP51_120

private theorem pP51_108 :
    Dense.pack ((P.drop 108).take 12) 2116 16 5 1 vP51_120 = vP51_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_108 : Dense.pack (P.drop 108) 2116 16 5 1 0 = vP51_108 :=
  Dense.suffix (start := 108) (count := 12) qP51_120 pP51_108

private noncomputable def vP51_96 : Nat :=
  sevenBlock! P 2116 16 5 1 96 12 vP51_108

private theorem pP51_96 :
    Dense.pack ((P.drop 96).take 12) 2116 16 5 1 vP51_108 = vP51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_96 : Dense.pack (P.drop 96) 2116 16 5 1 0 = vP51_96 :=
  Dense.suffix (start := 96) (count := 12) qP51_108 pP51_96

private noncomputable def vP51_84 : Nat :=
  sevenBlock! P 2116 16 5 1 84 12 vP51_96

private theorem pP51_84 :
    Dense.pack ((P.drop 84).take 12) 2116 16 5 1 vP51_96 = vP51_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_84 : Dense.pack (P.drop 84) 2116 16 5 1 0 = vP51_84 :=
  Dense.suffix (start := 84) (count := 12) qP51_96 pP51_84

private noncomputable def vP51_72 : Nat :=
  sevenBlock! P 2116 16 5 1 72 12 vP51_84

private theorem pP51_72 :
    Dense.pack ((P.drop 72).take 12) 2116 16 5 1 vP51_84 = vP51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_72 : Dense.pack (P.drop 72) 2116 16 5 1 0 = vP51_72 :=
  Dense.suffix (start := 72) (count := 12) qP51_84 pP51_72

private noncomputable def vP51_60 : Nat :=
  sevenBlock! P 2116 16 5 1 60 12 vP51_72

private theorem pP51_60 :
    Dense.pack ((P.drop 60).take 12) 2116 16 5 1 vP51_72 = vP51_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_60 : Dense.pack (P.drop 60) 2116 16 5 1 0 = vP51_60 :=
  Dense.suffix (start := 60) (count := 12) qP51_72 pP51_60

private noncomputable def vP51_48 : Nat :=
  sevenBlock! P 2116 16 5 1 48 12 vP51_60

private theorem pP51_48 :
    Dense.pack ((P.drop 48).take 12) 2116 16 5 1 vP51_60 = vP51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_48 : Dense.pack (P.drop 48) 2116 16 5 1 0 = vP51_48 :=
  Dense.suffix (start := 48) (count := 12) qP51_60 pP51_48

private noncomputable def vP51_36 : Nat :=
  sevenBlock! P 2116 16 5 1 36 12 vP51_48

private theorem pP51_36 :
    Dense.pack ((P.drop 36).take 12) 2116 16 5 1 vP51_48 = vP51_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_36 : Dense.pack (P.drop 36) 2116 16 5 1 0 = vP51_36 :=
  Dense.suffix (start := 36) (count := 12) qP51_48 pP51_36

private noncomputable def vP51_24 : Nat :=
  sevenBlock! P 2116 16 5 1 24 12 vP51_36

private theorem pP51_24 :
    Dense.pack ((P.drop 24).take 12) 2116 16 5 1 vP51_36 = vP51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_24 : Dense.pack (P.drop 24) 2116 16 5 1 0 = vP51_24 :=
  Dense.suffix (start := 24) (count := 12) qP51_36 pP51_24

private noncomputable def vP51_12 : Nat :=
  sevenBlock! P 2116 16 5 1 12 12 vP51_24

private theorem pP51_12 :
    Dense.pack ((P.drop 12).take 12) 2116 16 5 1 vP51_24 = vP51_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_12 : Dense.pack (P.drop 12) 2116 16 5 1 0 = vP51_12 :=
  Dense.suffix (start := 12) (count := 12) qP51_24 pP51_12

private noncomputable def result51 : Nat :=
  sevenBlock! P 2116 16 5 1 0 12 vP51_12

private theorem pP51_0 :
    Dense.pack (P.take 12) 2116 16 5 1 vP51_12 = result51 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_0 : Dense.pack P 2116 16 5 1 0 = result51 :=
  Dense.first (count := 12) qP51_12 pP51_0

private noncomputable def vQ51_120 : Nat :=
  sevenBlock! Q 2116 16 5 1 120 6 0

private theorem qQ51_120 : Dense.pack (Q.drop 120) 2116 16 5 1 0 = vQ51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ51_108 : Nat :=
  sevenBlock! Q 2116 16 5 1 108 12 vQ51_120

private theorem pQ51_108 :
    Dense.pack ((Q.drop 108).take 12) 2116 16 5 1 vQ51_120 = vQ51_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_108 : Dense.pack (Q.drop 108) 2116 16 5 1 0 = vQ51_108 :=
  Dense.suffix (start := 108) (count := 12) qQ51_120 pQ51_108

private noncomputable def vQ51_96 : Nat :=
  sevenBlock! Q 2116 16 5 1 96 12 vQ51_108

private theorem pQ51_96 :
    Dense.pack ((Q.drop 96).take 12) 2116 16 5 1 vQ51_108 = vQ51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_96 : Dense.pack (Q.drop 96) 2116 16 5 1 0 = vQ51_96 :=
  Dense.suffix (start := 96) (count := 12) qQ51_108 pQ51_96

private noncomputable def vQ51_84 : Nat :=
  sevenBlock! Q 2116 16 5 1 84 12 vQ51_96

private theorem pQ51_84 :
    Dense.pack ((Q.drop 84).take 12) 2116 16 5 1 vQ51_96 = vQ51_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_84 : Dense.pack (Q.drop 84) 2116 16 5 1 0 = vQ51_84 :=
  Dense.suffix (start := 84) (count := 12) qQ51_96 pQ51_84

private noncomputable def vQ51_72 : Nat :=
  sevenBlock! Q 2116 16 5 1 72 12 vQ51_84

private theorem pQ51_72 :
    Dense.pack ((Q.drop 72).take 12) 2116 16 5 1 vQ51_84 = vQ51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_72 : Dense.pack (Q.drop 72) 2116 16 5 1 0 = vQ51_72 :=
  Dense.suffix (start := 72) (count := 12) qQ51_84 pQ51_72

private noncomputable def vQ51_60 : Nat :=
  sevenBlock! Q 2116 16 5 1 60 12 vQ51_72

private theorem pQ51_60 :
    Dense.pack ((Q.drop 60).take 12) 2116 16 5 1 vQ51_72 = vQ51_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_60 : Dense.pack (Q.drop 60) 2116 16 5 1 0 = vQ51_60 :=
  Dense.suffix (start := 60) (count := 12) qQ51_72 pQ51_60

private noncomputable def vQ51_48 : Nat :=
  sevenBlock! Q 2116 16 5 1 48 12 vQ51_60

private theorem pQ51_48 :
    Dense.pack ((Q.drop 48).take 12) 2116 16 5 1 vQ51_60 = vQ51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_48 : Dense.pack (Q.drop 48) 2116 16 5 1 0 = vQ51_48 :=
  Dense.suffix (start := 48) (count := 12) qQ51_60 pQ51_48

private noncomputable def vQ51_36 : Nat :=
  sevenBlock! Q 2116 16 5 1 36 12 vQ51_48

private theorem pQ51_36 :
    Dense.pack ((Q.drop 36).take 12) 2116 16 5 1 vQ51_48 = vQ51_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_36 : Dense.pack (Q.drop 36) 2116 16 5 1 0 = vQ51_36 :=
  Dense.suffix (start := 36) (count := 12) qQ51_48 pQ51_36

private noncomputable def vQ51_24 : Nat :=
  sevenBlock! Q 2116 16 5 1 24 12 vQ51_36

private theorem pQ51_24 :
    Dense.pack ((Q.drop 24).take 12) 2116 16 5 1 vQ51_36 = vQ51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_24 : Dense.pack (Q.drop 24) 2116 16 5 1 0 = vQ51_24 :=
  Dense.suffix (start := 24) (count := 12) qQ51_36 pQ51_24

private noncomputable def vQ51_12 : Nat :=
  sevenBlock! Q 2116 16 5 1 12 12 vQ51_24

private theorem pQ51_12 :
    Dense.pack ((Q.drop 12).take 12) 2116 16 5 1 vQ51_24 = vQ51_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_12 : Dense.pack (Q.drop 12) 2116 16 5 1 0 = vQ51_12 :=
  Dense.suffix (start := 12) (count := 12) qQ51_24 pQ51_12

private theorem pQ51_0 :
    Dense.pack (Q.take 12) 2116 16 5 1 vQ51_12 = result51 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_0 : Dense.pack Q 2116 16 5 1 0 = result51 :=
  Dense.first (count := 12) qQ51_12 pQ51_0

private theorem check51 : Dense.widePack P 2116 16 5 1 0 = Dense.widePack Q 2116 16 5 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP51_0,qQ51_0]

private theorem check52 : Dense.widePack P 2116 8 5 2 0 = Dense.widePack Q 2116 8 5 2 0 := by
  decide +kernel

theorem rowB5 : Signed.testRow P Q 2116 m axis 5 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 3 := ht
  interval_cases t
  · exact Or.inr check50
  · exact Or.inr check51
  · exact Or.inr check52

private theorem check60 : Dense.widePack P 2116 1 6 0 0 = Dense.widePack Q 2116 1 6 0 0 := by
  decide +kernel

theorem rowB6 : Signed.testRow P Q 2116 m axis 6 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 2 := ht
  interval_cases t
  · exact Or.inr check60
  · exact Or.inl (by decide)

theorem rowB7 : Signed.testRow P Q 2116 m axis 7 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 1 := ht
  interval_cases t
  · exact Or.inl (by decide)

end Erdos699.Peaks.Eight.Seven2071.P125
