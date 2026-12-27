module

public import Erdos699.EightEarlySides1602Poly136BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinates 5 through 7 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1602.P136
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check50 : Dense.widePack P 6395 11 5 0 0 = Dense.widePack Q 6395 11 5 0 0 := by
  decide +kernel

private noncomputable def vP52_132 : Nat :=
  sevenBlock! P 6395 21 5 2 132 5 0

private theorem qP52_132 : Dense.pack (P.drop 132) 6395 21 5 2 0 = vP52_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP52_120 : Nat :=
  sevenBlock! P 6395 21 5 2 120 12 vP52_132

private theorem pP52_120 :
    Dense.pack ((P.drop 120).take 12) 6395 21 5 2 vP52_132 = vP52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_120 : Dense.pack (P.drop 120) 6395 21 5 2 0 = vP52_120 :=
  Dense.suffix (start := 120) (count := 12) qP52_132 pP52_120

private noncomputable def vP52_108 : Nat :=
  sevenBlock! P 6395 21 5 2 108 12 vP52_120

private theorem pP52_108 :
    Dense.pack ((P.drop 108).take 12) 6395 21 5 2 vP52_120 = vP52_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_108 : Dense.pack (P.drop 108) 6395 21 5 2 0 = vP52_108 :=
  Dense.suffix (start := 108) (count := 12) qP52_120 pP52_108

private noncomputable def vP52_96 : Nat :=
  sevenBlock! P 6395 21 5 2 96 12 vP52_108

private theorem pP52_96 :
    Dense.pack ((P.drop 96).take 12) 6395 21 5 2 vP52_108 = vP52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_96 : Dense.pack (P.drop 96) 6395 21 5 2 0 = vP52_96 :=
  Dense.suffix (start := 96) (count := 12) qP52_108 pP52_96

private noncomputable def vP52_84 : Nat :=
  sevenBlock! P 6395 21 5 2 84 12 vP52_96

private theorem pP52_84 :
    Dense.pack ((P.drop 84).take 12) 6395 21 5 2 vP52_96 = vP52_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_84 : Dense.pack (P.drop 84) 6395 21 5 2 0 = vP52_84 :=
  Dense.suffix (start := 84) (count := 12) qP52_96 pP52_84

private noncomputable def vP52_72 : Nat :=
  sevenBlock! P 6395 21 5 2 72 12 vP52_84

private theorem pP52_72 :
    Dense.pack ((P.drop 72).take 12) 6395 21 5 2 vP52_84 = vP52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_72 : Dense.pack (P.drop 72) 6395 21 5 2 0 = vP52_72 :=
  Dense.suffix (start := 72) (count := 12) qP52_84 pP52_72

private noncomputable def vP52_60 : Nat :=
  sevenBlock! P 6395 21 5 2 60 12 vP52_72

private theorem pP52_60 :
    Dense.pack ((P.drop 60).take 12) 6395 21 5 2 vP52_72 = vP52_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_60 : Dense.pack (P.drop 60) 6395 21 5 2 0 = vP52_60 :=
  Dense.suffix (start := 60) (count := 12) qP52_72 pP52_60

private noncomputable def vP52_48 : Nat :=
  sevenBlock! P 6395 21 5 2 48 12 vP52_60

private theorem pP52_48 :
    Dense.pack ((P.drop 48).take 12) 6395 21 5 2 vP52_60 = vP52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_48 : Dense.pack (P.drop 48) 6395 21 5 2 0 = vP52_48 :=
  Dense.suffix (start := 48) (count := 12) qP52_60 pP52_48

private noncomputable def vP52_36 : Nat :=
  sevenBlock! P 6395 21 5 2 36 12 vP52_48

private theorem pP52_36 :
    Dense.pack ((P.drop 36).take 12) 6395 21 5 2 vP52_48 = vP52_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_36 : Dense.pack (P.drop 36) 6395 21 5 2 0 = vP52_36 :=
  Dense.suffix (start := 36) (count := 12) qP52_48 pP52_36

private noncomputable def vP52_24 : Nat :=
  sevenBlock! P 6395 21 5 2 24 12 vP52_36

private theorem pP52_24 :
    Dense.pack ((P.drop 24).take 12) 6395 21 5 2 vP52_36 = vP52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_24 : Dense.pack (P.drop 24) 6395 21 5 2 0 = vP52_24 :=
  Dense.suffix (start := 24) (count := 12) qP52_36 pP52_24

private noncomputable def vP52_12 : Nat :=
  sevenBlock! P 6395 21 5 2 12 12 vP52_24

private theorem pP52_12 :
    Dense.pack ((P.drop 12).take 12) 6395 21 5 2 vP52_24 = vP52_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_12 : Dense.pack (P.drop 12) 6395 21 5 2 0 = vP52_12 :=
  Dense.suffix (start := 12) (count := 12) qP52_24 pP52_12

private noncomputable def result52 : Nat :=
  sevenBlock! P 6395 21 5 2 0 12 vP52_12

private theorem pP52_0 :
    Dense.pack (P.take 12) 6395 21 5 2 vP52_12 = result52 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_0 : Dense.pack P 6395 21 5 2 0 = result52 :=
  Dense.first (count := 12) qP52_12 pP52_0

private noncomputable def vQ52_132 : Nat :=
  sevenBlock! Q 6395 21 5 2 132 5 0

private theorem qQ52_132 : Dense.pack (Q.drop 132) 6395 21 5 2 0 = vQ52_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ52_120 : Nat :=
  sevenBlock! Q 6395 21 5 2 120 12 vQ52_132

private theorem pQ52_120 :
    Dense.pack ((Q.drop 120).take 12) 6395 21 5 2 vQ52_132 = vQ52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_120 : Dense.pack (Q.drop 120) 6395 21 5 2 0 = vQ52_120 :=
  Dense.suffix (start := 120) (count := 12) qQ52_132 pQ52_120

private noncomputable def vQ52_108 : Nat :=
  sevenBlock! Q 6395 21 5 2 108 12 vQ52_120

private theorem pQ52_108 :
    Dense.pack ((Q.drop 108).take 12) 6395 21 5 2 vQ52_120 = vQ52_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_108 : Dense.pack (Q.drop 108) 6395 21 5 2 0 = vQ52_108 :=
  Dense.suffix (start := 108) (count := 12) qQ52_120 pQ52_108

private noncomputable def vQ52_96 : Nat :=
  sevenBlock! Q 6395 21 5 2 96 12 vQ52_108

private theorem pQ52_96 :
    Dense.pack ((Q.drop 96).take 12) 6395 21 5 2 vQ52_108 = vQ52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_96 : Dense.pack (Q.drop 96) 6395 21 5 2 0 = vQ52_96 :=
  Dense.suffix (start := 96) (count := 12) qQ52_108 pQ52_96

private noncomputable def vQ52_84 : Nat :=
  sevenBlock! Q 6395 21 5 2 84 12 vQ52_96

private theorem pQ52_84 :
    Dense.pack ((Q.drop 84).take 12) 6395 21 5 2 vQ52_96 = vQ52_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_84 : Dense.pack (Q.drop 84) 6395 21 5 2 0 = vQ52_84 :=
  Dense.suffix (start := 84) (count := 12) qQ52_96 pQ52_84

private noncomputable def vQ52_72 : Nat :=
  sevenBlock! Q 6395 21 5 2 72 12 vQ52_84

private theorem pQ52_72 :
    Dense.pack ((Q.drop 72).take 12) 6395 21 5 2 vQ52_84 = vQ52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_72 : Dense.pack (Q.drop 72) 6395 21 5 2 0 = vQ52_72 :=
  Dense.suffix (start := 72) (count := 12) qQ52_84 pQ52_72

private noncomputable def vQ52_60 : Nat :=
  sevenBlock! Q 6395 21 5 2 60 12 vQ52_72

private theorem pQ52_60 :
    Dense.pack ((Q.drop 60).take 12) 6395 21 5 2 vQ52_72 = vQ52_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_60 : Dense.pack (Q.drop 60) 6395 21 5 2 0 = vQ52_60 :=
  Dense.suffix (start := 60) (count := 12) qQ52_72 pQ52_60

private noncomputable def vQ52_48 : Nat :=
  sevenBlock! Q 6395 21 5 2 48 12 vQ52_60

private theorem pQ52_48 :
    Dense.pack ((Q.drop 48).take 12) 6395 21 5 2 vQ52_60 = vQ52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_48 : Dense.pack (Q.drop 48) 6395 21 5 2 0 = vQ52_48 :=
  Dense.suffix (start := 48) (count := 12) qQ52_60 pQ52_48

private noncomputable def vQ52_36 : Nat :=
  sevenBlock! Q 6395 21 5 2 36 12 vQ52_48

private theorem pQ52_36 :
    Dense.pack ((Q.drop 36).take 12) 6395 21 5 2 vQ52_48 = vQ52_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_36 : Dense.pack (Q.drop 36) 6395 21 5 2 0 = vQ52_36 :=
  Dense.suffix (start := 36) (count := 12) qQ52_48 pQ52_36

private noncomputable def vQ52_24 : Nat :=
  sevenBlock! Q 6395 21 5 2 24 12 vQ52_36

private theorem pQ52_24 :
    Dense.pack ((Q.drop 24).take 12) 6395 21 5 2 vQ52_36 = vQ52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_24 : Dense.pack (Q.drop 24) 6395 21 5 2 0 = vQ52_24 :=
  Dense.suffix (start := 24) (count := 12) qQ52_36 pQ52_24

private noncomputable def vQ52_12 : Nat :=
  sevenBlock! Q 6395 21 5 2 12 12 vQ52_24

private theorem pQ52_12 :
    Dense.pack ((Q.drop 12).take 12) 6395 21 5 2 vQ52_24 = vQ52_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_12 : Dense.pack (Q.drop 12) 6395 21 5 2 0 = vQ52_12 :=
  Dense.suffix (start := 12) (count := 12) qQ52_24 pQ52_12

private theorem pQ52_0 :
    Dense.pack (Q.take 12) 6395 21 5 2 vQ52_12 = result52 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_0 : Dense.pack Q 6395 21 5 2 0 = result52 :=
  Dense.first (count := 12) qQ52_12 pQ52_0

private theorem check52 : Dense.widePack P 6395 21 5 2 0 = Dense.widePack Q 6395 21 5 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP52_0,qQ52_0]

theorem rowB5 : Signed.testRow P Q 6395 m axis 5 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 3 := ht
  interval_cases t
  · exact Or.inr check50
  · exact Or.inl (by decide)
  · exact Or.inr check52

private theorem check61 : Dense.widePack P 6395 8 6 1 0 = Dense.widePack Q 6395 8 6 1 0 := by
  decide +kernel

theorem rowB6 : Signed.testRow P Q 6395 m axis 6 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 2 := ht
  interval_cases t
  · exact Or.inl (by decide)
  · exact Or.inr check61

theorem rowB7 : Signed.testRow P Q 6395 m axis 7 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 1 := ht
  interval_cases t
  · exact Or.inl (by decide)

end Erdos699.Peaks.Eight.Sides1602.P136
