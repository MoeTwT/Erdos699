module

public import Erdos699.EightSix2061Poly74BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 3 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP30_72 : Nat :=
  sevenBlock! P 794 19 3 0 72 3 0

private theorem qP30_72 : Dense.pack (P.drop 72) 794 19 3 0 0 = vP30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP30_60 : Nat :=
  sevenBlock! P 794 19 3 0 60 12 vP30_72

private theorem pP30_60 :
    Dense.pack ((P.drop 60).take 12) 794 19 3 0 vP30_72 = vP30_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_60 : Dense.pack (P.drop 60) 794 19 3 0 0 = vP30_60 :=
  Dense.suffix (start := 60) (count := 12) qP30_72 pP30_60

private noncomputable def vP30_48 : Nat :=
  sevenBlock! P 794 19 3 0 48 12 vP30_60

private theorem pP30_48 :
    Dense.pack ((P.drop 48).take 12) 794 19 3 0 vP30_60 = vP30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_48 : Dense.pack (P.drop 48) 794 19 3 0 0 = vP30_48 :=
  Dense.suffix (start := 48) (count := 12) qP30_60 pP30_48

private noncomputable def vP30_36 : Nat :=
  sevenBlock! P 794 19 3 0 36 12 vP30_48

private theorem pP30_36 :
    Dense.pack ((P.drop 36).take 12) 794 19 3 0 vP30_48 = vP30_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_36 : Dense.pack (P.drop 36) 794 19 3 0 0 = vP30_36 :=
  Dense.suffix (start := 36) (count := 12) qP30_48 pP30_36

private noncomputable def vP30_24 : Nat :=
  sevenBlock! P 794 19 3 0 24 12 vP30_36

private theorem pP30_24 :
    Dense.pack ((P.drop 24).take 12) 794 19 3 0 vP30_36 = vP30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_24 : Dense.pack (P.drop 24) 794 19 3 0 0 = vP30_24 :=
  Dense.suffix (start := 24) (count := 12) qP30_36 pP30_24

private noncomputable def vP30_12 : Nat :=
  sevenBlock! P 794 19 3 0 12 12 vP30_24

private theorem pP30_12 :
    Dense.pack ((P.drop 12).take 12) 794 19 3 0 vP30_24 = vP30_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_12 : Dense.pack (P.drop 12) 794 19 3 0 0 = vP30_12 :=
  Dense.suffix (start := 12) (count := 12) qP30_24 pP30_12

private noncomputable def result30 : Nat :=
  sevenBlock! P 794 19 3 0 0 12 vP30_12

private theorem pP30_0 :
    Dense.pack (P.take 12) 794 19 3 0 vP30_12 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_0 : Dense.pack P 794 19 3 0 0 = result30 :=
  Dense.first (count := 12) qP30_12 pP30_0

private noncomputable def vQ30_72 : Nat :=
  sevenBlock! Q 794 19 3 0 72 3 0

private theorem qQ30_72 : Dense.pack (Q.drop 72) 794 19 3 0 0 = vQ30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ30_60 : Nat :=
  sevenBlock! Q 794 19 3 0 60 12 vQ30_72

private theorem pQ30_60 :
    Dense.pack ((Q.drop 60).take 12) 794 19 3 0 vQ30_72 = vQ30_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_60 : Dense.pack (Q.drop 60) 794 19 3 0 0 = vQ30_60 :=
  Dense.suffix (start := 60) (count := 12) qQ30_72 pQ30_60

private noncomputable def vQ30_48 : Nat :=
  sevenBlock! Q 794 19 3 0 48 12 vQ30_60

private theorem pQ30_48 :
    Dense.pack ((Q.drop 48).take 12) 794 19 3 0 vQ30_60 = vQ30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_48 : Dense.pack (Q.drop 48) 794 19 3 0 0 = vQ30_48 :=
  Dense.suffix (start := 48) (count := 12) qQ30_60 pQ30_48

private noncomputable def vQ30_36 : Nat :=
  sevenBlock! Q 794 19 3 0 36 12 vQ30_48

private theorem pQ30_36 :
    Dense.pack ((Q.drop 36).take 12) 794 19 3 0 vQ30_48 = vQ30_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_36 : Dense.pack (Q.drop 36) 794 19 3 0 0 = vQ30_36 :=
  Dense.suffix (start := 36) (count := 12) qQ30_48 pQ30_36

private noncomputable def vQ30_24 : Nat :=
  sevenBlock! Q 794 19 3 0 24 12 vQ30_36

private theorem pQ30_24 :
    Dense.pack ((Q.drop 24).take 12) 794 19 3 0 vQ30_36 = vQ30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_24 : Dense.pack (Q.drop 24) 794 19 3 0 0 = vQ30_24 :=
  Dense.suffix (start := 24) (count := 12) qQ30_36 pQ30_24

private noncomputable def vQ30_12 : Nat :=
  sevenBlock! Q 794 19 3 0 12 12 vQ30_24

private theorem pQ30_12 :
    Dense.pack ((Q.drop 12).take 12) 794 19 3 0 vQ30_24 = vQ30_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_12 : Dense.pack (Q.drop 12) 794 19 3 0 0 = vQ30_12 :=
  Dense.suffix (start := 12) (count := 12) qQ30_24 pQ30_12

private theorem pQ30_0 :
    Dense.pack (Q.take 12) 794 19 3 0 vQ30_12 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_0 : Dense.pack Q 794 19 3 0 0 = result30 :=
  Dense.first (count := 12) qQ30_12 pQ30_0

private theorem check30 : Dense.widePack P 794 19 3 0 0 = Dense.widePack Q 794 19 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP30_0,qQ30_0]

private theorem check31 : Dense.widePack P 794 12 3 1 0 = Dense.widePack Q 794 12 3 1 0 := by
  decide +kernel

private theorem check32 : Dense.widePack P 794 12 3 2 0 = Dense.widePack Q 794 12 3 2 0 := by
  decide +kernel

private theorem check33 : Dense.widePack P 794 8 3 3 0 = Dense.widePack Q 794 8 3 3 0 := by
  decide +kernel

private noncomputable def vP34_72 : Nat :=
  sevenBlock! P 794 22 3 4 72 3 0

private theorem qP34_72 : Dense.pack (P.drop 72) 794 22 3 4 0 = vP34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP34_64 : Nat :=
  sevenBlock! P 794 22 3 4 64 8 vP34_72

private theorem pP34_64 :
    Dense.pack ((P.drop 64).take 8) 794 22 3 4 vP34_72 = vP34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_64 : Dense.pack (P.drop 64) 794 22 3 4 0 = vP34_64 :=
  Dense.suffix (start := 64) (count := 8) qP34_72 pP34_64

private noncomputable def vP34_56 : Nat :=
  sevenBlock! P 794 22 3 4 56 8 vP34_64

private theorem pP34_56 :
    Dense.pack ((P.drop 56).take 8) 794 22 3 4 vP34_64 = vP34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_56 : Dense.pack (P.drop 56) 794 22 3 4 0 = vP34_56 :=
  Dense.suffix (start := 56) (count := 8) qP34_64 pP34_56

private noncomputable def vP34_48 : Nat :=
  sevenBlock! P 794 22 3 4 48 8 vP34_56

private theorem pP34_48 :
    Dense.pack ((P.drop 48).take 8) 794 22 3 4 vP34_56 = vP34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_48 : Dense.pack (P.drop 48) 794 22 3 4 0 = vP34_48 :=
  Dense.suffix (start := 48) (count := 8) qP34_56 pP34_48

private noncomputable def vP34_40 : Nat :=
  sevenBlock! P 794 22 3 4 40 8 vP34_48

private theorem pP34_40 :
    Dense.pack ((P.drop 40).take 8) 794 22 3 4 vP34_48 = vP34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_40 : Dense.pack (P.drop 40) 794 22 3 4 0 = vP34_40 :=
  Dense.suffix (start := 40) (count := 8) qP34_48 pP34_40

private noncomputable def vP34_32 : Nat :=
  sevenBlock! P 794 22 3 4 32 8 vP34_40

private theorem pP34_32 :
    Dense.pack ((P.drop 32).take 8) 794 22 3 4 vP34_40 = vP34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_32 : Dense.pack (P.drop 32) 794 22 3 4 0 = vP34_32 :=
  Dense.suffix (start := 32) (count := 8) qP34_40 pP34_32

private noncomputable def vP34_24 : Nat :=
  sevenBlock! P 794 22 3 4 24 8 vP34_32

private theorem pP34_24 :
    Dense.pack ((P.drop 24).take 8) 794 22 3 4 vP34_32 = vP34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_24 : Dense.pack (P.drop 24) 794 22 3 4 0 = vP34_24 :=
  Dense.suffix (start := 24) (count := 8) qP34_32 pP34_24

private noncomputable def vP34_16 : Nat :=
  sevenBlock! P 794 22 3 4 16 8 vP34_24

private theorem pP34_16 :
    Dense.pack ((P.drop 16).take 8) 794 22 3 4 vP34_24 = vP34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_16 : Dense.pack (P.drop 16) 794 22 3 4 0 = vP34_16 :=
  Dense.suffix (start := 16) (count := 8) qP34_24 pP34_16

private noncomputable def vP34_8 : Nat :=
  sevenBlock! P 794 22 3 4 8 8 vP34_16

private theorem pP34_8 :
    Dense.pack ((P.drop 8).take 8) 794 22 3 4 vP34_16 = vP34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_8 : Dense.pack (P.drop 8) 794 22 3 4 0 = vP34_8 :=
  Dense.suffix (start := 8) (count := 8) qP34_16 pP34_8

private noncomputable def result34 : Nat :=
  sevenBlock! P 794 22 3 4 0 8 vP34_8

private theorem pP34_0 :
    Dense.pack (P.take 8) 794 22 3 4 vP34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_0 : Dense.pack P 794 22 3 4 0 = result34 :=
  Dense.first (count := 8) qP34_8 pP34_0

private noncomputable def vQ34_72 : Nat :=
  sevenBlock! Q 794 22 3 4 72 3 0

private theorem qQ34_72 : Dense.pack (Q.drop 72) 794 22 3 4 0 = vQ34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ34_64 : Nat :=
  sevenBlock! Q 794 22 3 4 64 8 vQ34_72

private theorem pQ34_64 :
    Dense.pack ((Q.drop 64).take 8) 794 22 3 4 vQ34_72 = vQ34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_64 : Dense.pack (Q.drop 64) 794 22 3 4 0 = vQ34_64 :=
  Dense.suffix (start := 64) (count := 8) qQ34_72 pQ34_64

private noncomputable def vQ34_56 : Nat :=
  sevenBlock! Q 794 22 3 4 56 8 vQ34_64

private theorem pQ34_56 :
    Dense.pack ((Q.drop 56).take 8) 794 22 3 4 vQ34_64 = vQ34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_56 : Dense.pack (Q.drop 56) 794 22 3 4 0 = vQ34_56 :=
  Dense.suffix (start := 56) (count := 8) qQ34_64 pQ34_56

private noncomputable def vQ34_48 : Nat :=
  sevenBlock! Q 794 22 3 4 48 8 vQ34_56

private theorem pQ34_48 :
    Dense.pack ((Q.drop 48).take 8) 794 22 3 4 vQ34_56 = vQ34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_48 : Dense.pack (Q.drop 48) 794 22 3 4 0 = vQ34_48 :=
  Dense.suffix (start := 48) (count := 8) qQ34_56 pQ34_48

private noncomputable def vQ34_40 : Nat :=
  sevenBlock! Q 794 22 3 4 40 8 vQ34_48

private theorem pQ34_40 :
    Dense.pack ((Q.drop 40).take 8) 794 22 3 4 vQ34_48 = vQ34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_40 : Dense.pack (Q.drop 40) 794 22 3 4 0 = vQ34_40 :=
  Dense.suffix (start := 40) (count := 8) qQ34_48 pQ34_40

private noncomputable def vQ34_32 : Nat :=
  sevenBlock! Q 794 22 3 4 32 8 vQ34_40

private theorem pQ34_32 :
    Dense.pack ((Q.drop 32).take 8) 794 22 3 4 vQ34_40 = vQ34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_32 : Dense.pack (Q.drop 32) 794 22 3 4 0 = vQ34_32 :=
  Dense.suffix (start := 32) (count := 8) qQ34_40 pQ34_32

private noncomputable def vQ34_24 : Nat :=
  sevenBlock! Q 794 22 3 4 24 8 vQ34_32

private theorem pQ34_24 :
    Dense.pack ((Q.drop 24).take 8) 794 22 3 4 vQ34_32 = vQ34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_24 : Dense.pack (Q.drop 24) 794 22 3 4 0 = vQ34_24 :=
  Dense.suffix (start := 24) (count := 8) qQ34_32 pQ34_24

private noncomputable def vQ34_16 : Nat :=
  sevenBlock! Q 794 22 3 4 16 8 vQ34_24

private theorem pQ34_16 :
    Dense.pack ((Q.drop 16).take 8) 794 22 3 4 vQ34_24 = vQ34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_16 : Dense.pack (Q.drop 16) 794 22 3 4 0 = vQ34_16 :=
  Dense.suffix (start := 16) (count := 8) qQ34_24 pQ34_16

private noncomputable def vQ34_8 : Nat :=
  sevenBlock! Q 794 22 3 4 8 8 vQ34_16

private theorem pQ34_8 :
    Dense.pack ((Q.drop 8).take 8) 794 22 3 4 vQ34_16 = vQ34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_8 : Dense.pack (Q.drop 8) 794 22 3 4 0 = vQ34_8 :=
  Dense.suffix (start := 8) (count := 8) qQ34_16 pQ34_8

private theorem pQ34_0 :
    Dense.pack (Q.take 8) 794 22 3 4 vQ34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_0 : Dense.pack Q 794 22 3 4 0 = result34 :=
  Dense.first (count := 8) qQ34_8 pQ34_0

private theorem check34 : Dense.widePack P 794 22 3 4 0 = Dense.widePack Q 794 22 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP34_0,qQ34_0]

theorem rowB3 : Signed.testRow P Q 794 m axis 3 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 5 := ht
  interval_cases t
  · exact Or.inr check30
  · exact Or.inr check31
  · exact Or.inr check32
  · exact Or.inr check33
  · exact Or.inr check34

end Erdos699.Peaks.Eight.Six2061.P74
