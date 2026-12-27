module

public import Erdos699.EightSix2061Poly74BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP40_72 : Nat :=
  sevenBlock! P 794 17 4 0 72 3 0

private theorem qP40_72 : Dense.pack (P.drop 72) 794 17 4 0 0 = vP40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP40_60 : Nat :=
  sevenBlock! P 794 17 4 0 60 12 vP40_72

private theorem pP40_60 :
    Dense.pack ((P.drop 60).take 12) 794 17 4 0 vP40_72 = vP40_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_60 : Dense.pack (P.drop 60) 794 17 4 0 0 = vP40_60 :=
  Dense.suffix (start := 60) (count := 12) qP40_72 pP40_60

private noncomputable def vP40_48 : Nat :=
  sevenBlock! P 794 17 4 0 48 12 vP40_60

private theorem pP40_48 :
    Dense.pack ((P.drop 48).take 12) 794 17 4 0 vP40_60 = vP40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_48 : Dense.pack (P.drop 48) 794 17 4 0 0 = vP40_48 :=
  Dense.suffix (start := 48) (count := 12) qP40_60 pP40_48

private noncomputable def vP40_36 : Nat :=
  sevenBlock! P 794 17 4 0 36 12 vP40_48

private theorem pP40_36 :
    Dense.pack ((P.drop 36).take 12) 794 17 4 0 vP40_48 = vP40_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_36 : Dense.pack (P.drop 36) 794 17 4 0 0 = vP40_36 :=
  Dense.suffix (start := 36) (count := 12) qP40_48 pP40_36

private noncomputable def vP40_24 : Nat :=
  sevenBlock! P 794 17 4 0 24 12 vP40_36

private theorem pP40_24 :
    Dense.pack ((P.drop 24).take 12) 794 17 4 0 vP40_36 = vP40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_24 : Dense.pack (P.drop 24) 794 17 4 0 0 = vP40_24 :=
  Dense.suffix (start := 24) (count := 12) qP40_36 pP40_24

private noncomputable def vP40_12 : Nat :=
  sevenBlock! P 794 17 4 0 12 12 vP40_24

private theorem pP40_12 :
    Dense.pack ((P.drop 12).take 12) 794 17 4 0 vP40_24 = vP40_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_12 : Dense.pack (P.drop 12) 794 17 4 0 0 = vP40_12 :=
  Dense.suffix (start := 12) (count := 12) qP40_24 pP40_12

private noncomputable def result40 : Nat :=
  sevenBlock! P 794 17 4 0 0 12 vP40_12

private theorem pP40_0 :
    Dense.pack (P.take 12) 794 17 4 0 vP40_12 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_0 : Dense.pack P 794 17 4 0 0 = result40 :=
  Dense.first (count := 12) qP40_12 pP40_0

private noncomputable def vQ40_72 : Nat :=
  sevenBlock! Q 794 17 4 0 72 3 0

private theorem qQ40_72 : Dense.pack (Q.drop 72) 794 17 4 0 0 = vQ40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ40_60 : Nat :=
  sevenBlock! Q 794 17 4 0 60 12 vQ40_72

private theorem pQ40_60 :
    Dense.pack ((Q.drop 60).take 12) 794 17 4 0 vQ40_72 = vQ40_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_60 : Dense.pack (Q.drop 60) 794 17 4 0 0 = vQ40_60 :=
  Dense.suffix (start := 60) (count := 12) qQ40_72 pQ40_60

private noncomputable def vQ40_48 : Nat :=
  sevenBlock! Q 794 17 4 0 48 12 vQ40_60

private theorem pQ40_48 :
    Dense.pack ((Q.drop 48).take 12) 794 17 4 0 vQ40_60 = vQ40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_48 : Dense.pack (Q.drop 48) 794 17 4 0 0 = vQ40_48 :=
  Dense.suffix (start := 48) (count := 12) qQ40_60 pQ40_48

private noncomputable def vQ40_36 : Nat :=
  sevenBlock! Q 794 17 4 0 36 12 vQ40_48

private theorem pQ40_36 :
    Dense.pack ((Q.drop 36).take 12) 794 17 4 0 vQ40_48 = vQ40_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_36 : Dense.pack (Q.drop 36) 794 17 4 0 0 = vQ40_36 :=
  Dense.suffix (start := 36) (count := 12) qQ40_48 pQ40_36

private noncomputable def vQ40_24 : Nat :=
  sevenBlock! Q 794 17 4 0 24 12 vQ40_36

private theorem pQ40_24 :
    Dense.pack ((Q.drop 24).take 12) 794 17 4 0 vQ40_36 = vQ40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_24 : Dense.pack (Q.drop 24) 794 17 4 0 0 = vQ40_24 :=
  Dense.suffix (start := 24) (count := 12) qQ40_36 pQ40_24

private noncomputable def vQ40_12 : Nat :=
  sevenBlock! Q 794 17 4 0 12 12 vQ40_24

private theorem pQ40_12 :
    Dense.pack ((Q.drop 12).take 12) 794 17 4 0 vQ40_24 = vQ40_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_12 : Dense.pack (Q.drop 12) 794 17 4 0 0 = vQ40_12 :=
  Dense.suffix (start := 12) (count := 12) qQ40_24 pQ40_12

private theorem pQ40_0 :
    Dense.pack (Q.take 12) 794 17 4 0 vQ40_12 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_0 : Dense.pack Q 794 17 4 0 0 = result40 :=
  Dense.first (count := 12) qQ40_12 pQ40_0

private theorem check40 : Dense.widePack P 794 17 4 0 0 = Dense.widePack Q 794 17 4 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP40_0,qQ40_0]

private noncomputable def vP41_72 : Nat :=
  sevenBlock! P 794 16 4 1 72 3 0

private theorem qP41_72 : Dense.pack (P.drop 72) 794 16 4 1 0 = vP41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP41_60 : Nat :=
  sevenBlock! P 794 16 4 1 60 12 vP41_72

private theorem pP41_60 :
    Dense.pack ((P.drop 60).take 12) 794 16 4 1 vP41_72 = vP41_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_60 : Dense.pack (P.drop 60) 794 16 4 1 0 = vP41_60 :=
  Dense.suffix (start := 60) (count := 12) qP41_72 pP41_60

private noncomputable def vP41_48 : Nat :=
  sevenBlock! P 794 16 4 1 48 12 vP41_60

private theorem pP41_48 :
    Dense.pack ((P.drop 48).take 12) 794 16 4 1 vP41_60 = vP41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_48 : Dense.pack (P.drop 48) 794 16 4 1 0 = vP41_48 :=
  Dense.suffix (start := 48) (count := 12) qP41_60 pP41_48

private noncomputable def vP41_36 : Nat :=
  sevenBlock! P 794 16 4 1 36 12 vP41_48

private theorem pP41_36 :
    Dense.pack ((P.drop 36).take 12) 794 16 4 1 vP41_48 = vP41_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_36 : Dense.pack (P.drop 36) 794 16 4 1 0 = vP41_36 :=
  Dense.suffix (start := 36) (count := 12) qP41_48 pP41_36

private noncomputable def vP41_24 : Nat :=
  sevenBlock! P 794 16 4 1 24 12 vP41_36

private theorem pP41_24 :
    Dense.pack ((P.drop 24).take 12) 794 16 4 1 vP41_36 = vP41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_24 : Dense.pack (P.drop 24) 794 16 4 1 0 = vP41_24 :=
  Dense.suffix (start := 24) (count := 12) qP41_36 pP41_24

private noncomputable def vP41_12 : Nat :=
  sevenBlock! P 794 16 4 1 12 12 vP41_24

private theorem pP41_12 :
    Dense.pack ((P.drop 12).take 12) 794 16 4 1 vP41_24 = vP41_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_12 : Dense.pack (P.drop 12) 794 16 4 1 0 = vP41_12 :=
  Dense.suffix (start := 12) (count := 12) qP41_24 pP41_12

private noncomputable def result41 : Nat :=
  sevenBlock! P 794 16 4 1 0 12 vP41_12

private theorem pP41_0 :
    Dense.pack (P.take 12) 794 16 4 1 vP41_12 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_0 : Dense.pack P 794 16 4 1 0 = result41 :=
  Dense.first (count := 12) qP41_12 pP41_0

private noncomputable def vQ41_72 : Nat :=
  sevenBlock! Q 794 16 4 1 72 3 0

private theorem qQ41_72 : Dense.pack (Q.drop 72) 794 16 4 1 0 = vQ41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ41_60 : Nat :=
  sevenBlock! Q 794 16 4 1 60 12 vQ41_72

private theorem pQ41_60 :
    Dense.pack ((Q.drop 60).take 12) 794 16 4 1 vQ41_72 = vQ41_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_60 : Dense.pack (Q.drop 60) 794 16 4 1 0 = vQ41_60 :=
  Dense.suffix (start := 60) (count := 12) qQ41_72 pQ41_60

private noncomputable def vQ41_48 : Nat :=
  sevenBlock! Q 794 16 4 1 48 12 vQ41_60

private theorem pQ41_48 :
    Dense.pack ((Q.drop 48).take 12) 794 16 4 1 vQ41_60 = vQ41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_48 : Dense.pack (Q.drop 48) 794 16 4 1 0 = vQ41_48 :=
  Dense.suffix (start := 48) (count := 12) qQ41_60 pQ41_48

private noncomputable def vQ41_36 : Nat :=
  sevenBlock! Q 794 16 4 1 36 12 vQ41_48

private theorem pQ41_36 :
    Dense.pack ((Q.drop 36).take 12) 794 16 4 1 vQ41_48 = vQ41_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_36 : Dense.pack (Q.drop 36) 794 16 4 1 0 = vQ41_36 :=
  Dense.suffix (start := 36) (count := 12) qQ41_48 pQ41_36

private noncomputable def vQ41_24 : Nat :=
  sevenBlock! Q 794 16 4 1 24 12 vQ41_36

private theorem pQ41_24 :
    Dense.pack ((Q.drop 24).take 12) 794 16 4 1 vQ41_36 = vQ41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_24 : Dense.pack (Q.drop 24) 794 16 4 1 0 = vQ41_24 :=
  Dense.suffix (start := 24) (count := 12) qQ41_36 pQ41_24

private noncomputable def vQ41_12 : Nat :=
  sevenBlock! Q 794 16 4 1 12 12 vQ41_24

private theorem pQ41_12 :
    Dense.pack ((Q.drop 12).take 12) 794 16 4 1 vQ41_24 = vQ41_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_12 : Dense.pack (Q.drop 12) 794 16 4 1 0 = vQ41_12 :=
  Dense.suffix (start := 12) (count := 12) qQ41_24 pQ41_12

private theorem pQ41_0 :
    Dense.pack (Q.take 12) 794 16 4 1 vQ41_12 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_0 : Dense.pack Q 794 16 4 1 0 = result41 :=
  Dense.first (count := 12) qQ41_12 pQ41_0

private theorem check41 : Dense.widePack P 794 16 4 1 0 = Dense.widePack Q 794 16 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP41_0,qQ41_0]

private theorem check42 : Dense.widePack P 794 11 4 2 0 = Dense.widePack Q 794 11 4 2 0 := by
  decide +kernel

private noncomputable def vP43_72 : Nat :=
  sevenBlock! P 794 22 4 3 72 3 0

private theorem qP43_72 : Dense.pack (P.drop 72) 794 22 4 3 0 = vP43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP43_64 : Nat :=
  sevenBlock! P 794 22 4 3 64 8 vP43_72

private theorem pP43_64 :
    Dense.pack ((P.drop 64).take 8) 794 22 4 3 vP43_72 = vP43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_64 : Dense.pack (P.drop 64) 794 22 4 3 0 = vP43_64 :=
  Dense.suffix (start := 64) (count := 8) qP43_72 pP43_64

private noncomputable def vP43_56 : Nat :=
  sevenBlock! P 794 22 4 3 56 8 vP43_64

private theorem pP43_56 :
    Dense.pack ((P.drop 56).take 8) 794 22 4 3 vP43_64 = vP43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_56 : Dense.pack (P.drop 56) 794 22 4 3 0 = vP43_56 :=
  Dense.suffix (start := 56) (count := 8) qP43_64 pP43_56

private noncomputable def vP43_48 : Nat :=
  sevenBlock! P 794 22 4 3 48 8 vP43_56

private theorem pP43_48 :
    Dense.pack ((P.drop 48).take 8) 794 22 4 3 vP43_56 = vP43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_48 : Dense.pack (P.drop 48) 794 22 4 3 0 = vP43_48 :=
  Dense.suffix (start := 48) (count := 8) qP43_56 pP43_48

private noncomputable def vP43_40 : Nat :=
  sevenBlock! P 794 22 4 3 40 8 vP43_48

private theorem pP43_40 :
    Dense.pack ((P.drop 40).take 8) 794 22 4 3 vP43_48 = vP43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_40 : Dense.pack (P.drop 40) 794 22 4 3 0 = vP43_40 :=
  Dense.suffix (start := 40) (count := 8) qP43_48 pP43_40

private noncomputable def vP43_32 : Nat :=
  sevenBlock! P 794 22 4 3 32 8 vP43_40

private theorem pP43_32 :
    Dense.pack ((P.drop 32).take 8) 794 22 4 3 vP43_40 = vP43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_32 : Dense.pack (P.drop 32) 794 22 4 3 0 = vP43_32 :=
  Dense.suffix (start := 32) (count := 8) qP43_40 pP43_32

private noncomputable def vP43_24 : Nat :=
  sevenBlock! P 794 22 4 3 24 8 vP43_32

private theorem pP43_24 :
    Dense.pack ((P.drop 24).take 8) 794 22 4 3 vP43_32 = vP43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_24 : Dense.pack (P.drop 24) 794 22 4 3 0 = vP43_24 :=
  Dense.suffix (start := 24) (count := 8) qP43_32 pP43_24

private noncomputable def vP43_16 : Nat :=
  sevenBlock! P 794 22 4 3 16 8 vP43_24

private theorem pP43_16 :
    Dense.pack ((P.drop 16).take 8) 794 22 4 3 vP43_24 = vP43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_16 : Dense.pack (P.drop 16) 794 22 4 3 0 = vP43_16 :=
  Dense.suffix (start := 16) (count := 8) qP43_24 pP43_16

private noncomputable def vP43_8 : Nat :=
  sevenBlock! P 794 22 4 3 8 8 vP43_16

private theorem pP43_8 :
    Dense.pack ((P.drop 8).take 8) 794 22 4 3 vP43_16 = vP43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_8 : Dense.pack (P.drop 8) 794 22 4 3 0 = vP43_8 :=
  Dense.suffix (start := 8) (count := 8) qP43_16 pP43_8

private noncomputable def result43 : Nat :=
  sevenBlock! P 794 22 4 3 0 8 vP43_8

private theorem pP43_0 :
    Dense.pack (P.take 8) 794 22 4 3 vP43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_0 : Dense.pack P 794 22 4 3 0 = result43 :=
  Dense.first (count := 8) qP43_8 pP43_0

private noncomputable def vQ43_72 : Nat :=
  sevenBlock! Q 794 22 4 3 72 3 0

private theorem qQ43_72 : Dense.pack (Q.drop 72) 794 22 4 3 0 = vQ43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ43_64 : Nat :=
  sevenBlock! Q 794 22 4 3 64 8 vQ43_72

private theorem pQ43_64 :
    Dense.pack ((Q.drop 64).take 8) 794 22 4 3 vQ43_72 = vQ43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_64 : Dense.pack (Q.drop 64) 794 22 4 3 0 = vQ43_64 :=
  Dense.suffix (start := 64) (count := 8) qQ43_72 pQ43_64

private noncomputable def vQ43_56 : Nat :=
  sevenBlock! Q 794 22 4 3 56 8 vQ43_64

private theorem pQ43_56 :
    Dense.pack ((Q.drop 56).take 8) 794 22 4 3 vQ43_64 = vQ43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_56 : Dense.pack (Q.drop 56) 794 22 4 3 0 = vQ43_56 :=
  Dense.suffix (start := 56) (count := 8) qQ43_64 pQ43_56

private noncomputable def vQ43_48 : Nat :=
  sevenBlock! Q 794 22 4 3 48 8 vQ43_56

private theorem pQ43_48 :
    Dense.pack ((Q.drop 48).take 8) 794 22 4 3 vQ43_56 = vQ43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_48 : Dense.pack (Q.drop 48) 794 22 4 3 0 = vQ43_48 :=
  Dense.suffix (start := 48) (count := 8) qQ43_56 pQ43_48

private noncomputable def vQ43_40 : Nat :=
  sevenBlock! Q 794 22 4 3 40 8 vQ43_48

private theorem pQ43_40 :
    Dense.pack ((Q.drop 40).take 8) 794 22 4 3 vQ43_48 = vQ43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_40 : Dense.pack (Q.drop 40) 794 22 4 3 0 = vQ43_40 :=
  Dense.suffix (start := 40) (count := 8) qQ43_48 pQ43_40

private noncomputable def vQ43_32 : Nat :=
  sevenBlock! Q 794 22 4 3 32 8 vQ43_40

private theorem pQ43_32 :
    Dense.pack ((Q.drop 32).take 8) 794 22 4 3 vQ43_40 = vQ43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_32 : Dense.pack (Q.drop 32) 794 22 4 3 0 = vQ43_32 :=
  Dense.suffix (start := 32) (count := 8) qQ43_40 pQ43_32

private noncomputable def vQ43_24 : Nat :=
  sevenBlock! Q 794 22 4 3 24 8 vQ43_32

private theorem pQ43_24 :
    Dense.pack ((Q.drop 24).take 8) 794 22 4 3 vQ43_32 = vQ43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_24 : Dense.pack (Q.drop 24) 794 22 4 3 0 = vQ43_24 :=
  Dense.suffix (start := 24) (count := 8) qQ43_32 pQ43_24

private noncomputable def vQ43_16 : Nat :=
  sevenBlock! Q 794 22 4 3 16 8 vQ43_24

private theorem pQ43_16 :
    Dense.pack ((Q.drop 16).take 8) 794 22 4 3 vQ43_24 = vQ43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_16 : Dense.pack (Q.drop 16) 794 22 4 3 0 = vQ43_16 :=
  Dense.suffix (start := 16) (count := 8) qQ43_24 pQ43_16

private noncomputable def vQ43_8 : Nat :=
  sevenBlock! Q 794 22 4 3 8 8 vQ43_16

private theorem pQ43_8 :
    Dense.pack ((Q.drop 8).take 8) 794 22 4 3 vQ43_16 = vQ43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_8 : Dense.pack (Q.drop 8) 794 22 4 3 0 = vQ43_8 :=
  Dense.suffix (start := 8) (count := 8) qQ43_16 pQ43_8

private theorem pQ43_0 :
    Dense.pack (Q.take 8) 794 22 4 3 vQ43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_0 : Dense.pack Q 794 22 4 3 0 = result43 :=
  Dense.first (count := 8) qQ43_8 pQ43_0

private theorem check43 : Dense.widePack P 794 22 4 3 0 = Dense.widePack Q 794 22 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP43_0,qQ43_0]

theorem rowB4 : Signed.testRow P Q 794 m axis 4 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 4 := ht
  interval_cases t
  · exact Or.inr check40
  · exact Or.inr check41
  · exact Or.inr check42
  · exact Or.inr check43

end Erdos699.Peaks.Eight.Six2061.P74
