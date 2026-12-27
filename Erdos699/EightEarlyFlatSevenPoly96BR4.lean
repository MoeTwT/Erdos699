module

public import Erdos699.EightEarlyFlatSevenPoly96BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatSeven.P96
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check40 : Dense.widePack P 3235 8 4 0 0 = Dense.widePack Q 3235 8 4 0 0 := by
  decide +kernel

private noncomputable def vP41_96 : Nat :=
  sevenBlock! P 3235 20 4 1 96 1 0

private theorem qP41_96 : Dense.pack (P.drop 96) 3235 20 4 1 0 = vP41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP41_84 : Nat :=
  sevenBlock! P 3235 20 4 1 84 12 vP41_96

private theorem pP41_84 :
    Dense.pack ((P.drop 84).take 12) 3235 20 4 1 vP41_96 = vP41_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_84 : Dense.pack (P.drop 84) 3235 20 4 1 0 = vP41_84 :=
  Dense.suffix (start := 84) (count := 12) qP41_96 pP41_84

private noncomputable def vP41_72 : Nat :=
  sevenBlock! P 3235 20 4 1 72 12 vP41_84

private theorem pP41_72 :
    Dense.pack ((P.drop 72).take 12) 3235 20 4 1 vP41_84 = vP41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_72 : Dense.pack (P.drop 72) 3235 20 4 1 0 = vP41_72 :=
  Dense.suffix (start := 72) (count := 12) qP41_84 pP41_72

private noncomputable def vP41_60 : Nat :=
  sevenBlock! P 3235 20 4 1 60 12 vP41_72

private theorem pP41_60 :
    Dense.pack ((P.drop 60).take 12) 3235 20 4 1 vP41_72 = vP41_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_60 : Dense.pack (P.drop 60) 3235 20 4 1 0 = vP41_60 :=
  Dense.suffix (start := 60) (count := 12) qP41_72 pP41_60

private noncomputable def vP41_48 : Nat :=
  sevenBlock! P 3235 20 4 1 48 12 vP41_60

private theorem pP41_48 :
    Dense.pack ((P.drop 48).take 12) 3235 20 4 1 vP41_60 = vP41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_48 : Dense.pack (P.drop 48) 3235 20 4 1 0 = vP41_48 :=
  Dense.suffix (start := 48) (count := 12) qP41_60 pP41_48

private noncomputable def vP41_36 : Nat :=
  sevenBlock! P 3235 20 4 1 36 12 vP41_48

private theorem pP41_36 :
    Dense.pack ((P.drop 36).take 12) 3235 20 4 1 vP41_48 = vP41_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_36 : Dense.pack (P.drop 36) 3235 20 4 1 0 = vP41_36 :=
  Dense.suffix (start := 36) (count := 12) qP41_48 pP41_36

private noncomputable def vP41_24 : Nat :=
  sevenBlock! P 3235 20 4 1 24 12 vP41_36

private theorem pP41_24 :
    Dense.pack ((P.drop 24).take 12) 3235 20 4 1 vP41_36 = vP41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_24 : Dense.pack (P.drop 24) 3235 20 4 1 0 = vP41_24 :=
  Dense.suffix (start := 24) (count := 12) qP41_36 pP41_24

private noncomputable def vP41_12 : Nat :=
  sevenBlock! P 3235 20 4 1 12 12 vP41_24

private theorem pP41_12 :
    Dense.pack ((P.drop 12).take 12) 3235 20 4 1 vP41_24 = vP41_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_12 : Dense.pack (P.drop 12) 3235 20 4 1 0 = vP41_12 :=
  Dense.suffix (start := 12) (count := 12) qP41_24 pP41_12

private noncomputable def result41 : Nat :=
  sevenBlock! P 3235 20 4 1 0 12 vP41_12

private theorem pP41_0 :
    Dense.pack (P.take 12) 3235 20 4 1 vP41_12 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_0 : Dense.pack P 3235 20 4 1 0 = result41 :=
  Dense.first (count := 12) qP41_12 pP41_0

private noncomputable def vQ41_96 : Nat :=
  sevenBlock! Q 3235 20 4 1 96 1 0

private theorem qQ41_96 : Dense.pack (Q.drop 96) 3235 20 4 1 0 = vQ41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ41_84 : Nat :=
  sevenBlock! Q 3235 20 4 1 84 12 vQ41_96

private theorem pQ41_84 :
    Dense.pack ((Q.drop 84).take 12) 3235 20 4 1 vQ41_96 = vQ41_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_84 : Dense.pack (Q.drop 84) 3235 20 4 1 0 = vQ41_84 :=
  Dense.suffix (start := 84) (count := 12) qQ41_96 pQ41_84

private noncomputable def vQ41_72 : Nat :=
  sevenBlock! Q 3235 20 4 1 72 12 vQ41_84

private theorem pQ41_72 :
    Dense.pack ((Q.drop 72).take 12) 3235 20 4 1 vQ41_84 = vQ41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_72 : Dense.pack (Q.drop 72) 3235 20 4 1 0 = vQ41_72 :=
  Dense.suffix (start := 72) (count := 12) qQ41_84 pQ41_72

private noncomputable def vQ41_60 : Nat :=
  sevenBlock! Q 3235 20 4 1 60 12 vQ41_72

private theorem pQ41_60 :
    Dense.pack ((Q.drop 60).take 12) 3235 20 4 1 vQ41_72 = vQ41_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_60 : Dense.pack (Q.drop 60) 3235 20 4 1 0 = vQ41_60 :=
  Dense.suffix (start := 60) (count := 12) qQ41_72 pQ41_60

private noncomputable def vQ41_48 : Nat :=
  sevenBlock! Q 3235 20 4 1 48 12 vQ41_60

private theorem pQ41_48 :
    Dense.pack ((Q.drop 48).take 12) 3235 20 4 1 vQ41_60 = vQ41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_48 : Dense.pack (Q.drop 48) 3235 20 4 1 0 = vQ41_48 :=
  Dense.suffix (start := 48) (count := 12) qQ41_60 pQ41_48

private noncomputable def vQ41_36 : Nat :=
  sevenBlock! Q 3235 20 4 1 36 12 vQ41_48

private theorem pQ41_36 :
    Dense.pack ((Q.drop 36).take 12) 3235 20 4 1 vQ41_48 = vQ41_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_36 : Dense.pack (Q.drop 36) 3235 20 4 1 0 = vQ41_36 :=
  Dense.suffix (start := 36) (count := 12) qQ41_48 pQ41_36

private noncomputable def vQ41_24 : Nat :=
  sevenBlock! Q 3235 20 4 1 24 12 vQ41_36

private theorem pQ41_24 :
    Dense.pack ((Q.drop 24).take 12) 3235 20 4 1 vQ41_36 = vQ41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_24 : Dense.pack (Q.drop 24) 3235 20 4 1 0 = vQ41_24 :=
  Dense.suffix (start := 24) (count := 12) qQ41_36 pQ41_24

private noncomputable def vQ41_12 : Nat :=
  sevenBlock! Q 3235 20 4 1 12 12 vQ41_24

private theorem pQ41_12 :
    Dense.pack ((Q.drop 12).take 12) 3235 20 4 1 vQ41_24 = vQ41_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_12 : Dense.pack (Q.drop 12) 3235 20 4 1 0 = vQ41_12 :=
  Dense.suffix (start := 12) (count := 12) qQ41_24 pQ41_12

private theorem pQ41_0 :
    Dense.pack (Q.take 12) 3235 20 4 1 vQ41_12 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_0 : Dense.pack Q 3235 20 4 1 0 = result41 :=
  Dense.first (count := 12) qQ41_12 pQ41_0

private theorem check41 : Dense.widePack P 3235 20 4 1 0 = Dense.widePack Q 3235 20 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP41_0,qQ41_0]

private noncomputable def vP42_96 : Nat :=
  sevenBlock! P 3235 22 4 2 96 1 0

private theorem qP42_96 : Dense.pack (P.drop 96) 3235 22 4 2 0 = vP42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP42_88 : Nat :=
  sevenBlock! P 3235 22 4 2 88 8 vP42_96

private theorem pP42_88 :
    Dense.pack ((P.drop 88).take 8) 3235 22 4 2 vP42_96 = vP42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_88 : Dense.pack (P.drop 88) 3235 22 4 2 0 = vP42_88 :=
  Dense.suffix (start := 88) (count := 8) qP42_96 pP42_88

private noncomputable def vP42_80 : Nat :=
  sevenBlock! P 3235 22 4 2 80 8 vP42_88

private theorem pP42_80 :
    Dense.pack ((P.drop 80).take 8) 3235 22 4 2 vP42_88 = vP42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_80 : Dense.pack (P.drop 80) 3235 22 4 2 0 = vP42_80 :=
  Dense.suffix (start := 80) (count := 8) qP42_88 pP42_80

private noncomputable def vP42_72 : Nat :=
  sevenBlock! P 3235 22 4 2 72 8 vP42_80

private theorem pP42_72 :
    Dense.pack ((P.drop 72).take 8) 3235 22 4 2 vP42_80 = vP42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_72 : Dense.pack (P.drop 72) 3235 22 4 2 0 = vP42_72 :=
  Dense.suffix (start := 72) (count := 8) qP42_80 pP42_72

private noncomputable def vP42_64 : Nat :=
  sevenBlock! P 3235 22 4 2 64 8 vP42_72

private theorem pP42_64 :
    Dense.pack ((P.drop 64).take 8) 3235 22 4 2 vP42_72 = vP42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_64 : Dense.pack (P.drop 64) 3235 22 4 2 0 = vP42_64 :=
  Dense.suffix (start := 64) (count := 8) qP42_72 pP42_64

private noncomputable def vP42_56 : Nat :=
  sevenBlock! P 3235 22 4 2 56 8 vP42_64

private theorem pP42_56 :
    Dense.pack ((P.drop 56).take 8) 3235 22 4 2 vP42_64 = vP42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_56 : Dense.pack (P.drop 56) 3235 22 4 2 0 = vP42_56 :=
  Dense.suffix (start := 56) (count := 8) qP42_64 pP42_56

private noncomputable def vP42_48 : Nat :=
  sevenBlock! P 3235 22 4 2 48 8 vP42_56

private theorem pP42_48 :
    Dense.pack ((P.drop 48).take 8) 3235 22 4 2 vP42_56 = vP42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_48 : Dense.pack (P.drop 48) 3235 22 4 2 0 = vP42_48 :=
  Dense.suffix (start := 48) (count := 8) qP42_56 pP42_48

private noncomputable def vP42_40 : Nat :=
  sevenBlock! P 3235 22 4 2 40 8 vP42_48

private theorem pP42_40 :
    Dense.pack ((P.drop 40).take 8) 3235 22 4 2 vP42_48 = vP42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_40 : Dense.pack (P.drop 40) 3235 22 4 2 0 = vP42_40 :=
  Dense.suffix (start := 40) (count := 8) qP42_48 pP42_40

private noncomputable def vP42_32 : Nat :=
  sevenBlock! P 3235 22 4 2 32 8 vP42_40

private theorem pP42_32 :
    Dense.pack ((P.drop 32).take 8) 3235 22 4 2 vP42_40 = vP42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_32 : Dense.pack (P.drop 32) 3235 22 4 2 0 = vP42_32 :=
  Dense.suffix (start := 32) (count := 8) qP42_40 pP42_32

private noncomputable def vP42_24 : Nat :=
  sevenBlock! P 3235 22 4 2 24 8 vP42_32

private theorem pP42_24 :
    Dense.pack ((P.drop 24).take 8) 3235 22 4 2 vP42_32 = vP42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_24 : Dense.pack (P.drop 24) 3235 22 4 2 0 = vP42_24 :=
  Dense.suffix (start := 24) (count := 8) qP42_32 pP42_24

private noncomputable def vP42_16 : Nat :=
  sevenBlock! P 3235 22 4 2 16 8 vP42_24

private theorem pP42_16 :
    Dense.pack ((P.drop 16).take 8) 3235 22 4 2 vP42_24 = vP42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_16 : Dense.pack (P.drop 16) 3235 22 4 2 0 = vP42_16 :=
  Dense.suffix (start := 16) (count := 8) qP42_24 pP42_16

private noncomputable def vP42_8 : Nat :=
  sevenBlock! P 3235 22 4 2 8 8 vP42_16

private theorem pP42_8 :
    Dense.pack ((P.drop 8).take 8) 3235 22 4 2 vP42_16 = vP42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_8 : Dense.pack (P.drop 8) 3235 22 4 2 0 = vP42_8 :=
  Dense.suffix (start := 8) (count := 8) qP42_16 pP42_8

private noncomputable def result42 : Nat :=
  sevenBlock! P 3235 22 4 2 0 8 vP42_8

private theorem pP42_0 :
    Dense.pack (P.take 8) 3235 22 4 2 vP42_8 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_0 : Dense.pack P 3235 22 4 2 0 = result42 :=
  Dense.first (count := 8) qP42_8 pP42_0

private noncomputable def vQ42_96 : Nat :=
  sevenBlock! Q 3235 22 4 2 96 1 0

private theorem qQ42_96 : Dense.pack (Q.drop 96) 3235 22 4 2 0 = vQ42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ42_88 : Nat :=
  sevenBlock! Q 3235 22 4 2 88 8 vQ42_96

private theorem pQ42_88 :
    Dense.pack ((Q.drop 88).take 8) 3235 22 4 2 vQ42_96 = vQ42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_88 : Dense.pack (Q.drop 88) 3235 22 4 2 0 = vQ42_88 :=
  Dense.suffix (start := 88) (count := 8) qQ42_96 pQ42_88

private noncomputable def vQ42_80 : Nat :=
  sevenBlock! Q 3235 22 4 2 80 8 vQ42_88

private theorem pQ42_80 :
    Dense.pack ((Q.drop 80).take 8) 3235 22 4 2 vQ42_88 = vQ42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_80 : Dense.pack (Q.drop 80) 3235 22 4 2 0 = vQ42_80 :=
  Dense.suffix (start := 80) (count := 8) qQ42_88 pQ42_80

private noncomputable def vQ42_72 : Nat :=
  sevenBlock! Q 3235 22 4 2 72 8 vQ42_80

private theorem pQ42_72 :
    Dense.pack ((Q.drop 72).take 8) 3235 22 4 2 vQ42_80 = vQ42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_72 : Dense.pack (Q.drop 72) 3235 22 4 2 0 = vQ42_72 :=
  Dense.suffix (start := 72) (count := 8) qQ42_80 pQ42_72

private noncomputable def vQ42_64 : Nat :=
  sevenBlock! Q 3235 22 4 2 64 8 vQ42_72

private theorem pQ42_64 :
    Dense.pack ((Q.drop 64).take 8) 3235 22 4 2 vQ42_72 = vQ42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_64 : Dense.pack (Q.drop 64) 3235 22 4 2 0 = vQ42_64 :=
  Dense.suffix (start := 64) (count := 8) qQ42_72 pQ42_64

private noncomputable def vQ42_56 : Nat :=
  sevenBlock! Q 3235 22 4 2 56 8 vQ42_64

private theorem pQ42_56 :
    Dense.pack ((Q.drop 56).take 8) 3235 22 4 2 vQ42_64 = vQ42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_56 : Dense.pack (Q.drop 56) 3235 22 4 2 0 = vQ42_56 :=
  Dense.suffix (start := 56) (count := 8) qQ42_64 pQ42_56

private noncomputable def vQ42_48 : Nat :=
  sevenBlock! Q 3235 22 4 2 48 8 vQ42_56

private theorem pQ42_48 :
    Dense.pack ((Q.drop 48).take 8) 3235 22 4 2 vQ42_56 = vQ42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_48 : Dense.pack (Q.drop 48) 3235 22 4 2 0 = vQ42_48 :=
  Dense.suffix (start := 48) (count := 8) qQ42_56 pQ42_48

private noncomputable def vQ42_40 : Nat :=
  sevenBlock! Q 3235 22 4 2 40 8 vQ42_48

private theorem pQ42_40 :
    Dense.pack ((Q.drop 40).take 8) 3235 22 4 2 vQ42_48 = vQ42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_40 : Dense.pack (Q.drop 40) 3235 22 4 2 0 = vQ42_40 :=
  Dense.suffix (start := 40) (count := 8) qQ42_48 pQ42_40

private noncomputable def vQ42_32 : Nat :=
  sevenBlock! Q 3235 22 4 2 32 8 vQ42_40

private theorem pQ42_32 :
    Dense.pack ((Q.drop 32).take 8) 3235 22 4 2 vQ42_40 = vQ42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_32 : Dense.pack (Q.drop 32) 3235 22 4 2 0 = vQ42_32 :=
  Dense.suffix (start := 32) (count := 8) qQ42_40 pQ42_32

private noncomputable def vQ42_24 : Nat :=
  sevenBlock! Q 3235 22 4 2 24 8 vQ42_32

private theorem pQ42_24 :
    Dense.pack ((Q.drop 24).take 8) 3235 22 4 2 vQ42_32 = vQ42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_24 : Dense.pack (Q.drop 24) 3235 22 4 2 0 = vQ42_24 :=
  Dense.suffix (start := 24) (count := 8) qQ42_32 pQ42_24

private noncomputable def vQ42_16 : Nat :=
  sevenBlock! Q 3235 22 4 2 16 8 vQ42_24

private theorem pQ42_16 :
    Dense.pack ((Q.drop 16).take 8) 3235 22 4 2 vQ42_24 = vQ42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_16 : Dense.pack (Q.drop 16) 3235 22 4 2 0 = vQ42_16 :=
  Dense.suffix (start := 16) (count := 8) qQ42_24 pQ42_16

private noncomputable def vQ42_8 : Nat :=
  sevenBlock! Q 3235 22 4 2 8 8 vQ42_16

private theorem pQ42_8 :
    Dense.pack ((Q.drop 8).take 8) 3235 22 4 2 vQ42_16 = vQ42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_8 : Dense.pack (Q.drop 8) 3235 22 4 2 0 = vQ42_8 :=
  Dense.suffix (start := 8) (count := 8) qQ42_16 pQ42_8

private theorem pQ42_0 :
    Dense.pack (Q.take 8) 3235 22 4 2 vQ42_8 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_0 : Dense.pack Q 3235 22 4 2 0 = result42 :=
  Dense.first (count := 8) qQ42_8 pQ42_0

private theorem check42 : Dense.widePack P 3235 22 4 2 0 = Dense.widePack Q 3235 22 4 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP42_0,qQ42_0]

private noncomputable def vP43_96 : Nat :=
  sevenBlock! P 3235 26 4 3 96 1 0

private theorem qP43_96 : Dense.pack (P.drop 96) 3235 26 4 3 0 = vP43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP43_88 : Nat :=
  sevenBlock! P 3235 26 4 3 88 8 vP43_96

private theorem pP43_88 :
    Dense.pack ((P.drop 88).take 8) 3235 26 4 3 vP43_96 = vP43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_88 : Dense.pack (P.drop 88) 3235 26 4 3 0 = vP43_88 :=
  Dense.suffix (start := 88) (count := 8) qP43_96 pP43_88

private noncomputable def vP43_80 : Nat :=
  sevenBlock! P 3235 26 4 3 80 8 vP43_88

private theorem pP43_80 :
    Dense.pack ((P.drop 80).take 8) 3235 26 4 3 vP43_88 = vP43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_80 : Dense.pack (P.drop 80) 3235 26 4 3 0 = vP43_80 :=
  Dense.suffix (start := 80) (count := 8) qP43_88 pP43_80

private noncomputable def vP43_72 : Nat :=
  sevenBlock! P 3235 26 4 3 72 8 vP43_80

private theorem pP43_72 :
    Dense.pack ((P.drop 72).take 8) 3235 26 4 3 vP43_80 = vP43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_72 : Dense.pack (P.drop 72) 3235 26 4 3 0 = vP43_72 :=
  Dense.suffix (start := 72) (count := 8) qP43_80 pP43_72

private noncomputable def vP43_64 : Nat :=
  sevenBlock! P 3235 26 4 3 64 8 vP43_72

private theorem pP43_64 :
    Dense.pack ((P.drop 64).take 8) 3235 26 4 3 vP43_72 = vP43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_64 : Dense.pack (P.drop 64) 3235 26 4 3 0 = vP43_64 :=
  Dense.suffix (start := 64) (count := 8) qP43_72 pP43_64

private noncomputable def vP43_56 : Nat :=
  sevenBlock! P 3235 26 4 3 56 8 vP43_64

private theorem pP43_56 :
    Dense.pack ((P.drop 56).take 8) 3235 26 4 3 vP43_64 = vP43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_56 : Dense.pack (P.drop 56) 3235 26 4 3 0 = vP43_56 :=
  Dense.suffix (start := 56) (count := 8) qP43_64 pP43_56

private noncomputable def vP43_48 : Nat :=
  sevenBlock! P 3235 26 4 3 48 8 vP43_56

private theorem pP43_48 :
    Dense.pack ((P.drop 48).take 8) 3235 26 4 3 vP43_56 = vP43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_48 : Dense.pack (P.drop 48) 3235 26 4 3 0 = vP43_48 :=
  Dense.suffix (start := 48) (count := 8) qP43_56 pP43_48

private noncomputable def vP43_40 : Nat :=
  sevenBlock! P 3235 26 4 3 40 8 vP43_48

private theorem pP43_40 :
    Dense.pack ((P.drop 40).take 8) 3235 26 4 3 vP43_48 = vP43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_40 : Dense.pack (P.drop 40) 3235 26 4 3 0 = vP43_40 :=
  Dense.suffix (start := 40) (count := 8) qP43_48 pP43_40

private noncomputable def vP43_32 : Nat :=
  sevenBlock! P 3235 26 4 3 32 8 vP43_40

private theorem pP43_32 :
    Dense.pack ((P.drop 32).take 8) 3235 26 4 3 vP43_40 = vP43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_32 : Dense.pack (P.drop 32) 3235 26 4 3 0 = vP43_32 :=
  Dense.suffix (start := 32) (count := 8) qP43_40 pP43_32

private noncomputable def vP43_24 : Nat :=
  sevenBlock! P 3235 26 4 3 24 8 vP43_32

private theorem pP43_24 :
    Dense.pack ((P.drop 24).take 8) 3235 26 4 3 vP43_32 = vP43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_24 : Dense.pack (P.drop 24) 3235 26 4 3 0 = vP43_24 :=
  Dense.suffix (start := 24) (count := 8) qP43_32 pP43_24

private noncomputable def vP43_16 : Nat :=
  sevenBlock! P 3235 26 4 3 16 8 vP43_24

private theorem pP43_16 :
    Dense.pack ((P.drop 16).take 8) 3235 26 4 3 vP43_24 = vP43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_16 : Dense.pack (P.drop 16) 3235 26 4 3 0 = vP43_16 :=
  Dense.suffix (start := 16) (count := 8) qP43_24 pP43_16

private noncomputable def vP43_8 : Nat :=
  sevenBlock! P 3235 26 4 3 8 8 vP43_16

private theorem pP43_8 :
    Dense.pack ((P.drop 8).take 8) 3235 26 4 3 vP43_16 = vP43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_8 : Dense.pack (P.drop 8) 3235 26 4 3 0 = vP43_8 :=
  Dense.suffix (start := 8) (count := 8) qP43_16 pP43_8

private noncomputable def result43 : Nat :=
  sevenBlock! P 3235 26 4 3 0 8 vP43_8

private theorem pP43_0 :
    Dense.pack (P.take 8) 3235 26 4 3 vP43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_0 : Dense.pack P 3235 26 4 3 0 = result43 :=
  Dense.first (count := 8) qP43_8 pP43_0

private noncomputable def vQ43_96 : Nat :=
  sevenBlock! Q 3235 26 4 3 96 1 0

private theorem qQ43_96 : Dense.pack (Q.drop 96) 3235 26 4 3 0 = vQ43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ43_88 : Nat :=
  sevenBlock! Q 3235 26 4 3 88 8 vQ43_96

private theorem pQ43_88 :
    Dense.pack ((Q.drop 88).take 8) 3235 26 4 3 vQ43_96 = vQ43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_88 : Dense.pack (Q.drop 88) 3235 26 4 3 0 = vQ43_88 :=
  Dense.suffix (start := 88) (count := 8) qQ43_96 pQ43_88

private noncomputable def vQ43_80 : Nat :=
  sevenBlock! Q 3235 26 4 3 80 8 vQ43_88

private theorem pQ43_80 :
    Dense.pack ((Q.drop 80).take 8) 3235 26 4 3 vQ43_88 = vQ43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_80 : Dense.pack (Q.drop 80) 3235 26 4 3 0 = vQ43_80 :=
  Dense.suffix (start := 80) (count := 8) qQ43_88 pQ43_80

private noncomputable def vQ43_72 : Nat :=
  sevenBlock! Q 3235 26 4 3 72 8 vQ43_80

private theorem pQ43_72 :
    Dense.pack ((Q.drop 72).take 8) 3235 26 4 3 vQ43_80 = vQ43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_72 : Dense.pack (Q.drop 72) 3235 26 4 3 0 = vQ43_72 :=
  Dense.suffix (start := 72) (count := 8) qQ43_80 pQ43_72

private noncomputable def vQ43_64 : Nat :=
  sevenBlock! Q 3235 26 4 3 64 8 vQ43_72

private theorem pQ43_64 :
    Dense.pack ((Q.drop 64).take 8) 3235 26 4 3 vQ43_72 = vQ43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_64 : Dense.pack (Q.drop 64) 3235 26 4 3 0 = vQ43_64 :=
  Dense.suffix (start := 64) (count := 8) qQ43_72 pQ43_64

private noncomputable def vQ43_56 : Nat :=
  sevenBlock! Q 3235 26 4 3 56 8 vQ43_64

private theorem pQ43_56 :
    Dense.pack ((Q.drop 56).take 8) 3235 26 4 3 vQ43_64 = vQ43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_56 : Dense.pack (Q.drop 56) 3235 26 4 3 0 = vQ43_56 :=
  Dense.suffix (start := 56) (count := 8) qQ43_64 pQ43_56

private noncomputable def vQ43_48 : Nat :=
  sevenBlock! Q 3235 26 4 3 48 8 vQ43_56

private theorem pQ43_48 :
    Dense.pack ((Q.drop 48).take 8) 3235 26 4 3 vQ43_56 = vQ43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_48 : Dense.pack (Q.drop 48) 3235 26 4 3 0 = vQ43_48 :=
  Dense.suffix (start := 48) (count := 8) qQ43_56 pQ43_48

private noncomputable def vQ43_40 : Nat :=
  sevenBlock! Q 3235 26 4 3 40 8 vQ43_48

private theorem pQ43_40 :
    Dense.pack ((Q.drop 40).take 8) 3235 26 4 3 vQ43_48 = vQ43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_40 : Dense.pack (Q.drop 40) 3235 26 4 3 0 = vQ43_40 :=
  Dense.suffix (start := 40) (count := 8) qQ43_48 pQ43_40

private noncomputable def vQ43_32 : Nat :=
  sevenBlock! Q 3235 26 4 3 32 8 vQ43_40

private theorem pQ43_32 :
    Dense.pack ((Q.drop 32).take 8) 3235 26 4 3 vQ43_40 = vQ43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_32 : Dense.pack (Q.drop 32) 3235 26 4 3 0 = vQ43_32 :=
  Dense.suffix (start := 32) (count := 8) qQ43_40 pQ43_32

private noncomputable def vQ43_24 : Nat :=
  sevenBlock! Q 3235 26 4 3 24 8 vQ43_32

private theorem pQ43_24 :
    Dense.pack ((Q.drop 24).take 8) 3235 26 4 3 vQ43_32 = vQ43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_24 : Dense.pack (Q.drop 24) 3235 26 4 3 0 = vQ43_24 :=
  Dense.suffix (start := 24) (count := 8) qQ43_32 pQ43_24

private noncomputable def vQ43_16 : Nat :=
  sevenBlock! Q 3235 26 4 3 16 8 vQ43_24

private theorem pQ43_16 :
    Dense.pack ((Q.drop 16).take 8) 3235 26 4 3 vQ43_24 = vQ43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_16 : Dense.pack (Q.drop 16) 3235 26 4 3 0 = vQ43_16 :=
  Dense.suffix (start := 16) (count := 8) qQ43_24 pQ43_16

private noncomputable def vQ43_8 : Nat :=
  sevenBlock! Q 3235 26 4 3 8 8 vQ43_16

private theorem pQ43_8 :
    Dense.pack ((Q.drop 8).take 8) 3235 26 4 3 vQ43_16 = vQ43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_8 : Dense.pack (Q.drop 8) 3235 26 4 3 0 = vQ43_8 :=
  Dense.suffix (start := 8) (count := 8) qQ43_16 pQ43_8

private theorem pQ43_0 :
    Dense.pack (Q.take 8) 3235 26 4 3 vQ43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_0 : Dense.pack Q 3235 26 4 3 0 = result43 :=
  Dense.first (count := 8) qQ43_8 pQ43_0

private theorem check43 : Dense.widePack P 3235 26 4 3 0 = Dense.widePack Q 3235 26 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP43_0,qQ43_0]

theorem rowB4 : Signed.testRow P Q 3235 m axis 4 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 4 := ht
  interval_cases t
  · exact Or.inr check40
  · exact Or.inr check41
  · exact Or.inr check42
  · exact Or.inr check43

end Erdos699.Peaks.Eight.FlatSeven.P96
