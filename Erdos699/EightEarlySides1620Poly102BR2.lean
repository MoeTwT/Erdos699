module

public import Erdos699.EightEarlySides1620Poly102BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1620.P102
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check20 : Dense.widePack P 2410 10 2 0 0 = Dense.widePack Q 2410 10 2 0 0 := by
  decide +kernel

private noncomputable def vP21_96 : Nat :=
  sevenBlock! P 2410 25 2 1 96 7 0

private theorem qP21_96 : Dense.pack (P.drop 96) 2410 25 2 1 0 = vP21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP21_88 : Nat :=
  sevenBlock! P 2410 25 2 1 88 8 vP21_96

private theorem pP21_88 :
    Dense.pack ((P.drop 88).take 8) 2410 25 2 1 vP21_96 = vP21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_88 : Dense.pack (P.drop 88) 2410 25 2 1 0 = vP21_88 :=
  Dense.suffix (start := 88) (count := 8) qP21_96 pP21_88

private noncomputable def vP21_80 : Nat :=
  sevenBlock! P 2410 25 2 1 80 8 vP21_88

private theorem pP21_80 :
    Dense.pack ((P.drop 80).take 8) 2410 25 2 1 vP21_88 = vP21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_80 : Dense.pack (P.drop 80) 2410 25 2 1 0 = vP21_80 :=
  Dense.suffix (start := 80) (count := 8) qP21_88 pP21_80

private noncomputable def vP21_72 : Nat :=
  sevenBlock! P 2410 25 2 1 72 8 vP21_80

private theorem pP21_72 :
    Dense.pack ((P.drop 72).take 8) 2410 25 2 1 vP21_80 = vP21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_72 : Dense.pack (P.drop 72) 2410 25 2 1 0 = vP21_72 :=
  Dense.suffix (start := 72) (count := 8) qP21_80 pP21_72

private noncomputable def vP21_64 : Nat :=
  sevenBlock! P 2410 25 2 1 64 8 vP21_72

private theorem pP21_64 :
    Dense.pack ((P.drop 64).take 8) 2410 25 2 1 vP21_72 = vP21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_64 : Dense.pack (P.drop 64) 2410 25 2 1 0 = vP21_64 :=
  Dense.suffix (start := 64) (count := 8) qP21_72 pP21_64

private noncomputable def vP21_56 : Nat :=
  sevenBlock! P 2410 25 2 1 56 8 vP21_64

private theorem pP21_56 :
    Dense.pack ((P.drop 56).take 8) 2410 25 2 1 vP21_64 = vP21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_56 : Dense.pack (P.drop 56) 2410 25 2 1 0 = vP21_56 :=
  Dense.suffix (start := 56) (count := 8) qP21_64 pP21_56

private noncomputable def vP21_48 : Nat :=
  sevenBlock! P 2410 25 2 1 48 8 vP21_56

private theorem pP21_48 :
    Dense.pack ((P.drop 48).take 8) 2410 25 2 1 vP21_56 = vP21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_48 : Dense.pack (P.drop 48) 2410 25 2 1 0 = vP21_48 :=
  Dense.suffix (start := 48) (count := 8) qP21_56 pP21_48

private noncomputable def vP21_40 : Nat :=
  sevenBlock! P 2410 25 2 1 40 8 vP21_48

private theorem pP21_40 :
    Dense.pack ((P.drop 40).take 8) 2410 25 2 1 vP21_48 = vP21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_40 : Dense.pack (P.drop 40) 2410 25 2 1 0 = vP21_40 :=
  Dense.suffix (start := 40) (count := 8) qP21_48 pP21_40

private noncomputable def vP21_32 : Nat :=
  sevenBlock! P 2410 25 2 1 32 8 vP21_40

private theorem pP21_32 :
    Dense.pack ((P.drop 32).take 8) 2410 25 2 1 vP21_40 = vP21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_32 : Dense.pack (P.drop 32) 2410 25 2 1 0 = vP21_32 :=
  Dense.suffix (start := 32) (count := 8) qP21_40 pP21_32

private noncomputable def vP21_24 : Nat :=
  sevenBlock! P 2410 25 2 1 24 8 vP21_32

private theorem pP21_24 :
    Dense.pack ((P.drop 24).take 8) 2410 25 2 1 vP21_32 = vP21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_24 : Dense.pack (P.drop 24) 2410 25 2 1 0 = vP21_24 :=
  Dense.suffix (start := 24) (count := 8) qP21_32 pP21_24

private noncomputable def vP21_16 : Nat :=
  sevenBlock! P 2410 25 2 1 16 8 vP21_24

private theorem pP21_16 :
    Dense.pack ((P.drop 16).take 8) 2410 25 2 1 vP21_24 = vP21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_16 : Dense.pack (P.drop 16) 2410 25 2 1 0 = vP21_16 :=
  Dense.suffix (start := 16) (count := 8) qP21_24 pP21_16

private noncomputable def vP21_8 : Nat :=
  sevenBlock! P 2410 25 2 1 8 8 vP21_16

private theorem pP21_8 :
    Dense.pack ((P.drop 8).take 8) 2410 25 2 1 vP21_16 = vP21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_8 : Dense.pack (P.drop 8) 2410 25 2 1 0 = vP21_8 :=
  Dense.suffix (start := 8) (count := 8) qP21_16 pP21_8

private noncomputable def result21 : Nat :=
  sevenBlock! P 2410 25 2 1 0 8 vP21_8

private theorem pP21_0 :
    Dense.pack (P.take 8) 2410 25 2 1 vP21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_0 : Dense.pack P 2410 25 2 1 0 = result21 :=
  Dense.first (count := 8) qP21_8 pP21_0

private noncomputable def vQ21_96 : Nat :=
  sevenBlock! Q 2410 25 2 1 96 7 0

private theorem qQ21_96 : Dense.pack (Q.drop 96) 2410 25 2 1 0 = vQ21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ21_88 : Nat :=
  sevenBlock! Q 2410 25 2 1 88 8 vQ21_96

private theorem pQ21_88 :
    Dense.pack ((Q.drop 88).take 8) 2410 25 2 1 vQ21_96 = vQ21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_88 : Dense.pack (Q.drop 88) 2410 25 2 1 0 = vQ21_88 :=
  Dense.suffix (start := 88) (count := 8) qQ21_96 pQ21_88

private noncomputable def vQ21_80 : Nat :=
  sevenBlock! Q 2410 25 2 1 80 8 vQ21_88

private theorem pQ21_80 :
    Dense.pack ((Q.drop 80).take 8) 2410 25 2 1 vQ21_88 = vQ21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_80 : Dense.pack (Q.drop 80) 2410 25 2 1 0 = vQ21_80 :=
  Dense.suffix (start := 80) (count := 8) qQ21_88 pQ21_80

private noncomputable def vQ21_72 : Nat :=
  sevenBlock! Q 2410 25 2 1 72 8 vQ21_80

private theorem pQ21_72 :
    Dense.pack ((Q.drop 72).take 8) 2410 25 2 1 vQ21_80 = vQ21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_72 : Dense.pack (Q.drop 72) 2410 25 2 1 0 = vQ21_72 :=
  Dense.suffix (start := 72) (count := 8) qQ21_80 pQ21_72

private noncomputable def vQ21_64 : Nat :=
  sevenBlock! Q 2410 25 2 1 64 8 vQ21_72

private theorem pQ21_64 :
    Dense.pack ((Q.drop 64).take 8) 2410 25 2 1 vQ21_72 = vQ21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_64 : Dense.pack (Q.drop 64) 2410 25 2 1 0 = vQ21_64 :=
  Dense.suffix (start := 64) (count := 8) qQ21_72 pQ21_64

private noncomputable def vQ21_56 : Nat :=
  sevenBlock! Q 2410 25 2 1 56 8 vQ21_64

private theorem pQ21_56 :
    Dense.pack ((Q.drop 56).take 8) 2410 25 2 1 vQ21_64 = vQ21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_56 : Dense.pack (Q.drop 56) 2410 25 2 1 0 = vQ21_56 :=
  Dense.suffix (start := 56) (count := 8) qQ21_64 pQ21_56

private noncomputable def vQ21_48 : Nat :=
  sevenBlock! Q 2410 25 2 1 48 8 vQ21_56

private theorem pQ21_48 :
    Dense.pack ((Q.drop 48).take 8) 2410 25 2 1 vQ21_56 = vQ21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_48 : Dense.pack (Q.drop 48) 2410 25 2 1 0 = vQ21_48 :=
  Dense.suffix (start := 48) (count := 8) qQ21_56 pQ21_48

private noncomputable def vQ21_40 : Nat :=
  sevenBlock! Q 2410 25 2 1 40 8 vQ21_48

private theorem pQ21_40 :
    Dense.pack ((Q.drop 40).take 8) 2410 25 2 1 vQ21_48 = vQ21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_40 : Dense.pack (Q.drop 40) 2410 25 2 1 0 = vQ21_40 :=
  Dense.suffix (start := 40) (count := 8) qQ21_48 pQ21_40

private noncomputable def vQ21_32 : Nat :=
  sevenBlock! Q 2410 25 2 1 32 8 vQ21_40

private theorem pQ21_32 :
    Dense.pack ((Q.drop 32).take 8) 2410 25 2 1 vQ21_40 = vQ21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_32 : Dense.pack (Q.drop 32) 2410 25 2 1 0 = vQ21_32 :=
  Dense.suffix (start := 32) (count := 8) qQ21_40 pQ21_32

private noncomputable def vQ21_24 : Nat :=
  sevenBlock! Q 2410 25 2 1 24 8 vQ21_32

private theorem pQ21_24 :
    Dense.pack ((Q.drop 24).take 8) 2410 25 2 1 vQ21_32 = vQ21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_24 : Dense.pack (Q.drop 24) 2410 25 2 1 0 = vQ21_24 :=
  Dense.suffix (start := 24) (count := 8) qQ21_32 pQ21_24

private noncomputable def vQ21_16 : Nat :=
  sevenBlock! Q 2410 25 2 1 16 8 vQ21_24

private theorem pQ21_16 :
    Dense.pack ((Q.drop 16).take 8) 2410 25 2 1 vQ21_24 = vQ21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_16 : Dense.pack (Q.drop 16) 2410 25 2 1 0 = vQ21_16 :=
  Dense.suffix (start := 16) (count := 8) qQ21_24 pQ21_16

private noncomputable def vQ21_8 : Nat :=
  sevenBlock! Q 2410 25 2 1 8 8 vQ21_16

private theorem pQ21_8 :
    Dense.pack ((Q.drop 8).take 8) 2410 25 2 1 vQ21_16 = vQ21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_8 : Dense.pack (Q.drop 8) 2410 25 2 1 0 = vQ21_8 :=
  Dense.suffix (start := 8) (count := 8) qQ21_16 pQ21_8

private theorem pQ21_0 :
    Dense.pack (Q.take 8) 2410 25 2 1 vQ21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_0 : Dense.pack Q 2410 25 2 1 0 = result21 :=
  Dense.first (count := 8) qQ21_8 pQ21_0

private theorem check21 : Dense.widePack P 2410 25 2 1 0 = Dense.widePack Q 2410 25 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP21_0,qQ21_0]

private noncomputable def vP22_96 : Nat :=
  sevenBlock! P 2410 18 2 2 96 7 0

private theorem qP22_96 : Dense.pack (P.drop 96) 2410 18 2 2 0 = vP22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP22_84 : Nat :=
  sevenBlock! P 2410 18 2 2 84 12 vP22_96

private theorem pP22_84 :
    Dense.pack ((P.drop 84).take 12) 2410 18 2 2 vP22_96 = vP22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_84 : Dense.pack (P.drop 84) 2410 18 2 2 0 = vP22_84 :=
  Dense.suffix (start := 84) (count := 12) qP22_96 pP22_84

private noncomputable def vP22_72 : Nat :=
  sevenBlock! P 2410 18 2 2 72 12 vP22_84

private theorem pP22_72 :
    Dense.pack ((P.drop 72).take 12) 2410 18 2 2 vP22_84 = vP22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_72 : Dense.pack (P.drop 72) 2410 18 2 2 0 = vP22_72 :=
  Dense.suffix (start := 72) (count := 12) qP22_84 pP22_72

private noncomputable def vP22_60 : Nat :=
  sevenBlock! P 2410 18 2 2 60 12 vP22_72

private theorem pP22_60 :
    Dense.pack ((P.drop 60).take 12) 2410 18 2 2 vP22_72 = vP22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_60 : Dense.pack (P.drop 60) 2410 18 2 2 0 = vP22_60 :=
  Dense.suffix (start := 60) (count := 12) qP22_72 pP22_60

private noncomputable def vP22_48 : Nat :=
  sevenBlock! P 2410 18 2 2 48 12 vP22_60

private theorem pP22_48 :
    Dense.pack ((P.drop 48).take 12) 2410 18 2 2 vP22_60 = vP22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_48 : Dense.pack (P.drop 48) 2410 18 2 2 0 = vP22_48 :=
  Dense.suffix (start := 48) (count := 12) qP22_60 pP22_48

private noncomputable def vP22_36 : Nat :=
  sevenBlock! P 2410 18 2 2 36 12 vP22_48

private theorem pP22_36 :
    Dense.pack ((P.drop 36).take 12) 2410 18 2 2 vP22_48 = vP22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_36 : Dense.pack (P.drop 36) 2410 18 2 2 0 = vP22_36 :=
  Dense.suffix (start := 36) (count := 12) qP22_48 pP22_36

private noncomputable def vP22_24 : Nat :=
  sevenBlock! P 2410 18 2 2 24 12 vP22_36

private theorem pP22_24 :
    Dense.pack ((P.drop 24).take 12) 2410 18 2 2 vP22_36 = vP22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_24 : Dense.pack (P.drop 24) 2410 18 2 2 0 = vP22_24 :=
  Dense.suffix (start := 24) (count := 12) qP22_36 pP22_24

private noncomputable def vP22_12 : Nat :=
  sevenBlock! P 2410 18 2 2 12 12 vP22_24

private theorem pP22_12 :
    Dense.pack ((P.drop 12).take 12) 2410 18 2 2 vP22_24 = vP22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_12 : Dense.pack (P.drop 12) 2410 18 2 2 0 = vP22_12 :=
  Dense.suffix (start := 12) (count := 12) qP22_24 pP22_12

private noncomputable def result22 : Nat :=
  sevenBlock! P 2410 18 2 2 0 12 vP22_12

private theorem pP22_0 :
    Dense.pack (P.take 12) 2410 18 2 2 vP22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_0 : Dense.pack P 2410 18 2 2 0 = result22 :=
  Dense.first (count := 12) qP22_12 pP22_0

private noncomputable def vQ22_96 : Nat :=
  sevenBlock! Q 2410 18 2 2 96 7 0

private theorem qQ22_96 : Dense.pack (Q.drop 96) 2410 18 2 2 0 = vQ22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ22_84 : Nat :=
  sevenBlock! Q 2410 18 2 2 84 12 vQ22_96

private theorem pQ22_84 :
    Dense.pack ((Q.drop 84).take 12) 2410 18 2 2 vQ22_96 = vQ22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_84 : Dense.pack (Q.drop 84) 2410 18 2 2 0 = vQ22_84 :=
  Dense.suffix (start := 84) (count := 12) qQ22_96 pQ22_84

private noncomputable def vQ22_72 : Nat :=
  sevenBlock! Q 2410 18 2 2 72 12 vQ22_84

private theorem pQ22_72 :
    Dense.pack ((Q.drop 72).take 12) 2410 18 2 2 vQ22_84 = vQ22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_72 : Dense.pack (Q.drop 72) 2410 18 2 2 0 = vQ22_72 :=
  Dense.suffix (start := 72) (count := 12) qQ22_84 pQ22_72

private noncomputable def vQ22_60 : Nat :=
  sevenBlock! Q 2410 18 2 2 60 12 vQ22_72

private theorem pQ22_60 :
    Dense.pack ((Q.drop 60).take 12) 2410 18 2 2 vQ22_72 = vQ22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_60 : Dense.pack (Q.drop 60) 2410 18 2 2 0 = vQ22_60 :=
  Dense.suffix (start := 60) (count := 12) qQ22_72 pQ22_60

private noncomputable def vQ22_48 : Nat :=
  sevenBlock! Q 2410 18 2 2 48 12 vQ22_60

private theorem pQ22_48 :
    Dense.pack ((Q.drop 48).take 12) 2410 18 2 2 vQ22_60 = vQ22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_48 : Dense.pack (Q.drop 48) 2410 18 2 2 0 = vQ22_48 :=
  Dense.suffix (start := 48) (count := 12) qQ22_60 pQ22_48

private noncomputable def vQ22_36 : Nat :=
  sevenBlock! Q 2410 18 2 2 36 12 vQ22_48

private theorem pQ22_36 :
    Dense.pack ((Q.drop 36).take 12) 2410 18 2 2 vQ22_48 = vQ22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_36 : Dense.pack (Q.drop 36) 2410 18 2 2 0 = vQ22_36 :=
  Dense.suffix (start := 36) (count := 12) qQ22_48 pQ22_36

private noncomputable def vQ22_24 : Nat :=
  sevenBlock! Q 2410 18 2 2 24 12 vQ22_36

private theorem pQ22_24 :
    Dense.pack ((Q.drop 24).take 12) 2410 18 2 2 vQ22_36 = vQ22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_24 : Dense.pack (Q.drop 24) 2410 18 2 2 0 = vQ22_24 :=
  Dense.suffix (start := 24) (count := 12) qQ22_36 pQ22_24

private noncomputable def vQ22_12 : Nat :=
  sevenBlock! Q 2410 18 2 2 12 12 vQ22_24

private theorem pQ22_12 :
    Dense.pack ((Q.drop 12).take 12) 2410 18 2 2 vQ22_24 = vQ22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_12 : Dense.pack (Q.drop 12) 2410 18 2 2 0 = vQ22_12 :=
  Dense.suffix (start := 12) (count := 12) qQ22_24 pQ22_12

private theorem pQ22_0 :
    Dense.pack (Q.take 12) 2410 18 2 2 vQ22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_0 : Dense.pack Q 2410 18 2 2 0 = result22 :=
  Dense.first (count := 12) qQ22_12 pQ22_0

private theorem check22 : Dense.widePack P 2410 18 2 2 0 = Dense.widePack Q 2410 18 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP22_0,qQ22_0]

private noncomputable def vP23_96 : Nat :=
  sevenBlock! P 2410 18 2 3 96 7 0

private theorem qP23_96 : Dense.pack (P.drop 96) 2410 18 2 3 0 = vP23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP23_84 : Nat :=
  sevenBlock! P 2410 18 2 3 84 12 vP23_96

private theorem pP23_84 :
    Dense.pack ((P.drop 84).take 12) 2410 18 2 3 vP23_96 = vP23_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_84 : Dense.pack (P.drop 84) 2410 18 2 3 0 = vP23_84 :=
  Dense.suffix (start := 84) (count := 12) qP23_96 pP23_84

private noncomputable def vP23_72 : Nat :=
  sevenBlock! P 2410 18 2 3 72 12 vP23_84

private theorem pP23_72 :
    Dense.pack ((P.drop 72).take 12) 2410 18 2 3 vP23_84 = vP23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_72 : Dense.pack (P.drop 72) 2410 18 2 3 0 = vP23_72 :=
  Dense.suffix (start := 72) (count := 12) qP23_84 pP23_72

private noncomputable def vP23_60 : Nat :=
  sevenBlock! P 2410 18 2 3 60 12 vP23_72

private theorem pP23_60 :
    Dense.pack ((P.drop 60).take 12) 2410 18 2 3 vP23_72 = vP23_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_60 : Dense.pack (P.drop 60) 2410 18 2 3 0 = vP23_60 :=
  Dense.suffix (start := 60) (count := 12) qP23_72 pP23_60

private noncomputable def vP23_48 : Nat :=
  sevenBlock! P 2410 18 2 3 48 12 vP23_60

private theorem pP23_48 :
    Dense.pack ((P.drop 48).take 12) 2410 18 2 3 vP23_60 = vP23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_48 : Dense.pack (P.drop 48) 2410 18 2 3 0 = vP23_48 :=
  Dense.suffix (start := 48) (count := 12) qP23_60 pP23_48

private noncomputable def vP23_36 : Nat :=
  sevenBlock! P 2410 18 2 3 36 12 vP23_48

private theorem pP23_36 :
    Dense.pack ((P.drop 36).take 12) 2410 18 2 3 vP23_48 = vP23_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_36 : Dense.pack (P.drop 36) 2410 18 2 3 0 = vP23_36 :=
  Dense.suffix (start := 36) (count := 12) qP23_48 pP23_36

private noncomputable def vP23_24 : Nat :=
  sevenBlock! P 2410 18 2 3 24 12 vP23_36

private theorem pP23_24 :
    Dense.pack ((P.drop 24).take 12) 2410 18 2 3 vP23_36 = vP23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_24 : Dense.pack (P.drop 24) 2410 18 2 3 0 = vP23_24 :=
  Dense.suffix (start := 24) (count := 12) qP23_36 pP23_24

private noncomputable def vP23_12 : Nat :=
  sevenBlock! P 2410 18 2 3 12 12 vP23_24

private theorem pP23_12 :
    Dense.pack ((P.drop 12).take 12) 2410 18 2 3 vP23_24 = vP23_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_12 : Dense.pack (P.drop 12) 2410 18 2 3 0 = vP23_12 :=
  Dense.suffix (start := 12) (count := 12) qP23_24 pP23_12

private noncomputable def result23 : Nat :=
  sevenBlock! P 2410 18 2 3 0 12 vP23_12

private theorem pP23_0 :
    Dense.pack (P.take 12) 2410 18 2 3 vP23_12 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_0 : Dense.pack P 2410 18 2 3 0 = result23 :=
  Dense.first (count := 12) qP23_12 pP23_0

private noncomputable def vQ23_96 : Nat :=
  sevenBlock! Q 2410 18 2 3 96 7 0

private theorem qQ23_96 : Dense.pack (Q.drop 96) 2410 18 2 3 0 = vQ23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ23_84 : Nat :=
  sevenBlock! Q 2410 18 2 3 84 12 vQ23_96

private theorem pQ23_84 :
    Dense.pack ((Q.drop 84).take 12) 2410 18 2 3 vQ23_96 = vQ23_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_84 : Dense.pack (Q.drop 84) 2410 18 2 3 0 = vQ23_84 :=
  Dense.suffix (start := 84) (count := 12) qQ23_96 pQ23_84

private noncomputable def vQ23_72 : Nat :=
  sevenBlock! Q 2410 18 2 3 72 12 vQ23_84

private theorem pQ23_72 :
    Dense.pack ((Q.drop 72).take 12) 2410 18 2 3 vQ23_84 = vQ23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_72 : Dense.pack (Q.drop 72) 2410 18 2 3 0 = vQ23_72 :=
  Dense.suffix (start := 72) (count := 12) qQ23_84 pQ23_72

private noncomputable def vQ23_60 : Nat :=
  sevenBlock! Q 2410 18 2 3 60 12 vQ23_72

private theorem pQ23_60 :
    Dense.pack ((Q.drop 60).take 12) 2410 18 2 3 vQ23_72 = vQ23_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_60 : Dense.pack (Q.drop 60) 2410 18 2 3 0 = vQ23_60 :=
  Dense.suffix (start := 60) (count := 12) qQ23_72 pQ23_60

private noncomputable def vQ23_48 : Nat :=
  sevenBlock! Q 2410 18 2 3 48 12 vQ23_60

private theorem pQ23_48 :
    Dense.pack ((Q.drop 48).take 12) 2410 18 2 3 vQ23_60 = vQ23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_48 : Dense.pack (Q.drop 48) 2410 18 2 3 0 = vQ23_48 :=
  Dense.suffix (start := 48) (count := 12) qQ23_60 pQ23_48

private noncomputable def vQ23_36 : Nat :=
  sevenBlock! Q 2410 18 2 3 36 12 vQ23_48

private theorem pQ23_36 :
    Dense.pack ((Q.drop 36).take 12) 2410 18 2 3 vQ23_48 = vQ23_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_36 : Dense.pack (Q.drop 36) 2410 18 2 3 0 = vQ23_36 :=
  Dense.suffix (start := 36) (count := 12) qQ23_48 pQ23_36

private noncomputable def vQ23_24 : Nat :=
  sevenBlock! Q 2410 18 2 3 24 12 vQ23_36

private theorem pQ23_24 :
    Dense.pack ((Q.drop 24).take 12) 2410 18 2 3 vQ23_36 = vQ23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_24 : Dense.pack (Q.drop 24) 2410 18 2 3 0 = vQ23_24 :=
  Dense.suffix (start := 24) (count := 12) qQ23_36 pQ23_24

private noncomputable def vQ23_12 : Nat :=
  sevenBlock! Q 2410 18 2 3 12 12 vQ23_24

private theorem pQ23_12 :
    Dense.pack ((Q.drop 12).take 12) 2410 18 2 3 vQ23_24 = vQ23_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_12 : Dense.pack (Q.drop 12) 2410 18 2 3 0 = vQ23_12 :=
  Dense.suffix (start := 12) (count := 12) qQ23_24 pQ23_12

private theorem pQ23_0 :
    Dense.pack (Q.take 12) 2410 18 2 3 vQ23_12 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_0 : Dense.pack Q 2410 18 2 3 0 = result23 :=
  Dense.first (count := 12) qQ23_12 pQ23_0

private theorem check23 : Dense.widePack P 2410 18 2 3 0 = Dense.widePack Q 2410 18 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP23_0,qQ23_0]

private theorem check24 : Dense.widePack P 2410 11 2 4 0 = Dense.widePack Q 2410 11 2 4 0 := by
  decide +kernel

private noncomputable def vP25_96 : Nat :=
  sevenBlock! P 2410 16 2 5 96 7 0

private theorem qP25_96 : Dense.pack (P.drop 96) 2410 16 2 5 0 = vP25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP25_84 : Nat :=
  sevenBlock! P 2410 16 2 5 84 12 vP25_96

private theorem pP25_84 :
    Dense.pack ((P.drop 84).take 12) 2410 16 2 5 vP25_96 = vP25_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_84 : Dense.pack (P.drop 84) 2410 16 2 5 0 = vP25_84 :=
  Dense.suffix (start := 84) (count := 12) qP25_96 pP25_84

private noncomputable def vP25_72 : Nat :=
  sevenBlock! P 2410 16 2 5 72 12 vP25_84

private theorem pP25_72 :
    Dense.pack ((P.drop 72).take 12) 2410 16 2 5 vP25_84 = vP25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_72 : Dense.pack (P.drop 72) 2410 16 2 5 0 = vP25_72 :=
  Dense.suffix (start := 72) (count := 12) qP25_84 pP25_72

private noncomputable def vP25_60 : Nat :=
  sevenBlock! P 2410 16 2 5 60 12 vP25_72

private theorem pP25_60 :
    Dense.pack ((P.drop 60).take 12) 2410 16 2 5 vP25_72 = vP25_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_60 : Dense.pack (P.drop 60) 2410 16 2 5 0 = vP25_60 :=
  Dense.suffix (start := 60) (count := 12) qP25_72 pP25_60

private noncomputable def vP25_48 : Nat :=
  sevenBlock! P 2410 16 2 5 48 12 vP25_60

private theorem pP25_48 :
    Dense.pack ((P.drop 48).take 12) 2410 16 2 5 vP25_60 = vP25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_48 : Dense.pack (P.drop 48) 2410 16 2 5 0 = vP25_48 :=
  Dense.suffix (start := 48) (count := 12) qP25_60 pP25_48

private noncomputable def vP25_36 : Nat :=
  sevenBlock! P 2410 16 2 5 36 12 vP25_48

private theorem pP25_36 :
    Dense.pack ((P.drop 36).take 12) 2410 16 2 5 vP25_48 = vP25_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_36 : Dense.pack (P.drop 36) 2410 16 2 5 0 = vP25_36 :=
  Dense.suffix (start := 36) (count := 12) qP25_48 pP25_36

private noncomputable def vP25_24 : Nat :=
  sevenBlock! P 2410 16 2 5 24 12 vP25_36

private theorem pP25_24 :
    Dense.pack ((P.drop 24).take 12) 2410 16 2 5 vP25_36 = vP25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_24 : Dense.pack (P.drop 24) 2410 16 2 5 0 = vP25_24 :=
  Dense.suffix (start := 24) (count := 12) qP25_36 pP25_24

private noncomputable def vP25_12 : Nat :=
  sevenBlock! P 2410 16 2 5 12 12 vP25_24

private theorem pP25_12 :
    Dense.pack ((P.drop 12).take 12) 2410 16 2 5 vP25_24 = vP25_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_12 : Dense.pack (P.drop 12) 2410 16 2 5 0 = vP25_12 :=
  Dense.suffix (start := 12) (count := 12) qP25_24 pP25_12

private noncomputable def result25 : Nat :=
  sevenBlock! P 2410 16 2 5 0 12 vP25_12

private theorem pP25_0 :
    Dense.pack (P.take 12) 2410 16 2 5 vP25_12 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_0 : Dense.pack P 2410 16 2 5 0 = result25 :=
  Dense.first (count := 12) qP25_12 pP25_0

private noncomputable def vQ25_96 : Nat :=
  sevenBlock! Q 2410 16 2 5 96 7 0

private theorem qQ25_96 : Dense.pack (Q.drop 96) 2410 16 2 5 0 = vQ25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ25_84 : Nat :=
  sevenBlock! Q 2410 16 2 5 84 12 vQ25_96

private theorem pQ25_84 :
    Dense.pack ((Q.drop 84).take 12) 2410 16 2 5 vQ25_96 = vQ25_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_84 : Dense.pack (Q.drop 84) 2410 16 2 5 0 = vQ25_84 :=
  Dense.suffix (start := 84) (count := 12) qQ25_96 pQ25_84

private noncomputable def vQ25_72 : Nat :=
  sevenBlock! Q 2410 16 2 5 72 12 vQ25_84

private theorem pQ25_72 :
    Dense.pack ((Q.drop 72).take 12) 2410 16 2 5 vQ25_84 = vQ25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_72 : Dense.pack (Q.drop 72) 2410 16 2 5 0 = vQ25_72 :=
  Dense.suffix (start := 72) (count := 12) qQ25_84 pQ25_72

private noncomputable def vQ25_60 : Nat :=
  sevenBlock! Q 2410 16 2 5 60 12 vQ25_72

private theorem pQ25_60 :
    Dense.pack ((Q.drop 60).take 12) 2410 16 2 5 vQ25_72 = vQ25_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_60 : Dense.pack (Q.drop 60) 2410 16 2 5 0 = vQ25_60 :=
  Dense.suffix (start := 60) (count := 12) qQ25_72 pQ25_60

private noncomputable def vQ25_48 : Nat :=
  sevenBlock! Q 2410 16 2 5 48 12 vQ25_60

private theorem pQ25_48 :
    Dense.pack ((Q.drop 48).take 12) 2410 16 2 5 vQ25_60 = vQ25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_48 : Dense.pack (Q.drop 48) 2410 16 2 5 0 = vQ25_48 :=
  Dense.suffix (start := 48) (count := 12) qQ25_60 pQ25_48

private noncomputable def vQ25_36 : Nat :=
  sevenBlock! Q 2410 16 2 5 36 12 vQ25_48

private theorem pQ25_36 :
    Dense.pack ((Q.drop 36).take 12) 2410 16 2 5 vQ25_48 = vQ25_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_36 : Dense.pack (Q.drop 36) 2410 16 2 5 0 = vQ25_36 :=
  Dense.suffix (start := 36) (count := 12) qQ25_48 pQ25_36

private noncomputable def vQ25_24 : Nat :=
  sevenBlock! Q 2410 16 2 5 24 12 vQ25_36

private theorem pQ25_24 :
    Dense.pack ((Q.drop 24).take 12) 2410 16 2 5 vQ25_36 = vQ25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_24 : Dense.pack (Q.drop 24) 2410 16 2 5 0 = vQ25_24 :=
  Dense.suffix (start := 24) (count := 12) qQ25_36 pQ25_24

private noncomputable def vQ25_12 : Nat :=
  sevenBlock! Q 2410 16 2 5 12 12 vQ25_24

private theorem pQ25_12 :
    Dense.pack ((Q.drop 12).take 12) 2410 16 2 5 vQ25_24 = vQ25_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_12 : Dense.pack (Q.drop 12) 2410 16 2 5 0 = vQ25_12 :=
  Dense.suffix (start := 12) (count := 12) qQ25_24 pQ25_12

private theorem pQ25_0 :
    Dense.pack (Q.take 12) 2410 16 2 5 vQ25_12 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_0 : Dense.pack Q 2410 16 2 5 0 = result25 :=
  Dense.first (count := 12) qQ25_12 pQ25_0

private theorem check25 : Dense.widePack P 2410 16 2 5 0 = Dense.widePack Q 2410 16 2 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP25_0,qQ25_0]

theorem rowB2 : Signed.testRow P Q 2410 m axis 2 = true := by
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

end Erdos699.Peaks.Eight.Sides1620.P102
