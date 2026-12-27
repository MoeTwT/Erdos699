module

public import Erdos699.EightEarlySides1620Poly102BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1620.P102
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP40_96 : Nat :=
  sevenBlock! P 2410 22 4 0 96 7 0

private theorem qP40_96 : Dense.pack (P.drop 96) 2410 22 4 0 0 = vP40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP40_88 : Nat :=
  sevenBlock! P 2410 22 4 0 88 8 vP40_96

private theorem pP40_88 :
    Dense.pack ((P.drop 88).take 8) 2410 22 4 0 vP40_96 = vP40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_88 : Dense.pack (P.drop 88) 2410 22 4 0 0 = vP40_88 :=
  Dense.suffix (start := 88) (count := 8) qP40_96 pP40_88

private noncomputable def vP40_80 : Nat :=
  sevenBlock! P 2410 22 4 0 80 8 vP40_88

private theorem pP40_80 :
    Dense.pack ((P.drop 80).take 8) 2410 22 4 0 vP40_88 = vP40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_80 : Dense.pack (P.drop 80) 2410 22 4 0 0 = vP40_80 :=
  Dense.suffix (start := 80) (count := 8) qP40_88 pP40_80

private noncomputable def vP40_72 : Nat :=
  sevenBlock! P 2410 22 4 0 72 8 vP40_80

private theorem pP40_72 :
    Dense.pack ((P.drop 72).take 8) 2410 22 4 0 vP40_80 = vP40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_72 : Dense.pack (P.drop 72) 2410 22 4 0 0 = vP40_72 :=
  Dense.suffix (start := 72) (count := 8) qP40_80 pP40_72

private noncomputable def vP40_64 : Nat :=
  sevenBlock! P 2410 22 4 0 64 8 vP40_72

private theorem pP40_64 :
    Dense.pack ((P.drop 64).take 8) 2410 22 4 0 vP40_72 = vP40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_64 : Dense.pack (P.drop 64) 2410 22 4 0 0 = vP40_64 :=
  Dense.suffix (start := 64) (count := 8) qP40_72 pP40_64

private noncomputable def vP40_56 : Nat :=
  sevenBlock! P 2410 22 4 0 56 8 vP40_64

private theorem pP40_56 :
    Dense.pack ((P.drop 56).take 8) 2410 22 4 0 vP40_64 = vP40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_56 : Dense.pack (P.drop 56) 2410 22 4 0 0 = vP40_56 :=
  Dense.suffix (start := 56) (count := 8) qP40_64 pP40_56

private noncomputable def vP40_48 : Nat :=
  sevenBlock! P 2410 22 4 0 48 8 vP40_56

private theorem pP40_48 :
    Dense.pack ((P.drop 48).take 8) 2410 22 4 0 vP40_56 = vP40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_48 : Dense.pack (P.drop 48) 2410 22 4 0 0 = vP40_48 :=
  Dense.suffix (start := 48) (count := 8) qP40_56 pP40_48

private noncomputable def vP40_40 : Nat :=
  sevenBlock! P 2410 22 4 0 40 8 vP40_48

private theorem pP40_40 :
    Dense.pack ((P.drop 40).take 8) 2410 22 4 0 vP40_48 = vP40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_40 : Dense.pack (P.drop 40) 2410 22 4 0 0 = vP40_40 :=
  Dense.suffix (start := 40) (count := 8) qP40_48 pP40_40

private noncomputable def vP40_32 : Nat :=
  sevenBlock! P 2410 22 4 0 32 8 vP40_40

private theorem pP40_32 :
    Dense.pack ((P.drop 32).take 8) 2410 22 4 0 vP40_40 = vP40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_32 : Dense.pack (P.drop 32) 2410 22 4 0 0 = vP40_32 :=
  Dense.suffix (start := 32) (count := 8) qP40_40 pP40_32

private noncomputable def vP40_24 : Nat :=
  sevenBlock! P 2410 22 4 0 24 8 vP40_32

private theorem pP40_24 :
    Dense.pack ((P.drop 24).take 8) 2410 22 4 0 vP40_32 = vP40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_24 : Dense.pack (P.drop 24) 2410 22 4 0 0 = vP40_24 :=
  Dense.suffix (start := 24) (count := 8) qP40_32 pP40_24

private noncomputable def vP40_16 : Nat :=
  sevenBlock! P 2410 22 4 0 16 8 vP40_24

private theorem pP40_16 :
    Dense.pack ((P.drop 16).take 8) 2410 22 4 0 vP40_24 = vP40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_16 : Dense.pack (P.drop 16) 2410 22 4 0 0 = vP40_16 :=
  Dense.suffix (start := 16) (count := 8) qP40_24 pP40_16

private noncomputable def vP40_8 : Nat :=
  sevenBlock! P 2410 22 4 0 8 8 vP40_16

private theorem pP40_8 :
    Dense.pack ((P.drop 8).take 8) 2410 22 4 0 vP40_16 = vP40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_8 : Dense.pack (P.drop 8) 2410 22 4 0 0 = vP40_8 :=
  Dense.suffix (start := 8) (count := 8) qP40_16 pP40_8

private noncomputable def result40 : Nat :=
  sevenBlock! P 2410 22 4 0 0 8 vP40_8

private theorem pP40_0 :
    Dense.pack (P.take 8) 2410 22 4 0 vP40_8 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_0 : Dense.pack P 2410 22 4 0 0 = result40 :=
  Dense.first (count := 8) qP40_8 pP40_0

private noncomputable def vQ40_96 : Nat :=
  sevenBlock! Q 2410 22 4 0 96 7 0

private theorem qQ40_96 : Dense.pack (Q.drop 96) 2410 22 4 0 0 = vQ40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ40_88 : Nat :=
  sevenBlock! Q 2410 22 4 0 88 8 vQ40_96

private theorem pQ40_88 :
    Dense.pack ((Q.drop 88).take 8) 2410 22 4 0 vQ40_96 = vQ40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_88 : Dense.pack (Q.drop 88) 2410 22 4 0 0 = vQ40_88 :=
  Dense.suffix (start := 88) (count := 8) qQ40_96 pQ40_88

private noncomputable def vQ40_80 : Nat :=
  sevenBlock! Q 2410 22 4 0 80 8 vQ40_88

private theorem pQ40_80 :
    Dense.pack ((Q.drop 80).take 8) 2410 22 4 0 vQ40_88 = vQ40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_80 : Dense.pack (Q.drop 80) 2410 22 4 0 0 = vQ40_80 :=
  Dense.suffix (start := 80) (count := 8) qQ40_88 pQ40_80

private noncomputable def vQ40_72 : Nat :=
  sevenBlock! Q 2410 22 4 0 72 8 vQ40_80

private theorem pQ40_72 :
    Dense.pack ((Q.drop 72).take 8) 2410 22 4 0 vQ40_80 = vQ40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_72 : Dense.pack (Q.drop 72) 2410 22 4 0 0 = vQ40_72 :=
  Dense.suffix (start := 72) (count := 8) qQ40_80 pQ40_72

private noncomputable def vQ40_64 : Nat :=
  sevenBlock! Q 2410 22 4 0 64 8 vQ40_72

private theorem pQ40_64 :
    Dense.pack ((Q.drop 64).take 8) 2410 22 4 0 vQ40_72 = vQ40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_64 : Dense.pack (Q.drop 64) 2410 22 4 0 0 = vQ40_64 :=
  Dense.suffix (start := 64) (count := 8) qQ40_72 pQ40_64

private noncomputable def vQ40_56 : Nat :=
  sevenBlock! Q 2410 22 4 0 56 8 vQ40_64

private theorem pQ40_56 :
    Dense.pack ((Q.drop 56).take 8) 2410 22 4 0 vQ40_64 = vQ40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_56 : Dense.pack (Q.drop 56) 2410 22 4 0 0 = vQ40_56 :=
  Dense.suffix (start := 56) (count := 8) qQ40_64 pQ40_56

private noncomputable def vQ40_48 : Nat :=
  sevenBlock! Q 2410 22 4 0 48 8 vQ40_56

private theorem pQ40_48 :
    Dense.pack ((Q.drop 48).take 8) 2410 22 4 0 vQ40_56 = vQ40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_48 : Dense.pack (Q.drop 48) 2410 22 4 0 0 = vQ40_48 :=
  Dense.suffix (start := 48) (count := 8) qQ40_56 pQ40_48

private noncomputable def vQ40_40 : Nat :=
  sevenBlock! Q 2410 22 4 0 40 8 vQ40_48

private theorem pQ40_40 :
    Dense.pack ((Q.drop 40).take 8) 2410 22 4 0 vQ40_48 = vQ40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_40 : Dense.pack (Q.drop 40) 2410 22 4 0 0 = vQ40_40 :=
  Dense.suffix (start := 40) (count := 8) qQ40_48 pQ40_40

private noncomputable def vQ40_32 : Nat :=
  sevenBlock! Q 2410 22 4 0 32 8 vQ40_40

private theorem pQ40_32 :
    Dense.pack ((Q.drop 32).take 8) 2410 22 4 0 vQ40_40 = vQ40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_32 : Dense.pack (Q.drop 32) 2410 22 4 0 0 = vQ40_32 :=
  Dense.suffix (start := 32) (count := 8) qQ40_40 pQ40_32

private noncomputable def vQ40_24 : Nat :=
  sevenBlock! Q 2410 22 4 0 24 8 vQ40_32

private theorem pQ40_24 :
    Dense.pack ((Q.drop 24).take 8) 2410 22 4 0 vQ40_32 = vQ40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_24 : Dense.pack (Q.drop 24) 2410 22 4 0 0 = vQ40_24 :=
  Dense.suffix (start := 24) (count := 8) qQ40_32 pQ40_24

private noncomputable def vQ40_16 : Nat :=
  sevenBlock! Q 2410 22 4 0 16 8 vQ40_24

private theorem pQ40_16 :
    Dense.pack ((Q.drop 16).take 8) 2410 22 4 0 vQ40_24 = vQ40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_16 : Dense.pack (Q.drop 16) 2410 22 4 0 0 = vQ40_16 :=
  Dense.suffix (start := 16) (count := 8) qQ40_24 pQ40_16

private noncomputable def vQ40_8 : Nat :=
  sevenBlock! Q 2410 22 4 0 8 8 vQ40_16

private theorem pQ40_8 :
    Dense.pack ((Q.drop 8).take 8) 2410 22 4 0 vQ40_16 = vQ40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_8 : Dense.pack (Q.drop 8) 2410 22 4 0 0 = vQ40_8 :=
  Dense.suffix (start := 8) (count := 8) qQ40_16 pQ40_8

private theorem pQ40_0 :
    Dense.pack (Q.take 8) 2410 22 4 0 vQ40_8 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_0 : Dense.pack Q 2410 22 4 0 0 = result40 :=
  Dense.first (count := 8) qQ40_8 pQ40_0

private theorem check40 : Dense.widePack P 2410 22 4 0 0 = Dense.widePack Q 2410 22 4 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP40_0,qQ40_0]

private noncomputable def vP41_96 : Nat :=
  sevenBlock! P 2410 23 4 1 96 7 0

private theorem qP41_96 : Dense.pack (P.drop 96) 2410 23 4 1 0 = vP41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP41_88 : Nat :=
  sevenBlock! P 2410 23 4 1 88 8 vP41_96

private theorem pP41_88 :
    Dense.pack ((P.drop 88).take 8) 2410 23 4 1 vP41_96 = vP41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_88 : Dense.pack (P.drop 88) 2410 23 4 1 0 = vP41_88 :=
  Dense.suffix (start := 88) (count := 8) qP41_96 pP41_88

private noncomputable def vP41_80 : Nat :=
  sevenBlock! P 2410 23 4 1 80 8 vP41_88

private theorem pP41_80 :
    Dense.pack ((P.drop 80).take 8) 2410 23 4 1 vP41_88 = vP41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_80 : Dense.pack (P.drop 80) 2410 23 4 1 0 = vP41_80 :=
  Dense.suffix (start := 80) (count := 8) qP41_88 pP41_80

private noncomputable def vP41_72 : Nat :=
  sevenBlock! P 2410 23 4 1 72 8 vP41_80

private theorem pP41_72 :
    Dense.pack ((P.drop 72).take 8) 2410 23 4 1 vP41_80 = vP41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_72 : Dense.pack (P.drop 72) 2410 23 4 1 0 = vP41_72 :=
  Dense.suffix (start := 72) (count := 8) qP41_80 pP41_72

private noncomputable def vP41_64 : Nat :=
  sevenBlock! P 2410 23 4 1 64 8 vP41_72

private theorem pP41_64 :
    Dense.pack ((P.drop 64).take 8) 2410 23 4 1 vP41_72 = vP41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_64 : Dense.pack (P.drop 64) 2410 23 4 1 0 = vP41_64 :=
  Dense.suffix (start := 64) (count := 8) qP41_72 pP41_64

private noncomputable def vP41_56 : Nat :=
  sevenBlock! P 2410 23 4 1 56 8 vP41_64

private theorem pP41_56 :
    Dense.pack ((P.drop 56).take 8) 2410 23 4 1 vP41_64 = vP41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_56 : Dense.pack (P.drop 56) 2410 23 4 1 0 = vP41_56 :=
  Dense.suffix (start := 56) (count := 8) qP41_64 pP41_56

private noncomputable def vP41_48 : Nat :=
  sevenBlock! P 2410 23 4 1 48 8 vP41_56

private theorem pP41_48 :
    Dense.pack ((P.drop 48).take 8) 2410 23 4 1 vP41_56 = vP41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_48 : Dense.pack (P.drop 48) 2410 23 4 1 0 = vP41_48 :=
  Dense.suffix (start := 48) (count := 8) qP41_56 pP41_48

private noncomputable def vP41_40 : Nat :=
  sevenBlock! P 2410 23 4 1 40 8 vP41_48

private theorem pP41_40 :
    Dense.pack ((P.drop 40).take 8) 2410 23 4 1 vP41_48 = vP41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_40 : Dense.pack (P.drop 40) 2410 23 4 1 0 = vP41_40 :=
  Dense.suffix (start := 40) (count := 8) qP41_48 pP41_40

private noncomputable def vP41_32 : Nat :=
  sevenBlock! P 2410 23 4 1 32 8 vP41_40

private theorem pP41_32 :
    Dense.pack ((P.drop 32).take 8) 2410 23 4 1 vP41_40 = vP41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_32 : Dense.pack (P.drop 32) 2410 23 4 1 0 = vP41_32 :=
  Dense.suffix (start := 32) (count := 8) qP41_40 pP41_32

private noncomputable def vP41_24 : Nat :=
  sevenBlock! P 2410 23 4 1 24 8 vP41_32

private theorem pP41_24 :
    Dense.pack ((P.drop 24).take 8) 2410 23 4 1 vP41_32 = vP41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_24 : Dense.pack (P.drop 24) 2410 23 4 1 0 = vP41_24 :=
  Dense.suffix (start := 24) (count := 8) qP41_32 pP41_24

private noncomputable def vP41_16 : Nat :=
  sevenBlock! P 2410 23 4 1 16 8 vP41_24

private theorem pP41_16 :
    Dense.pack ((P.drop 16).take 8) 2410 23 4 1 vP41_24 = vP41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_16 : Dense.pack (P.drop 16) 2410 23 4 1 0 = vP41_16 :=
  Dense.suffix (start := 16) (count := 8) qP41_24 pP41_16

private noncomputable def vP41_8 : Nat :=
  sevenBlock! P 2410 23 4 1 8 8 vP41_16

private theorem pP41_8 :
    Dense.pack ((P.drop 8).take 8) 2410 23 4 1 vP41_16 = vP41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_8 : Dense.pack (P.drop 8) 2410 23 4 1 0 = vP41_8 :=
  Dense.suffix (start := 8) (count := 8) qP41_16 pP41_8

private noncomputable def result41 : Nat :=
  sevenBlock! P 2410 23 4 1 0 8 vP41_8

private theorem pP41_0 :
    Dense.pack (P.take 8) 2410 23 4 1 vP41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_0 : Dense.pack P 2410 23 4 1 0 = result41 :=
  Dense.first (count := 8) qP41_8 pP41_0

private noncomputable def vQ41_96 : Nat :=
  sevenBlock! Q 2410 23 4 1 96 7 0

private theorem qQ41_96 : Dense.pack (Q.drop 96) 2410 23 4 1 0 = vQ41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ41_88 : Nat :=
  sevenBlock! Q 2410 23 4 1 88 8 vQ41_96

private theorem pQ41_88 :
    Dense.pack ((Q.drop 88).take 8) 2410 23 4 1 vQ41_96 = vQ41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_88 : Dense.pack (Q.drop 88) 2410 23 4 1 0 = vQ41_88 :=
  Dense.suffix (start := 88) (count := 8) qQ41_96 pQ41_88

private noncomputable def vQ41_80 : Nat :=
  sevenBlock! Q 2410 23 4 1 80 8 vQ41_88

private theorem pQ41_80 :
    Dense.pack ((Q.drop 80).take 8) 2410 23 4 1 vQ41_88 = vQ41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_80 : Dense.pack (Q.drop 80) 2410 23 4 1 0 = vQ41_80 :=
  Dense.suffix (start := 80) (count := 8) qQ41_88 pQ41_80

private noncomputable def vQ41_72 : Nat :=
  sevenBlock! Q 2410 23 4 1 72 8 vQ41_80

private theorem pQ41_72 :
    Dense.pack ((Q.drop 72).take 8) 2410 23 4 1 vQ41_80 = vQ41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_72 : Dense.pack (Q.drop 72) 2410 23 4 1 0 = vQ41_72 :=
  Dense.suffix (start := 72) (count := 8) qQ41_80 pQ41_72

private noncomputable def vQ41_64 : Nat :=
  sevenBlock! Q 2410 23 4 1 64 8 vQ41_72

private theorem pQ41_64 :
    Dense.pack ((Q.drop 64).take 8) 2410 23 4 1 vQ41_72 = vQ41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_64 : Dense.pack (Q.drop 64) 2410 23 4 1 0 = vQ41_64 :=
  Dense.suffix (start := 64) (count := 8) qQ41_72 pQ41_64

private noncomputable def vQ41_56 : Nat :=
  sevenBlock! Q 2410 23 4 1 56 8 vQ41_64

private theorem pQ41_56 :
    Dense.pack ((Q.drop 56).take 8) 2410 23 4 1 vQ41_64 = vQ41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_56 : Dense.pack (Q.drop 56) 2410 23 4 1 0 = vQ41_56 :=
  Dense.suffix (start := 56) (count := 8) qQ41_64 pQ41_56

private noncomputable def vQ41_48 : Nat :=
  sevenBlock! Q 2410 23 4 1 48 8 vQ41_56

private theorem pQ41_48 :
    Dense.pack ((Q.drop 48).take 8) 2410 23 4 1 vQ41_56 = vQ41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_48 : Dense.pack (Q.drop 48) 2410 23 4 1 0 = vQ41_48 :=
  Dense.suffix (start := 48) (count := 8) qQ41_56 pQ41_48

private noncomputable def vQ41_40 : Nat :=
  sevenBlock! Q 2410 23 4 1 40 8 vQ41_48

private theorem pQ41_40 :
    Dense.pack ((Q.drop 40).take 8) 2410 23 4 1 vQ41_48 = vQ41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_40 : Dense.pack (Q.drop 40) 2410 23 4 1 0 = vQ41_40 :=
  Dense.suffix (start := 40) (count := 8) qQ41_48 pQ41_40

private noncomputable def vQ41_32 : Nat :=
  sevenBlock! Q 2410 23 4 1 32 8 vQ41_40

private theorem pQ41_32 :
    Dense.pack ((Q.drop 32).take 8) 2410 23 4 1 vQ41_40 = vQ41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_32 : Dense.pack (Q.drop 32) 2410 23 4 1 0 = vQ41_32 :=
  Dense.suffix (start := 32) (count := 8) qQ41_40 pQ41_32

private noncomputable def vQ41_24 : Nat :=
  sevenBlock! Q 2410 23 4 1 24 8 vQ41_32

private theorem pQ41_24 :
    Dense.pack ((Q.drop 24).take 8) 2410 23 4 1 vQ41_32 = vQ41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_24 : Dense.pack (Q.drop 24) 2410 23 4 1 0 = vQ41_24 :=
  Dense.suffix (start := 24) (count := 8) qQ41_32 pQ41_24

private noncomputable def vQ41_16 : Nat :=
  sevenBlock! Q 2410 23 4 1 16 8 vQ41_24

private theorem pQ41_16 :
    Dense.pack ((Q.drop 16).take 8) 2410 23 4 1 vQ41_24 = vQ41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_16 : Dense.pack (Q.drop 16) 2410 23 4 1 0 = vQ41_16 :=
  Dense.suffix (start := 16) (count := 8) qQ41_24 pQ41_16

private noncomputable def vQ41_8 : Nat :=
  sevenBlock! Q 2410 23 4 1 8 8 vQ41_16

private theorem pQ41_8 :
    Dense.pack ((Q.drop 8).take 8) 2410 23 4 1 vQ41_16 = vQ41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_8 : Dense.pack (Q.drop 8) 2410 23 4 1 0 = vQ41_8 :=
  Dense.suffix (start := 8) (count := 8) qQ41_16 pQ41_8

private theorem pQ41_0 :
    Dense.pack (Q.take 8) 2410 23 4 1 vQ41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_0 : Dense.pack Q 2410 23 4 1 0 = result41 :=
  Dense.first (count := 8) qQ41_8 pQ41_0

private theorem check41 : Dense.widePack P 2410 23 4 1 0 = Dense.widePack Q 2410 23 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP41_0,qQ41_0]

private theorem check42 : Dense.widePack P 2410 11 4 2 0 = Dense.widePack Q 2410 11 4 2 0 := by
  decide +kernel

private noncomputable def vP43_96 : Nat :=
  sevenBlock! P 2410 29 4 3 96 7 0

private theorem qP43_96 : Dense.pack (P.drop 96) 2410 29 4 3 0 = vP43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP43_88 : Nat :=
  sevenBlock! P 2410 29 4 3 88 8 vP43_96

private theorem pP43_88 :
    Dense.pack ((P.drop 88).take 8) 2410 29 4 3 vP43_96 = vP43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_88 : Dense.pack (P.drop 88) 2410 29 4 3 0 = vP43_88 :=
  Dense.suffix (start := 88) (count := 8) qP43_96 pP43_88

private noncomputable def vP43_80 : Nat :=
  sevenBlock! P 2410 29 4 3 80 8 vP43_88

private theorem pP43_80 :
    Dense.pack ((P.drop 80).take 8) 2410 29 4 3 vP43_88 = vP43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_80 : Dense.pack (P.drop 80) 2410 29 4 3 0 = vP43_80 :=
  Dense.suffix (start := 80) (count := 8) qP43_88 pP43_80

private noncomputable def vP43_72 : Nat :=
  sevenBlock! P 2410 29 4 3 72 8 vP43_80

private theorem pP43_72 :
    Dense.pack ((P.drop 72).take 8) 2410 29 4 3 vP43_80 = vP43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_72 : Dense.pack (P.drop 72) 2410 29 4 3 0 = vP43_72 :=
  Dense.suffix (start := 72) (count := 8) qP43_80 pP43_72

private noncomputable def vP43_64 : Nat :=
  sevenBlock! P 2410 29 4 3 64 8 vP43_72

private theorem pP43_64 :
    Dense.pack ((P.drop 64).take 8) 2410 29 4 3 vP43_72 = vP43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_64 : Dense.pack (P.drop 64) 2410 29 4 3 0 = vP43_64 :=
  Dense.suffix (start := 64) (count := 8) qP43_72 pP43_64

private noncomputable def vP43_56 : Nat :=
  sevenBlock! P 2410 29 4 3 56 8 vP43_64

private theorem pP43_56 :
    Dense.pack ((P.drop 56).take 8) 2410 29 4 3 vP43_64 = vP43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_56 : Dense.pack (P.drop 56) 2410 29 4 3 0 = vP43_56 :=
  Dense.suffix (start := 56) (count := 8) qP43_64 pP43_56

private noncomputable def vP43_48 : Nat :=
  sevenBlock! P 2410 29 4 3 48 8 vP43_56

private theorem pP43_48 :
    Dense.pack ((P.drop 48).take 8) 2410 29 4 3 vP43_56 = vP43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_48 : Dense.pack (P.drop 48) 2410 29 4 3 0 = vP43_48 :=
  Dense.suffix (start := 48) (count := 8) qP43_56 pP43_48

private noncomputable def vP43_40 : Nat :=
  sevenBlock! P 2410 29 4 3 40 8 vP43_48

private theorem pP43_40 :
    Dense.pack ((P.drop 40).take 8) 2410 29 4 3 vP43_48 = vP43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_40 : Dense.pack (P.drop 40) 2410 29 4 3 0 = vP43_40 :=
  Dense.suffix (start := 40) (count := 8) qP43_48 pP43_40

private noncomputable def vP43_32 : Nat :=
  sevenBlock! P 2410 29 4 3 32 8 vP43_40

private theorem pP43_32 :
    Dense.pack ((P.drop 32).take 8) 2410 29 4 3 vP43_40 = vP43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_32 : Dense.pack (P.drop 32) 2410 29 4 3 0 = vP43_32 :=
  Dense.suffix (start := 32) (count := 8) qP43_40 pP43_32

private noncomputable def vP43_24 : Nat :=
  sevenBlock! P 2410 29 4 3 24 8 vP43_32

private theorem pP43_24 :
    Dense.pack ((P.drop 24).take 8) 2410 29 4 3 vP43_32 = vP43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_24 : Dense.pack (P.drop 24) 2410 29 4 3 0 = vP43_24 :=
  Dense.suffix (start := 24) (count := 8) qP43_32 pP43_24

private noncomputable def vP43_16 : Nat :=
  sevenBlock! P 2410 29 4 3 16 8 vP43_24

private theorem pP43_16 :
    Dense.pack ((P.drop 16).take 8) 2410 29 4 3 vP43_24 = vP43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_16 : Dense.pack (P.drop 16) 2410 29 4 3 0 = vP43_16 :=
  Dense.suffix (start := 16) (count := 8) qP43_24 pP43_16

private noncomputable def vP43_8 : Nat :=
  sevenBlock! P 2410 29 4 3 8 8 vP43_16

private theorem pP43_8 :
    Dense.pack ((P.drop 8).take 8) 2410 29 4 3 vP43_16 = vP43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_8 : Dense.pack (P.drop 8) 2410 29 4 3 0 = vP43_8 :=
  Dense.suffix (start := 8) (count := 8) qP43_16 pP43_8

private noncomputable def result43 : Nat :=
  sevenBlock! P 2410 29 4 3 0 8 vP43_8

private theorem pP43_0 :
    Dense.pack (P.take 8) 2410 29 4 3 vP43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_0 : Dense.pack P 2410 29 4 3 0 = result43 :=
  Dense.first (count := 8) qP43_8 pP43_0

private noncomputable def vQ43_96 : Nat :=
  sevenBlock! Q 2410 29 4 3 96 7 0

private theorem qQ43_96 : Dense.pack (Q.drop 96) 2410 29 4 3 0 = vQ43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ43_88 : Nat :=
  sevenBlock! Q 2410 29 4 3 88 8 vQ43_96

private theorem pQ43_88 :
    Dense.pack ((Q.drop 88).take 8) 2410 29 4 3 vQ43_96 = vQ43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_88 : Dense.pack (Q.drop 88) 2410 29 4 3 0 = vQ43_88 :=
  Dense.suffix (start := 88) (count := 8) qQ43_96 pQ43_88

private noncomputable def vQ43_80 : Nat :=
  sevenBlock! Q 2410 29 4 3 80 8 vQ43_88

private theorem pQ43_80 :
    Dense.pack ((Q.drop 80).take 8) 2410 29 4 3 vQ43_88 = vQ43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_80 : Dense.pack (Q.drop 80) 2410 29 4 3 0 = vQ43_80 :=
  Dense.suffix (start := 80) (count := 8) qQ43_88 pQ43_80

private noncomputable def vQ43_72 : Nat :=
  sevenBlock! Q 2410 29 4 3 72 8 vQ43_80

private theorem pQ43_72 :
    Dense.pack ((Q.drop 72).take 8) 2410 29 4 3 vQ43_80 = vQ43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_72 : Dense.pack (Q.drop 72) 2410 29 4 3 0 = vQ43_72 :=
  Dense.suffix (start := 72) (count := 8) qQ43_80 pQ43_72

private noncomputable def vQ43_64 : Nat :=
  sevenBlock! Q 2410 29 4 3 64 8 vQ43_72

private theorem pQ43_64 :
    Dense.pack ((Q.drop 64).take 8) 2410 29 4 3 vQ43_72 = vQ43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_64 : Dense.pack (Q.drop 64) 2410 29 4 3 0 = vQ43_64 :=
  Dense.suffix (start := 64) (count := 8) qQ43_72 pQ43_64

private noncomputable def vQ43_56 : Nat :=
  sevenBlock! Q 2410 29 4 3 56 8 vQ43_64

private theorem pQ43_56 :
    Dense.pack ((Q.drop 56).take 8) 2410 29 4 3 vQ43_64 = vQ43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_56 : Dense.pack (Q.drop 56) 2410 29 4 3 0 = vQ43_56 :=
  Dense.suffix (start := 56) (count := 8) qQ43_64 pQ43_56

private noncomputable def vQ43_48 : Nat :=
  sevenBlock! Q 2410 29 4 3 48 8 vQ43_56

private theorem pQ43_48 :
    Dense.pack ((Q.drop 48).take 8) 2410 29 4 3 vQ43_56 = vQ43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_48 : Dense.pack (Q.drop 48) 2410 29 4 3 0 = vQ43_48 :=
  Dense.suffix (start := 48) (count := 8) qQ43_56 pQ43_48

private noncomputable def vQ43_40 : Nat :=
  sevenBlock! Q 2410 29 4 3 40 8 vQ43_48

private theorem pQ43_40 :
    Dense.pack ((Q.drop 40).take 8) 2410 29 4 3 vQ43_48 = vQ43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_40 : Dense.pack (Q.drop 40) 2410 29 4 3 0 = vQ43_40 :=
  Dense.suffix (start := 40) (count := 8) qQ43_48 pQ43_40

private noncomputable def vQ43_32 : Nat :=
  sevenBlock! Q 2410 29 4 3 32 8 vQ43_40

private theorem pQ43_32 :
    Dense.pack ((Q.drop 32).take 8) 2410 29 4 3 vQ43_40 = vQ43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_32 : Dense.pack (Q.drop 32) 2410 29 4 3 0 = vQ43_32 :=
  Dense.suffix (start := 32) (count := 8) qQ43_40 pQ43_32

private noncomputable def vQ43_24 : Nat :=
  sevenBlock! Q 2410 29 4 3 24 8 vQ43_32

private theorem pQ43_24 :
    Dense.pack ((Q.drop 24).take 8) 2410 29 4 3 vQ43_32 = vQ43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_24 : Dense.pack (Q.drop 24) 2410 29 4 3 0 = vQ43_24 :=
  Dense.suffix (start := 24) (count := 8) qQ43_32 pQ43_24

private noncomputable def vQ43_16 : Nat :=
  sevenBlock! Q 2410 29 4 3 16 8 vQ43_24

private theorem pQ43_16 :
    Dense.pack ((Q.drop 16).take 8) 2410 29 4 3 vQ43_24 = vQ43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_16 : Dense.pack (Q.drop 16) 2410 29 4 3 0 = vQ43_16 :=
  Dense.suffix (start := 16) (count := 8) qQ43_24 pQ43_16

private noncomputable def vQ43_8 : Nat :=
  sevenBlock! Q 2410 29 4 3 8 8 vQ43_16

private theorem pQ43_8 :
    Dense.pack ((Q.drop 8).take 8) 2410 29 4 3 vQ43_16 = vQ43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_8 : Dense.pack (Q.drop 8) 2410 29 4 3 0 = vQ43_8 :=
  Dense.suffix (start := 8) (count := 8) qQ43_16 pQ43_8

private theorem pQ43_0 :
    Dense.pack (Q.take 8) 2410 29 4 3 vQ43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_0 : Dense.pack Q 2410 29 4 3 0 = result43 :=
  Dense.first (count := 8) qQ43_8 pQ43_0

private theorem check43 : Dense.widePack P 2410 29 4 3 0 = Dense.widePack Q 2410 29 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP43_0,qQ43_0]

theorem rowB4 : Signed.testRow P Q 2410 m axis 4 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 4 := ht
  interval_cases t
  · exact Or.inr check40
  · exact Or.inr check41
  · exact Or.inr check42
  · exact Or.inr check43

end Erdos699.Peaks.Eight.Sides1620.P102
