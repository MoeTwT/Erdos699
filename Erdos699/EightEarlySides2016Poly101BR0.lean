module

public import Erdos699.EightEarlySides2016Poly101BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 0 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides2016.P101
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP00_96 : Nat :=
  sevenBlock! P 2831 29 0 0 96 6 0

private theorem qP00_96 : Dense.pack (P.drop 96) 2831 29 0 0 0 = vP00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP00_88 : Nat :=
  sevenBlock! P 2831 29 0 0 88 8 vP00_96

private theorem pP00_88 :
    Dense.pack ((P.drop 88).take 8) 2831 29 0 0 vP00_96 = vP00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_88 : Dense.pack (P.drop 88) 2831 29 0 0 0 = vP00_88 :=
  Dense.suffix (start := 88) (count := 8) qP00_96 pP00_88

private noncomputable def vP00_80 : Nat :=
  sevenBlock! P 2831 29 0 0 80 8 vP00_88

private theorem pP00_80 :
    Dense.pack ((P.drop 80).take 8) 2831 29 0 0 vP00_88 = vP00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_80 : Dense.pack (P.drop 80) 2831 29 0 0 0 = vP00_80 :=
  Dense.suffix (start := 80) (count := 8) qP00_88 pP00_80

private noncomputable def vP00_72 : Nat :=
  sevenBlock! P 2831 29 0 0 72 8 vP00_80

private theorem pP00_72 :
    Dense.pack ((P.drop 72).take 8) 2831 29 0 0 vP00_80 = vP00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_72 : Dense.pack (P.drop 72) 2831 29 0 0 0 = vP00_72 :=
  Dense.suffix (start := 72) (count := 8) qP00_80 pP00_72

private noncomputable def vP00_64 : Nat :=
  sevenBlock! P 2831 29 0 0 64 8 vP00_72

private theorem pP00_64 :
    Dense.pack ((P.drop 64).take 8) 2831 29 0 0 vP00_72 = vP00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_64 : Dense.pack (P.drop 64) 2831 29 0 0 0 = vP00_64 :=
  Dense.suffix (start := 64) (count := 8) qP00_72 pP00_64

private noncomputable def vP00_56 : Nat :=
  sevenBlock! P 2831 29 0 0 56 8 vP00_64

private theorem pP00_56 :
    Dense.pack ((P.drop 56).take 8) 2831 29 0 0 vP00_64 = vP00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_56 : Dense.pack (P.drop 56) 2831 29 0 0 0 = vP00_56 :=
  Dense.suffix (start := 56) (count := 8) qP00_64 pP00_56

private noncomputable def vP00_48 : Nat :=
  sevenBlock! P 2831 29 0 0 48 8 vP00_56

private theorem pP00_48 :
    Dense.pack ((P.drop 48).take 8) 2831 29 0 0 vP00_56 = vP00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_48 : Dense.pack (P.drop 48) 2831 29 0 0 0 = vP00_48 :=
  Dense.suffix (start := 48) (count := 8) qP00_56 pP00_48

private noncomputable def vP00_40 : Nat :=
  sevenBlock! P 2831 29 0 0 40 8 vP00_48

private theorem pP00_40 :
    Dense.pack ((P.drop 40).take 8) 2831 29 0 0 vP00_48 = vP00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_40 : Dense.pack (P.drop 40) 2831 29 0 0 0 = vP00_40 :=
  Dense.suffix (start := 40) (count := 8) qP00_48 pP00_40

private noncomputable def vP00_32 : Nat :=
  sevenBlock! P 2831 29 0 0 32 8 vP00_40

private theorem pP00_32 :
    Dense.pack ((P.drop 32).take 8) 2831 29 0 0 vP00_40 = vP00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_32 : Dense.pack (P.drop 32) 2831 29 0 0 0 = vP00_32 :=
  Dense.suffix (start := 32) (count := 8) qP00_40 pP00_32

private noncomputable def vP00_24 : Nat :=
  sevenBlock! P 2831 29 0 0 24 8 vP00_32

private theorem pP00_24 :
    Dense.pack ((P.drop 24).take 8) 2831 29 0 0 vP00_32 = vP00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_24 : Dense.pack (P.drop 24) 2831 29 0 0 0 = vP00_24 :=
  Dense.suffix (start := 24) (count := 8) qP00_32 pP00_24

private noncomputable def vP00_16 : Nat :=
  sevenBlock! P 2831 29 0 0 16 8 vP00_24

private theorem pP00_16 :
    Dense.pack ((P.drop 16).take 8) 2831 29 0 0 vP00_24 = vP00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_16 : Dense.pack (P.drop 16) 2831 29 0 0 0 = vP00_16 :=
  Dense.suffix (start := 16) (count := 8) qP00_24 pP00_16

private noncomputable def vP00_8 : Nat :=
  sevenBlock! P 2831 29 0 0 8 8 vP00_16

private theorem pP00_8 :
    Dense.pack ((P.drop 8).take 8) 2831 29 0 0 vP00_16 = vP00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_8 : Dense.pack (P.drop 8) 2831 29 0 0 0 = vP00_8 :=
  Dense.suffix (start := 8) (count := 8) qP00_16 pP00_8

private noncomputable def result00 : Nat :=
  sevenBlock! P 2831 29 0 0 0 8 vP00_8

private theorem pP00_0 :
    Dense.pack (P.take 8) 2831 29 0 0 vP00_8 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_0 : Dense.pack P 2831 29 0 0 0 = result00 :=
  Dense.first (count := 8) qP00_8 pP00_0

private noncomputable def vQ00_96 : Nat :=
  sevenBlock! Q 2831 29 0 0 96 6 0

private theorem qQ00_96 : Dense.pack (Q.drop 96) 2831 29 0 0 0 = vQ00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ00_88 : Nat :=
  sevenBlock! Q 2831 29 0 0 88 8 vQ00_96

private theorem pQ00_88 :
    Dense.pack ((Q.drop 88).take 8) 2831 29 0 0 vQ00_96 = vQ00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_88 : Dense.pack (Q.drop 88) 2831 29 0 0 0 = vQ00_88 :=
  Dense.suffix (start := 88) (count := 8) qQ00_96 pQ00_88

private noncomputable def vQ00_80 : Nat :=
  sevenBlock! Q 2831 29 0 0 80 8 vQ00_88

private theorem pQ00_80 :
    Dense.pack ((Q.drop 80).take 8) 2831 29 0 0 vQ00_88 = vQ00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_80 : Dense.pack (Q.drop 80) 2831 29 0 0 0 = vQ00_80 :=
  Dense.suffix (start := 80) (count := 8) qQ00_88 pQ00_80

private noncomputable def vQ00_72 : Nat :=
  sevenBlock! Q 2831 29 0 0 72 8 vQ00_80

private theorem pQ00_72 :
    Dense.pack ((Q.drop 72).take 8) 2831 29 0 0 vQ00_80 = vQ00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_72 : Dense.pack (Q.drop 72) 2831 29 0 0 0 = vQ00_72 :=
  Dense.suffix (start := 72) (count := 8) qQ00_80 pQ00_72

private noncomputable def vQ00_64 : Nat :=
  sevenBlock! Q 2831 29 0 0 64 8 vQ00_72

private theorem pQ00_64 :
    Dense.pack ((Q.drop 64).take 8) 2831 29 0 0 vQ00_72 = vQ00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_64 : Dense.pack (Q.drop 64) 2831 29 0 0 0 = vQ00_64 :=
  Dense.suffix (start := 64) (count := 8) qQ00_72 pQ00_64

private noncomputable def vQ00_56 : Nat :=
  sevenBlock! Q 2831 29 0 0 56 8 vQ00_64

private theorem pQ00_56 :
    Dense.pack ((Q.drop 56).take 8) 2831 29 0 0 vQ00_64 = vQ00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_56 : Dense.pack (Q.drop 56) 2831 29 0 0 0 = vQ00_56 :=
  Dense.suffix (start := 56) (count := 8) qQ00_64 pQ00_56

private noncomputable def vQ00_48 : Nat :=
  sevenBlock! Q 2831 29 0 0 48 8 vQ00_56

private theorem pQ00_48 :
    Dense.pack ((Q.drop 48).take 8) 2831 29 0 0 vQ00_56 = vQ00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_48 : Dense.pack (Q.drop 48) 2831 29 0 0 0 = vQ00_48 :=
  Dense.suffix (start := 48) (count := 8) qQ00_56 pQ00_48

private noncomputable def vQ00_40 : Nat :=
  sevenBlock! Q 2831 29 0 0 40 8 vQ00_48

private theorem pQ00_40 :
    Dense.pack ((Q.drop 40).take 8) 2831 29 0 0 vQ00_48 = vQ00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_40 : Dense.pack (Q.drop 40) 2831 29 0 0 0 = vQ00_40 :=
  Dense.suffix (start := 40) (count := 8) qQ00_48 pQ00_40

private noncomputable def vQ00_32 : Nat :=
  sevenBlock! Q 2831 29 0 0 32 8 vQ00_40

private theorem pQ00_32 :
    Dense.pack ((Q.drop 32).take 8) 2831 29 0 0 vQ00_40 = vQ00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_32 : Dense.pack (Q.drop 32) 2831 29 0 0 0 = vQ00_32 :=
  Dense.suffix (start := 32) (count := 8) qQ00_40 pQ00_32

private noncomputable def vQ00_24 : Nat :=
  sevenBlock! Q 2831 29 0 0 24 8 vQ00_32

private theorem pQ00_24 :
    Dense.pack ((Q.drop 24).take 8) 2831 29 0 0 vQ00_32 = vQ00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_24 : Dense.pack (Q.drop 24) 2831 29 0 0 0 = vQ00_24 :=
  Dense.suffix (start := 24) (count := 8) qQ00_32 pQ00_24

private noncomputable def vQ00_16 : Nat :=
  sevenBlock! Q 2831 29 0 0 16 8 vQ00_24

private theorem pQ00_16 :
    Dense.pack ((Q.drop 16).take 8) 2831 29 0 0 vQ00_24 = vQ00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_16 : Dense.pack (Q.drop 16) 2831 29 0 0 0 = vQ00_16 :=
  Dense.suffix (start := 16) (count := 8) qQ00_24 pQ00_16

private noncomputable def vQ00_8 : Nat :=
  sevenBlock! Q 2831 29 0 0 8 8 vQ00_16

private theorem pQ00_8 :
    Dense.pack ((Q.drop 8).take 8) 2831 29 0 0 vQ00_16 = vQ00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_8 : Dense.pack (Q.drop 8) 2831 29 0 0 0 = vQ00_8 :=
  Dense.suffix (start := 8) (count := 8) qQ00_16 pQ00_8

private theorem pQ00_0 :
    Dense.pack (Q.take 8) 2831 29 0 0 vQ00_8 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_0 : Dense.pack Q 2831 29 0 0 0 = result00 :=
  Dense.first (count := 8) qQ00_8 pQ00_0

private theorem check00 : Dense.widePack P 2831 29 0 0 0 = Dense.widePack Q 2831 29 0 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP00_0,qQ00_0]

private noncomputable def vP01_96 : Nat :=
  sevenBlock! P 2831 14 0 1 96 6 0

private theorem qP01_96 : Dense.pack (P.drop 96) 2831 14 0 1 0 = vP01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP01_84 : Nat :=
  sevenBlock! P 2831 14 0 1 84 12 vP01_96

private theorem pP01_84 :
    Dense.pack ((P.drop 84).take 12) 2831 14 0 1 vP01_96 = vP01_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_84 : Dense.pack (P.drop 84) 2831 14 0 1 0 = vP01_84 :=
  Dense.suffix (start := 84) (count := 12) qP01_96 pP01_84

private noncomputable def vP01_72 : Nat :=
  sevenBlock! P 2831 14 0 1 72 12 vP01_84

private theorem pP01_72 :
    Dense.pack ((P.drop 72).take 12) 2831 14 0 1 vP01_84 = vP01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_72 : Dense.pack (P.drop 72) 2831 14 0 1 0 = vP01_72 :=
  Dense.suffix (start := 72) (count := 12) qP01_84 pP01_72

private noncomputable def vP01_60 : Nat :=
  sevenBlock! P 2831 14 0 1 60 12 vP01_72

private theorem pP01_60 :
    Dense.pack ((P.drop 60).take 12) 2831 14 0 1 vP01_72 = vP01_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_60 : Dense.pack (P.drop 60) 2831 14 0 1 0 = vP01_60 :=
  Dense.suffix (start := 60) (count := 12) qP01_72 pP01_60

private noncomputable def vP01_48 : Nat :=
  sevenBlock! P 2831 14 0 1 48 12 vP01_60

private theorem pP01_48 :
    Dense.pack ((P.drop 48).take 12) 2831 14 0 1 vP01_60 = vP01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_48 : Dense.pack (P.drop 48) 2831 14 0 1 0 = vP01_48 :=
  Dense.suffix (start := 48) (count := 12) qP01_60 pP01_48

private noncomputable def vP01_36 : Nat :=
  sevenBlock! P 2831 14 0 1 36 12 vP01_48

private theorem pP01_36 :
    Dense.pack ((P.drop 36).take 12) 2831 14 0 1 vP01_48 = vP01_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_36 : Dense.pack (P.drop 36) 2831 14 0 1 0 = vP01_36 :=
  Dense.suffix (start := 36) (count := 12) qP01_48 pP01_36

private noncomputable def vP01_24 : Nat :=
  sevenBlock! P 2831 14 0 1 24 12 vP01_36

private theorem pP01_24 :
    Dense.pack ((P.drop 24).take 12) 2831 14 0 1 vP01_36 = vP01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_24 : Dense.pack (P.drop 24) 2831 14 0 1 0 = vP01_24 :=
  Dense.suffix (start := 24) (count := 12) qP01_36 pP01_24

private noncomputable def vP01_12 : Nat :=
  sevenBlock! P 2831 14 0 1 12 12 vP01_24

private theorem pP01_12 :
    Dense.pack ((P.drop 12).take 12) 2831 14 0 1 vP01_24 = vP01_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_12 : Dense.pack (P.drop 12) 2831 14 0 1 0 = vP01_12 :=
  Dense.suffix (start := 12) (count := 12) qP01_24 pP01_12

private noncomputable def result01 : Nat :=
  sevenBlock! P 2831 14 0 1 0 12 vP01_12

private theorem pP01_0 :
    Dense.pack (P.take 12) 2831 14 0 1 vP01_12 = result01 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_0 : Dense.pack P 2831 14 0 1 0 = result01 :=
  Dense.first (count := 12) qP01_12 pP01_0

private noncomputable def vQ01_96 : Nat :=
  sevenBlock! Q 2831 14 0 1 96 6 0

private theorem qQ01_96 : Dense.pack (Q.drop 96) 2831 14 0 1 0 = vQ01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ01_84 : Nat :=
  sevenBlock! Q 2831 14 0 1 84 12 vQ01_96

private theorem pQ01_84 :
    Dense.pack ((Q.drop 84).take 12) 2831 14 0 1 vQ01_96 = vQ01_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_84 : Dense.pack (Q.drop 84) 2831 14 0 1 0 = vQ01_84 :=
  Dense.suffix (start := 84) (count := 12) qQ01_96 pQ01_84

private noncomputable def vQ01_72 : Nat :=
  sevenBlock! Q 2831 14 0 1 72 12 vQ01_84

private theorem pQ01_72 :
    Dense.pack ((Q.drop 72).take 12) 2831 14 0 1 vQ01_84 = vQ01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_72 : Dense.pack (Q.drop 72) 2831 14 0 1 0 = vQ01_72 :=
  Dense.suffix (start := 72) (count := 12) qQ01_84 pQ01_72

private noncomputable def vQ01_60 : Nat :=
  sevenBlock! Q 2831 14 0 1 60 12 vQ01_72

private theorem pQ01_60 :
    Dense.pack ((Q.drop 60).take 12) 2831 14 0 1 vQ01_72 = vQ01_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_60 : Dense.pack (Q.drop 60) 2831 14 0 1 0 = vQ01_60 :=
  Dense.suffix (start := 60) (count := 12) qQ01_72 pQ01_60

private noncomputable def vQ01_48 : Nat :=
  sevenBlock! Q 2831 14 0 1 48 12 vQ01_60

private theorem pQ01_48 :
    Dense.pack ((Q.drop 48).take 12) 2831 14 0 1 vQ01_60 = vQ01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_48 : Dense.pack (Q.drop 48) 2831 14 0 1 0 = vQ01_48 :=
  Dense.suffix (start := 48) (count := 12) qQ01_60 pQ01_48

private noncomputable def vQ01_36 : Nat :=
  sevenBlock! Q 2831 14 0 1 36 12 vQ01_48

private theorem pQ01_36 :
    Dense.pack ((Q.drop 36).take 12) 2831 14 0 1 vQ01_48 = vQ01_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_36 : Dense.pack (Q.drop 36) 2831 14 0 1 0 = vQ01_36 :=
  Dense.suffix (start := 36) (count := 12) qQ01_48 pQ01_36

private noncomputable def vQ01_24 : Nat :=
  sevenBlock! Q 2831 14 0 1 24 12 vQ01_36

private theorem pQ01_24 :
    Dense.pack ((Q.drop 24).take 12) 2831 14 0 1 vQ01_36 = vQ01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_24 : Dense.pack (Q.drop 24) 2831 14 0 1 0 = vQ01_24 :=
  Dense.suffix (start := 24) (count := 12) qQ01_36 pQ01_24

private noncomputable def vQ01_12 : Nat :=
  sevenBlock! Q 2831 14 0 1 12 12 vQ01_24

private theorem pQ01_12 :
    Dense.pack ((Q.drop 12).take 12) 2831 14 0 1 vQ01_24 = vQ01_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_12 : Dense.pack (Q.drop 12) 2831 14 0 1 0 = vQ01_12 :=
  Dense.suffix (start := 12) (count := 12) qQ01_24 pQ01_12

private theorem pQ01_0 :
    Dense.pack (Q.take 12) 2831 14 0 1 vQ01_12 = result01 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_0 : Dense.pack Q 2831 14 0 1 0 = result01 :=
  Dense.first (count := 12) qQ01_12 pQ01_0

private theorem check01 : Dense.widePack P 2831 14 0 1 0 = Dense.widePack Q 2831 14 0 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP01_0,qQ01_0]

private theorem check02 : Dense.widePack P 2831 5 0 2 0 = Dense.widePack Q 2831 5 0 2 0 := by
  decide +kernel

private noncomputable def vP03_96 : Nat :=
  sevenBlock! P 2831 23 0 3 96 6 0

private theorem qP03_96 : Dense.pack (P.drop 96) 2831 23 0 3 0 = vP03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP03_88 : Nat :=
  sevenBlock! P 2831 23 0 3 88 8 vP03_96

private theorem pP03_88 :
    Dense.pack ((P.drop 88).take 8) 2831 23 0 3 vP03_96 = vP03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_88 : Dense.pack (P.drop 88) 2831 23 0 3 0 = vP03_88 :=
  Dense.suffix (start := 88) (count := 8) qP03_96 pP03_88

private noncomputable def vP03_80 : Nat :=
  sevenBlock! P 2831 23 0 3 80 8 vP03_88

private theorem pP03_80 :
    Dense.pack ((P.drop 80).take 8) 2831 23 0 3 vP03_88 = vP03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_80 : Dense.pack (P.drop 80) 2831 23 0 3 0 = vP03_80 :=
  Dense.suffix (start := 80) (count := 8) qP03_88 pP03_80

private noncomputable def vP03_72 : Nat :=
  sevenBlock! P 2831 23 0 3 72 8 vP03_80

private theorem pP03_72 :
    Dense.pack ((P.drop 72).take 8) 2831 23 0 3 vP03_80 = vP03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_72 : Dense.pack (P.drop 72) 2831 23 0 3 0 = vP03_72 :=
  Dense.suffix (start := 72) (count := 8) qP03_80 pP03_72

private noncomputable def vP03_64 : Nat :=
  sevenBlock! P 2831 23 0 3 64 8 vP03_72

private theorem pP03_64 :
    Dense.pack ((P.drop 64).take 8) 2831 23 0 3 vP03_72 = vP03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_64 : Dense.pack (P.drop 64) 2831 23 0 3 0 = vP03_64 :=
  Dense.suffix (start := 64) (count := 8) qP03_72 pP03_64

private noncomputable def vP03_56 : Nat :=
  sevenBlock! P 2831 23 0 3 56 8 vP03_64

private theorem pP03_56 :
    Dense.pack ((P.drop 56).take 8) 2831 23 0 3 vP03_64 = vP03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_56 : Dense.pack (P.drop 56) 2831 23 0 3 0 = vP03_56 :=
  Dense.suffix (start := 56) (count := 8) qP03_64 pP03_56

private noncomputable def vP03_48 : Nat :=
  sevenBlock! P 2831 23 0 3 48 8 vP03_56

private theorem pP03_48 :
    Dense.pack ((P.drop 48).take 8) 2831 23 0 3 vP03_56 = vP03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_48 : Dense.pack (P.drop 48) 2831 23 0 3 0 = vP03_48 :=
  Dense.suffix (start := 48) (count := 8) qP03_56 pP03_48

private noncomputable def vP03_40 : Nat :=
  sevenBlock! P 2831 23 0 3 40 8 vP03_48

private theorem pP03_40 :
    Dense.pack ((P.drop 40).take 8) 2831 23 0 3 vP03_48 = vP03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_40 : Dense.pack (P.drop 40) 2831 23 0 3 0 = vP03_40 :=
  Dense.suffix (start := 40) (count := 8) qP03_48 pP03_40

private noncomputable def vP03_32 : Nat :=
  sevenBlock! P 2831 23 0 3 32 8 vP03_40

private theorem pP03_32 :
    Dense.pack ((P.drop 32).take 8) 2831 23 0 3 vP03_40 = vP03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_32 : Dense.pack (P.drop 32) 2831 23 0 3 0 = vP03_32 :=
  Dense.suffix (start := 32) (count := 8) qP03_40 pP03_32

private noncomputable def vP03_24 : Nat :=
  sevenBlock! P 2831 23 0 3 24 8 vP03_32

private theorem pP03_24 :
    Dense.pack ((P.drop 24).take 8) 2831 23 0 3 vP03_32 = vP03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_24 : Dense.pack (P.drop 24) 2831 23 0 3 0 = vP03_24 :=
  Dense.suffix (start := 24) (count := 8) qP03_32 pP03_24

private noncomputable def vP03_16 : Nat :=
  sevenBlock! P 2831 23 0 3 16 8 vP03_24

private theorem pP03_16 :
    Dense.pack ((P.drop 16).take 8) 2831 23 0 3 vP03_24 = vP03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_16 : Dense.pack (P.drop 16) 2831 23 0 3 0 = vP03_16 :=
  Dense.suffix (start := 16) (count := 8) qP03_24 pP03_16

private noncomputable def vP03_8 : Nat :=
  sevenBlock! P 2831 23 0 3 8 8 vP03_16

private theorem pP03_8 :
    Dense.pack ((P.drop 8).take 8) 2831 23 0 3 vP03_16 = vP03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_8 : Dense.pack (P.drop 8) 2831 23 0 3 0 = vP03_8 :=
  Dense.suffix (start := 8) (count := 8) qP03_16 pP03_8

private noncomputable def result03 : Nat :=
  sevenBlock! P 2831 23 0 3 0 8 vP03_8

private theorem pP03_0 :
    Dense.pack (P.take 8) 2831 23 0 3 vP03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_0 : Dense.pack P 2831 23 0 3 0 = result03 :=
  Dense.first (count := 8) qP03_8 pP03_0

private noncomputable def vQ03_96 : Nat :=
  sevenBlock! Q 2831 23 0 3 96 6 0

private theorem qQ03_96 : Dense.pack (Q.drop 96) 2831 23 0 3 0 = vQ03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ03_88 : Nat :=
  sevenBlock! Q 2831 23 0 3 88 8 vQ03_96

private theorem pQ03_88 :
    Dense.pack ((Q.drop 88).take 8) 2831 23 0 3 vQ03_96 = vQ03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_88 : Dense.pack (Q.drop 88) 2831 23 0 3 0 = vQ03_88 :=
  Dense.suffix (start := 88) (count := 8) qQ03_96 pQ03_88

private noncomputable def vQ03_80 : Nat :=
  sevenBlock! Q 2831 23 0 3 80 8 vQ03_88

private theorem pQ03_80 :
    Dense.pack ((Q.drop 80).take 8) 2831 23 0 3 vQ03_88 = vQ03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_80 : Dense.pack (Q.drop 80) 2831 23 0 3 0 = vQ03_80 :=
  Dense.suffix (start := 80) (count := 8) qQ03_88 pQ03_80

private noncomputable def vQ03_72 : Nat :=
  sevenBlock! Q 2831 23 0 3 72 8 vQ03_80

private theorem pQ03_72 :
    Dense.pack ((Q.drop 72).take 8) 2831 23 0 3 vQ03_80 = vQ03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_72 : Dense.pack (Q.drop 72) 2831 23 0 3 0 = vQ03_72 :=
  Dense.suffix (start := 72) (count := 8) qQ03_80 pQ03_72

private noncomputable def vQ03_64 : Nat :=
  sevenBlock! Q 2831 23 0 3 64 8 vQ03_72

private theorem pQ03_64 :
    Dense.pack ((Q.drop 64).take 8) 2831 23 0 3 vQ03_72 = vQ03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_64 : Dense.pack (Q.drop 64) 2831 23 0 3 0 = vQ03_64 :=
  Dense.suffix (start := 64) (count := 8) qQ03_72 pQ03_64

private noncomputable def vQ03_56 : Nat :=
  sevenBlock! Q 2831 23 0 3 56 8 vQ03_64

private theorem pQ03_56 :
    Dense.pack ((Q.drop 56).take 8) 2831 23 0 3 vQ03_64 = vQ03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_56 : Dense.pack (Q.drop 56) 2831 23 0 3 0 = vQ03_56 :=
  Dense.suffix (start := 56) (count := 8) qQ03_64 pQ03_56

private noncomputable def vQ03_48 : Nat :=
  sevenBlock! Q 2831 23 0 3 48 8 vQ03_56

private theorem pQ03_48 :
    Dense.pack ((Q.drop 48).take 8) 2831 23 0 3 vQ03_56 = vQ03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_48 : Dense.pack (Q.drop 48) 2831 23 0 3 0 = vQ03_48 :=
  Dense.suffix (start := 48) (count := 8) qQ03_56 pQ03_48

private noncomputable def vQ03_40 : Nat :=
  sevenBlock! Q 2831 23 0 3 40 8 vQ03_48

private theorem pQ03_40 :
    Dense.pack ((Q.drop 40).take 8) 2831 23 0 3 vQ03_48 = vQ03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_40 : Dense.pack (Q.drop 40) 2831 23 0 3 0 = vQ03_40 :=
  Dense.suffix (start := 40) (count := 8) qQ03_48 pQ03_40

private noncomputable def vQ03_32 : Nat :=
  sevenBlock! Q 2831 23 0 3 32 8 vQ03_40

private theorem pQ03_32 :
    Dense.pack ((Q.drop 32).take 8) 2831 23 0 3 vQ03_40 = vQ03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_32 : Dense.pack (Q.drop 32) 2831 23 0 3 0 = vQ03_32 :=
  Dense.suffix (start := 32) (count := 8) qQ03_40 pQ03_32

private noncomputable def vQ03_24 : Nat :=
  sevenBlock! Q 2831 23 0 3 24 8 vQ03_32

private theorem pQ03_24 :
    Dense.pack ((Q.drop 24).take 8) 2831 23 0 3 vQ03_32 = vQ03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_24 : Dense.pack (Q.drop 24) 2831 23 0 3 0 = vQ03_24 :=
  Dense.suffix (start := 24) (count := 8) qQ03_32 pQ03_24

private noncomputable def vQ03_16 : Nat :=
  sevenBlock! Q 2831 23 0 3 16 8 vQ03_24

private theorem pQ03_16 :
    Dense.pack ((Q.drop 16).take 8) 2831 23 0 3 vQ03_24 = vQ03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_16 : Dense.pack (Q.drop 16) 2831 23 0 3 0 = vQ03_16 :=
  Dense.suffix (start := 16) (count := 8) qQ03_24 pQ03_16

private noncomputable def vQ03_8 : Nat :=
  sevenBlock! Q 2831 23 0 3 8 8 vQ03_16

private theorem pQ03_8 :
    Dense.pack ((Q.drop 8).take 8) 2831 23 0 3 vQ03_16 = vQ03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_8 : Dense.pack (Q.drop 8) 2831 23 0 3 0 = vQ03_8 :=
  Dense.suffix (start := 8) (count := 8) qQ03_16 pQ03_8

private theorem pQ03_0 :
    Dense.pack (Q.take 8) 2831 23 0 3 vQ03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_0 : Dense.pack Q 2831 23 0 3 0 = result03 :=
  Dense.first (count := 8) qQ03_8 pQ03_0

private theorem check03 : Dense.widePack P 2831 23 0 3 0 = Dense.widePack Q 2831 23 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP03_0,qQ03_0]

private noncomputable def vP04_96 : Nat :=
  sevenBlock! P 2831 19 0 4 96 6 0

private theorem qP04_96 : Dense.pack (P.drop 96) 2831 19 0 4 0 = vP04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP04_84 : Nat :=
  sevenBlock! P 2831 19 0 4 84 12 vP04_96

private theorem pP04_84 :
    Dense.pack ((P.drop 84).take 12) 2831 19 0 4 vP04_96 = vP04_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_84 : Dense.pack (P.drop 84) 2831 19 0 4 0 = vP04_84 :=
  Dense.suffix (start := 84) (count := 12) qP04_96 pP04_84

private noncomputable def vP04_72 : Nat :=
  sevenBlock! P 2831 19 0 4 72 12 vP04_84

private theorem pP04_72 :
    Dense.pack ((P.drop 72).take 12) 2831 19 0 4 vP04_84 = vP04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_72 : Dense.pack (P.drop 72) 2831 19 0 4 0 = vP04_72 :=
  Dense.suffix (start := 72) (count := 12) qP04_84 pP04_72

private noncomputable def vP04_60 : Nat :=
  sevenBlock! P 2831 19 0 4 60 12 vP04_72

private theorem pP04_60 :
    Dense.pack ((P.drop 60).take 12) 2831 19 0 4 vP04_72 = vP04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_60 : Dense.pack (P.drop 60) 2831 19 0 4 0 = vP04_60 :=
  Dense.suffix (start := 60) (count := 12) qP04_72 pP04_60

private noncomputable def vP04_48 : Nat :=
  sevenBlock! P 2831 19 0 4 48 12 vP04_60

private theorem pP04_48 :
    Dense.pack ((P.drop 48).take 12) 2831 19 0 4 vP04_60 = vP04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_48 : Dense.pack (P.drop 48) 2831 19 0 4 0 = vP04_48 :=
  Dense.suffix (start := 48) (count := 12) qP04_60 pP04_48

private noncomputable def vP04_36 : Nat :=
  sevenBlock! P 2831 19 0 4 36 12 vP04_48

private theorem pP04_36 :
    Dense.pack ((P.drop 36).take 12) 2831 19 0 4 vP04_48 = vP04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_36 : Dense.pack (P.drop 36) 2831 19 0 4 0 = vP04_36 :=
  Dense.suffix (start := 36) (count := 12) qP04_48 pP04_36

private noncomputable def vP04_24 : Nat :=
  sevenBlock! P 2831 19 0 4 24 12 vP04_36

private theorem pP04_24 :
    Dense.pack ((P.drop 24).take 12) 2831 19 0 4 vP04_36 = vP04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_24 : Dense.pack (P.drop 24) 2831 19 0 4 0 = vP04_24 :=
  Dense.suffix (start := 24) (count := 12) qP04_36 pP04_24

private noncomputable def vP04_12 : Nat :=
  sevenBlock! P 2831 19 0 4 12 12 vP04_24

private theorem pP04_12 :
    Dense.pack ((P.drop 12).take 12) 2831 19 0 4 vP04_24 = vP04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_12 : Dense.pack (P.drop 12) 2831 19 0 4 0 = vP04_12 :=
  Dense.suffix (start := 12) (count := 12) qP04_24 pP04_12

private noncomputable def result04 : Nat :=
  sevenBlock! P 2831 19 0 4 0 12 vP04_12

private theorem pP04_0 :
    Dense.pack (P.take 12) 2831 19 0 4 vP04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_0 : Dense.pack P 2831 19 0 4 0 = result04 :=
  Dense.first (count := 12) qP04_12 pP04_0

private noncomputable def vQ04_96 : Nat :=
  sevenBlock! Q 2831 19 0 4 96 6 0

private theorem qQ04_96 : Dense.pack (Q.drop 96) 2831 19 0 4 0 = vQ04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ04_84 : Nat :=
  sevenBlock! Q 2831 19 0 4 84 12 vQ04_96

private theorem pQ04_84 :
    Dense.pack ((Q.drop 84).take 12) 2831 19 0 4 vQ04_96 = vQ04_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_84 : Dense.pack (Q.drop 84) 2831 19 0 4 0 = vQ04_84 :=
  Dense.suffix (start := 84) (count := 12) qQ04_96 pQ04_84

private noncomputable def vQ04_72 : Nat :=
  sevenBlock! Q 2831 19 0 4 72 12 vQ04_84

private theorem pQ04_72 :
    Dense.pack ((Q.drop 72).take 12) 2831 19 0 4 vQ04_84 = vQ04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_72 : Dense.pack (Q.drop 72) 2831 19 0 4 0 = vQ04_72 :=
  Dense.suffix (start := 72) (count := 12) qQ04_84 pQ04_72

private noncomputable def vQ04_60 : Nat :=
  sevenBlock! Q 2831 19 0 4 60 12 vQ04_72

private theorem pQ04_60 :
    Dense.pack ((Q.drop 60).take 12) 2831 19 0 4 vQ04_72 = vQ04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_60 : Dense.pack (Q.drop 60) 2831 19 0 4 0 = vQ04_60 :=
  Dense.suffix (start := 60) (count := 12) qQ04_72 pQ04_60

private noncomputable def vQ04_48 : Nat :=
  sevenBlock! Q 2831 19 0 4 48 12 vQ04_60

private theorem pQ04_48 :
    Dense.pack ((Q.drop 48).take 12) 2831 19 0 4 vQ04_60 = vQ04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_48 : Dense.pack (Q.drop 48) 2831 19 0 4 0 = vQ04_48 :=
  Dense.suffix (start := 48) (count := 12) qQ04_60 pQ04_48

private noncomputable def vQ04_36 : Nat :=
  sevenBlock! Q 2831 19 0 4 36 12 vQ04_48

private theorem pQ04_36 :
    Dense.pack ((Q.drop 36).take 12) 2831 19 0 4 vQ04_48 = vQ04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_36 : Dense.pack (Q.drop 36) 2831 19 0 4 0 = vQ04_36 :=
  Dense.suffix (start := 36) (count := 12) qQ04_48 pQ04_36

private noncomputable def vQ04_24 : Nat :=
  sevenBlock! Q 2831 19 0 4 24 12 vQ04_36

private theorem pQ04_24 :
    Dense.pack ((Q.drop 24).take 12) 2831 19 0 4 vQ04_36 = vQ04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_24 : Dense.pack (Q.drop 24) 2831 19 0 4 0 = vQ04_24 :=
  Dense.suffix (start := 24) (count := 12) qQ04_36 pQ04_24

private noncomputable def vQ04_12 : Nat :=
  sevenBlock! Q 2831 19 0 4 12 12 vQ04_24

private theorem pQ04_12 :
    Dense.pack ((Q.drop 12).take 12) 2831 19 0 4 vQ04_24 = vQ04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_12 : Dense.pack (Q.drop 12) 2831 19 0 4 0 = vQ04_12 :=
  Dense.suffix (start := 12) (count := 12) qQ04_24 pQ04_12

private theorem pQ04_0 :
    Dense.pack (Q.take 12) 2831 19 0 4 vQ04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_0 : Dense.pack Q 2831 19 0 4 0 = result04 :=
  Dense.first (count := 12) qQ04_12 pQ04_0

private theorem check04 : Dense.widePack P 2831 19 0 4 0 = Dense.widePack Q 2831 19 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP04_0,qQ04_0]

private theorem check05 : Dense.widePack P 2831 8 0 5 0 = Dense.widePack Q 2831 8 0 5 0 := by
  decide +kernel

theorem rowB0 : Signed.testRow P Q 2831 m axis 0 = true := by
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

end Erdos699.Peaks.Eight.Sides2016.P101
