module

public import Erdos699.EightEarlyFlatSevenPoly96AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatSeven.P96
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check20 : Dense.widePack L 3235 11 2 0 0 = Dense.widePack R 3235 11 2 0 0 := by
  decide +kernel

private noncomputable def vL21_96 : Nat :=
  sevenBlock! L 3235 24 2 1 96 1 0

private theorem qL21_96 : Dense.pack (L.drop 96) 3235 24 2 1 0 = vL21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL21_88 : Nat :=
  sevenBlock! L 3235 24 2 1 88 8 vL21_96

private theorem pL21_88 :
    Dense.pack ((L.drop 88).take 8) 3235 24 2 1 vL21_96 = vL21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_88 : Dense.pack (L.drop 88) 3235 24 2 1 0 = vL21_88 :=
  Dense.suffix (start := 88) (count := 8) qL21_96 pL21_88

private noncomputable def vL21_80 : Nat :=
  sevenBlock! L 3235 24 2 1 80 8 vL21_88

private theorem pL21_80 :
    Dense.pack ((L.drop 80).take 8) 3235 24 2 1 vL21_88 = vL21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_80 : Dense.pack (L.drop 80) 3235 24 2 1 0 = vL21_80 :=
  Dense.suffix (start := 80) (count := 8) qL21_88 pL21_80

private noncomputable def vL21_72 : Nat :=
  sevenBlock! L 3235 24 2 1 72 8 vL21_80

private theorem pL21_72 :
    Dense.pack ((L.drop 72).take 8) 3235 24 2 1 vL21_80 = vL21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_72 : Dense.pack (L.drop 72) 3235 24 2 1 0 = vL21_72 :=
  Dense.suffix (start := 72) (count := 8) qL21_80 pL21_72

private noncomputable def vL21_64 : Nat :=
  sevenBlock! L 3235 24 2 1 64 8 vL21_72

private theorem pL21_64 :
    Dense.pack ((L.drop 64).take 8) 3235 24 2 1 vL21_72 = vL21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_64 : Dense.pack (L.drop 64) 3235 24 2 1 0 = vL21_64 :=
  Dense.suffix (start := 64) (count := 8) qL21_72 pL21_64

private noncomputable def vL21_56 : Nat :=
  sevenBlock! L 3235 24 2 1 56 8 vL21_64

private theorem pL21_56 :
    Dense.pack ((L.drop 56).take 8) 3235 24 2 1 vL21_64 = vL21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_56 : Dense.pack (L.drop 56) 3235 24 2 1 0 = vL21_56 :=
  Dense.suffix (start := 56) (count := 8) qL21_64 pL21_56

private noncomputable def vL21_48 : Nat :=
  sevenBlock! L 3235 24 2 1 48 8 vL21_56

private theorem pL21_48 :
    Dense.pack ((L.drop 48).take 8) 3235 24 2 1 vL21_56 = vL21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_48 : Dense.pack (L.drop 48) 3235 24 2 1 0 = vL21_48 :=
  Dense.suffix (start := 48) (count := 8) qL21_56 pL21_48

private noncomputable def vL21_40 : Nat :=
  sevenBlock! L 3235 24 2 1 40 8 vL21_48

private theorem pL21_40 :
    Dense.pack ((L.drop 40).take 8) 3235 24 2 1 vL21_48 = vL21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_40 : Dense.pack (L.drop 40) 3235 24 2 1 0 = vL21_40 :=
  Dense.suffix (start := 40) (count := 8) qL21_48 pL21_40

private noncomputable def vL21_32 : Nat :=
  sevenBlock! L 3235 24 2 1 32 8 vL21_40

private theorem pL21_32 :
    Dense.pack ((L.drop 32).take 8) 3235 24 2 1 vL21_40 = vL21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_32 : Dense.pack (L.drop 32) 3235 24 2 1 0 = vL21_32 :=
  Dense.suffix (start := 32) (count := 8) qL21_40 pL21_32

private noncomputable def vL21_24 : Nat :=
  sevenBlock! L 3235 24 2 1 24 8 vL21_32

private theorem pL21_24 :
    Dense.pack ((L.drop 24).take 8) 3235 24 2 1 vL21_32 = vL21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_24 : Dense.pack (L.drop 24) 3235 24 2 1 0 = vL21_24 :=
  Dense.suffix (start := 24) (count := 8) qL21_32 pL21_24

private noncomputable def vL21_16 : Nat :=
  sevenBlock! L 3235 24 2 1 16 8 vL21_24

private theorem pL21_16 :
    Dense.pack ((L.drop 16).take 8) 3235 24 2 1 vL21_24 = vL21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_16 : Dense.pack (L.drop 16) 3235 24 2 1 0 = vL21_16 :=
  Dense.suffix (start := 16) (count := 8) qL21_24 pL21_16

private noncomputable def vL21_8 : Nat :=
  sevenBlock! L 3235 24 2 1 8 8 vL21_16

private theorem pL21_8 :
    Dense.pack ((L.drop 8).take 8) 3235 24 2 1 vL21_16 = vL21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_8 : Dense.pack (L.drop 8) 3235 24 2 1 0 = vL21_8 :=
  Dense.suffix (start := 8) (count := 8) qL21_16 pL21_8

private noncomputable def result21 : Nat :=
  sevenBlock! L 3235 24 2 1 0 8 vL21_8

private theorem pL21_0 :
    Dense.pack (L.take 8) 3235 24 2 1 vL21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_0 : Dense.pack L 3235 24 2 1 0 = result21 :=
  Dense.first (count := 8) qL21_8 pL21_0

private noncomputable def vR21_96 : Nat :=
  sevenBlock! R 3235 24 2 1 96 1 0

private theorem qR21_96 : Dense.pack (R.drop 96) 3235 24 2 1 0 = vR21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR21_88 : Nat :=
  sevenBlock! R 3235 24 2 1 88 8 vR21_96

private theorem pR21_88 :
    Dense.pack ((R.drop 88).take 8) 3235 24 2 1 vR21_96 = vR21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_88 : Dense.pack (R.drop 88) 3235 24 2 1 0 = vR21_88 :=
  Dense.suffix (start := 88) (count := 8) qR21_96 pR21_88

private noncomputable def vR21_80 : Nat :=
  sevenBlock! R 3235 24 2 1 80 8 vR21_88

private theorem pR21_80 :
    Dense.pack ((R.drop 80).take 8) 3235 24 2 1 vR21_88 = vR21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_80 : Dense.pack (R.drop 80) 3235 24 2 1 0 = vR21_80 :=
  Dense.suffix (start := 80) (count := 8) qR21_88 pR21_80

private noncomputable def vR21_72 : Nat :=
  sevenBlock! R 3235 24 2 1 72 8 vR21_80

private theorem pR21_72 :
    Dense.pack ((R.drop 72).take 8) 3235 24 2 1 vR21_80 = vR21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_72 : Dense.pack (R.drop 72) 3235 24 2 1 0 = vR21_72 :=
  Dense.suffix (start := 72) (count := 8) qR21_80 pR21_72

private noncomputable def vR21_64 : Nat :=
  sevenBlock! R 3235 24 2 1 64 8 vR21_72

private theorem pR21_64 :
    Dense.pack ((R.drop 64).take 8) 3235 24 2 1 vR21_72 = vR21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_64 : Dense.pack (R.drop 64) 3235 24 2 1 0 = vR21_64 :=
  Dense.suffix (start := 64) (count := 8) qR21_72 pR21_64

private noncomputable def vR21_56 : Nat :=
  sevenBlock! R 3235 24 2 1 56 8 vR21_64

private theorem pR21_56 :
    Dense.pack ((R.drop 56).take 8) 3235 24 2 1 vR21_64 = vR21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_56 : Dense.pack (R.drop 56) 3235 24 2 1 0 = vR21_56 :=
  Dense.suffix (start := 56) (count := 8) qR21_64 pR21_56

private noncomputable def vR21_48 : Nat :=
  sevenBlock! R 3235 24 2 1 48 8 vR21_56

private theorem pR21_48 :
    Dense.pack ((R.drop 48).take 8) 3235 24 2 1 vR21_56 = vR21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_48 : Dense.pack (R.drop 48) 3235 24 2 1 0 = vR21_48 :=
  Dense.suffix (start := 48) (count := 8) qR21_56 pR21_48

private noncomputable def vR21_40 : Nat :=
  sevenBlock! R 3235 24 2 1 40 8 vR21_48

private theorem pR21_40 :
    Dense.pack ((R.drop 40).take 8) 3235 24 2 1 vR21_48 = vR21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_40 : Dense.pack (R.drop 40) 3235 24 2 1 0 = vR21_40 :=
  Dense.suffix (start := 40) (count := 8) qR21_48 pR21_40

private noncomputable def vR21_32 : Nat :=
  sevenBlock! R 3235 24 2 1 32 8 vR21_40

private theorem pR21_32 :
    Dense.pack ((R.drop 32).take 8) 3235 24 2 1 vR21_40 = vR21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_32 : Dense.pack (R.drop 32) 3235 24 2 1 0 = vR21_32 :=
  Dense.suffix (start := 32) (count := 8) qR21_40 pR21_32

private noncomputable def vR21_24 : Nat :=
  sevenBlock! R 3235 24 2 1 24 8 vR21_32

private theorem pR21_24 :
    Dense.pack ((R.drop 24).take 8) 3235 24 2 1 vR21_32 = vR21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_24 : Dense.pack (R.drop 24) 3235 24 2 1 0 = vR21_24 :=
  Dense.suffix (start := 24) (count := 8) qR21_32 pR21_24

private noncomputable def vR21_16 : Nat :=
  sevenBlock! R 3235 24 2 1 16 8 vR21_24

private theorem pR21_16 :
    Dense.pack ((R.drop 16).take 8) 3235 24 2 1 vR21_24 = vR21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_16 : Dense.pack (R.drop 16) 3235 24 2 1 0 = vR21_16 :=
  Dense.suffix (start := 16) (count := 8) qR21_24 pR21_16

private noncomputable def vR21_8 : Nat :=
  sevenBlock! R 3235 24 2 1 8 8 vR21_16

private theorem pR21_8 :
    Dense.pack ((R.drop 8).take 8) 3235 24 2 1 vR21_16 = vR21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_8 : Dense.pack (R.drop 8) 3235 24 2 1 0 = vR21_8 :=
  Dense.suffix (start := 8) (count := 8) qR21_16 pR21_8

private theorem pR21_0 :
    Dense.pack (R.take 8) 3235 24 2 1 vR21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_0 : Dense.pack R 3235 24 2 1 0 = result21 :=
  Dense.first (count := 8) qR21_8 pR21_0

private theorem check21 : Dense.widePack L 3235 24 2 1 0 = Dense.widePack R 3235 24 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL21_0,qR21_0]

private theorem check22 : Dense.widePack L 3235 5 2 2 0 = Dense.widePack R 3235 5 2 2 0 := by
  decide +kernel

private noncomputable def vL23_96 : Nat :=
  sevenBlock! L 3235 17 2 3 96 1 0

private theorem qL23_96 : Dense.pack (L.drop 96) 3235 17 2 3 0 = vL23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL23_84 : Nat :=
  sevenBlock! L 3235 17 2 3 84 12 vL23_96

private theorem pL23_84 :
    Dense.pack ((L.drop 84).take 12) 3235 17 2 3 vL23_96 = vL23_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_84 : Dense.pack (L.drop 84) 3235 17 2 3 0 = vL23_84 :=
  Dense.suffix (start := 84) (count := 12) qL23_96 pL23_84

private noncomputable def vL23_72 : Nat :=
  sevenBlock! L 3235 17 2 3 72 12 vL23_84

private theorem pL23_72 :
    Dense.pack ((L.drop 72).take 12) 3235 17 2 3 vL23_84 = vL23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_72 : Dense.pack (L.drop 72) 3235 17 2 3 0 = vL23_72 :=
  Dense.suffix (start := 72) (count := 12) qL23_84 pL23_72

private noncomputable def vL23_60 : Nat :=
  sevenBlock! L 3235 17 2 3 60 12 vL23_72

private theorem pL23_60 :
    Dense.pack ((L.drop 60).take 12) 3235 17 2 3 vL23_72 = vL23_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_60 : Dense.pack (L.drop 60) 3235 17 2 3 0 = vL23_60 :=
  Dense.suffix (start := 60) (count := 12) qL23_72 pL23_60

private noncomputable def vL23_48 : Nat :=
  sevenBlock! L 3235 17 2 3 48 12 vL23_60

private theorem pL23_48 :
    Dense.pack ((L.drop 48).take 12) 3235 17 2 3 vL23_60 = vL23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_48 : Dense.pack (L.drop 48) 3235 17 2 3 0 = vL23_48 :=
  Dense.suffix (start := 48) (count := 12) qL23_60 pL23_48

private noncomputable def vL23_36 : Nat :=
  sevenBlock! L 3235 17 2 3 36 12 vL23_48

private theorem pL23_36 :
    Dense.pack ((L.drop 36).take 12) 3235 17 2 3 vL23_48 = vL23_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_36 : Dense.pack (L.drop 36) 3235 17 2 3 0 = vL23_36 :=
  Dense.suffix (start := 36) (count := 12) qL23_48 pL23_36

private noncomputable def vL23_24 : Nat :=
  sevenBlock! L 3235 17 2 3 24 12 vL23_36

private theorem pL23_24 :
    Dense.pack ((L.drop 24).take 12) 3235 17 2 3 vL23_36 = vL23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_24 : Dense.pack (L.drop 24) 3235 17 2 3 0 = vL23_24 :=
  Dense.suffix (start := 24) (count := 12) qL23_36 pL23_24

private noncomputable def vL23_12 : Nat :=
  sevenBlock! L 3235 17 2 3 12 12 vL23_24

private theorem pL23_12 :
    Dense.pack ((L.drop 12).take 12) 3235 17 2 3 vL23_24 = vL23_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_12 : Dense.pack (L.drop 12) 3235 17 2 3 0 = vL23_12 :=
  Dense.suffix (start := 12) (count := 12) qL23_24 pL23_12

private noncomputable def result23 : Nat :=
  sevenBlock! L 3235 17 2 3 0 12 vL23_12

private theorem pL23_0 :
    Dense.pack (L.take 12) 3235 17 2 3 vL23_12 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_0 : Dense.pack L 3235 17 2 3 0 = result23 :=
  Dense.first (count := 12) qL23_12 pL23_0

private noncomputable def vR23_96 : Nat :=
  sevenBlock! R 3235 17 2 3 96 1 0

private theorem qR23_96 : Dense.pack (R.drop 96) 3235 17 2 3 0 = vR23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR23_84 : Nat :=
  sevenBlock! R 3235 17 2 3 84 12 vR23_96

private theorem pR23_84 :
    Dense.pack ((R.drop 84).take 12) 3235 17 2 3 vR23_96 = vR23_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_84 : Dense.pack (R.drop 84) 3235 17 2 3 0 = vR23_84 :=
  Dense.suffix (start := 84) (count := 12) qR23_96 pR23_84

private noncomputable def vR23_72 : Nat :=
  sevenBlock! R 3235 17 2 3 72 12 vR23_84

private theorem pR23_72 :
    Dense.pack ((R.drop 72).take 12) 3235 17 2 3 vR23_84 = vR23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_72 : Dense.pack (R.drop 72) 3235 17 2 3 0 = vR23_72 :=
  Dense.suffix (start := 72) (count := 12) qR23_84 pR23_72

private noncomputable def vR23_60 : Nat :=
  sevenBlock! R 3235 17 2 3 60 12 vR23_72

private theorem pR23_60 :
    Dense.pack ((R.drop 60).take 12) 3235 17 2 3 vR23_72 = vR23_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_60 : Dense.pack (R.drop 60) 3235 17 2 3 0 = vR23_60 :=
  Dense.suffix (start := 60) (count := 12) qR23_72 pR23_60

private noncomputable def vR23_48 : Nat :=
  sevenBlock! R 3235 17 2 3 48 12 vR23_60

private theorem pR23_48 :
    Dense.pack ((R.drop 48).take 12) 3235 17 2 3 vR23_60 = vR23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_48 : Dense.pack (R.drop 48) 3235 17 2 3 0 = vR23_48 :=
  Dense.suffix (start := 48) (count := 12) qR23_60 pR23_48

private noncomputable def vR23_36 : Nat :=
  sevenBlock! R 3235 17 2 3 36 12 vR23_48

private theorem pR23_36 :
    Dense.pack ((R.drop 36).take 12) 3235 17 2 3 vR23_48 = vR23_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_36 : Dense.pack (R.drop 36) 3235 17 2 3 0 = vR23_36 :=
  Dense.suffix (start := 36) (count := 12) qR23_48 pR23_36

private noncomputable def vR23_24 : Nat :=
  sevenBlock! R 3235 17 2 3 24 12 vR23_36

private theorem pR23_24 :
    Dense.pack ((R.drop 24).take 12) 3235 17 2 3 vR23_36 = vR23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_24 : Dense.pack (R.drop 24) 3235 17 2 3 0 = vR23_24 :=
  Dense.suffix (start := 24) (count := 12) qR23_36 pR23_24

private noncomputable def vR23_12 : Nat :=
  sevenBlock! R 3235 17 2 3 12 12 vR23_24

private theorem pR23_12 :
    Dense.pack ((R.drop 12).take 12) 3235 17 2 3 vR23_24 = vR23_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_12 : Dense.pack (R.drop 12) 3235 17 2 3 0 = vR23_12 :=
  Dense.suffix (start := 12) (count := 12) qR23_24 pR23_12

private theorem pR23_0 :
    Dense.pack (R.take 12) 3235 17 2 3 vR23_12 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_0 : Dense.pack R 3235 17 2 3 0 = result23 :=
  Dense.first (count := 12) qR23_12 pR23_0

private theorem check23 : Dense.widePack L 3235 17 2 3 0 = Dense.widePack R 3235 17 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL23_0,qR23_0]

private noncomputable def vL24_96 : Nat :=
  sevenBlock! L 3235 22 2 4 96 1 0

private theorem qL24_96 : Dense.pack (L.drop 96) 3235 22 2 4 0 = vL24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL24_88 : Nat :=
  sevenBlock! L 3235 22 2 4 88 8 vL24_96

private theorem pL24_88 :
    Dense.pack ((L.drop 88).take 8) 3235 22 2 4 vL24_96 = vL24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_88 : Dense.pack (L.drop 88) 3235 22 2 4 0 = vL24_88 :=
  Dense.suffix (start := 88) (count := 8) qL24_96 pL24_88

private noncomputable def vL24_80 : Nat :=
  sevenBlock! L 3235 22 2 4 80 8 vL24_88

private theorem pL24_80 :
    Dense.pack ((L.drop 80).take 8) 3235 22 2 4 vL24_88 = vL24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_80 : Dense.pack (L.drop 80) 3235 22 2 4 0 = vL24_80 :=
  Dense.suffix (start := 80) (count := 8) qL24_88 pL24_80

private noncomputable def vL24_72 : Nat :=
  sevenBlock! L 3235 22 2 4 72 8 vL24_80

private theorem pL24_72 :
    Dense.pack ((L.drop 72).take 8) 3235 22 2 4 vL24_80 = vL24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_72 : Dense.pack (L.drop 72) 3235 22 2 4 0 = vL24_72 :=
  Dense.suffix (start := 72) (count := 8) qL24_80 pL24_72

private noncomputable def vL24_64 : Nat :=
  sevenBlock! L 3235 22 2 4 64 8 vL24_72

private theorem pL24_64 :
    Dense.pack ((L.drop 64).take 8) 3235 22 2 4 vL24_72 = vL24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_64 : Dense.pack (L.drop 64) 3235 22 2 4 0 = vL24_64 :=
  Dense.suffix (start := 64) (count := 8) qL24_72 pL24_64

private noncomputable def vL24_56 : Nat :=
  sevenBlock! L 3235 22 2 4 56 8 vL24_64

private theorem pL24_56 :
    Dense.pack ((L.drop 56).take 8) 3235 22 2 4 vL24_64 = vL24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_56 : Dense.pack (L.drop 56) 3235 22 2 4 0 = vL24_56 :=
  Dense.suffix (start := 56) (count := 8) qL24_64 pL24_56

private noncomputable def vL24_48 : Nat :=
  sevenBlock! L 3235 22 2 4 48 8 vL24_56

private theorem pL24_48 :
    Dense.pack ((L.drop 48).take 8) 3235 22 2 4 vL24_56 = vL24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_48 : Dense.pack (L.drop 48) 3235 22 2 4 0 = vL24_48 :=
  Dense.suffix (start := 48) (count := 8) qL24_56 pL24_48

private noncomputable def vL24_40 : Nat :=
  sevenBlock! L 3235 22 2 4 40 8 vL24_48

private theorem pL24_40 :
    Dense.pack ((L.drop 40).take 8) 3235 22 2 4 vL24_48 = vL24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_40 : Dense.pack (L.drop 40) 3235 22 2 4 0 = vL24_40 :=
  Dense.suffix (start := 40) (count := 8) qL24_48 pL24_40

private noncomputable def vL24_32 : Nat :=
  sevenBlock! L 3235 22 2 4 32 8 vL24_40

private theorem pL24_32 :
    Dense.pack ((L.drop 32).take 8) 3235 22 2 4 vL24_40 = vL24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_32 : Dense.pack (L.drop 32) 3235 22 2 4 0 = vL24_32 :=
  Dense.suffix (start := 32) (count := 8) qL24_40 pL24_32

private noncomputable def vL24_24 : Nat :=
  sevenBlock! L 3235 22 2 4 24 8 vL24_32

private theorem pL24_24 :
    Dense.pack ((L.drop 24).take 8) 3235 22 2 4 vL24_32 = vL24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_24 : Dense.pack (L.drop 24) 3235 22 2 4 0 = vL24_24 :=
  Dense.suffix (start := 24) (count := 8) qL24_32 pL24_24

private noncomputable def vL24_16 : Nat :=
  sevenBlock! L 3235 22 2 4 16 8 vL24_24

private theorem pL24_16 :
    Dense.pack ((L.drop 16).take 8) 3235 22 2 4 vL24_24 = vL24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_16 : Dense.pack (L.drop 16) 3235 22 2 4 0 = vL24_16 :=
  Dense.suffix (start := 16) (count := 8) qL24_24 pL24_16

private noncomputable def vL24_8 : Nat :=
  sevenBlock! L 3235 22 2 4 8 8 vL24_16

private theorem pL24_8 :
    Dense.pack ((L.drop 8).take 8) 3235 22 2 4 vL24_16 = vL24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_8 : Dense.pack (L.drop 8) 3235 22 2 4 0 = vL24_8 :=
  Dense.suffix (start := 8) (count := 8) qL24_16 pL24_8

private noncomputable def result24 : Nat :=
  sevenBlock! L 3235 22 2 4 0 8 vL24_8

private theorem pL24_0 :
    Dense.pack (L.take 8) 3235 22 2 4 vL24_8 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_0 : Dense.pack L 3235 22 2 4 0 = result24 :=
  Dense.first (count := 8) qL24_8 pL24_0

private noncomputable def vR24_96 : Nat :=
  sevenBlock! R 3235 22 2 4 96 1 0

private theorem qR24_96 : Dense.pack (R.drop 96) 3235 22 2 4 0 = vR24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR24_88 : Nat :=
  sevenBlock! R 3235 22 2 4 88 8 vR24_96

private theorem pR24_88 :
    Dense.pack ((R.drop 88).take 8) 3235 22 2 4 vR24_96 = vR24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_88 : Dense.pack (R.drop 88) 3235 22 2 4 0 = vR24_88 :=
  Dense.suffix (start := 88) (count := 8) qR24_96 pR24_88

private noncomputable def vR24_80 : Nat :=
  sevenBlock! R 3235 22 2 4 80 8 vR24_88

private theorem pR24_80 :
    Dense.pack ((R.drop 80).take 8) 3235 22 2 4 vR24_88 = vR24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_80 : Dense.pack (R.drop 80) 3235 22 2 4 0 = vR24_80 :=
  Dense.suffix (start := 80) (count := 8) qR24_88 pR24_80

private noncomputable def vR24_72 : Nat :=
  sevenBlock! R 3235 22 2 4 72 8 vR24_80

private theorem pR24_72 :
    Dense.pack ((R.drop 72).take 8) 3235 22 2 4 vR24_80 = vR24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_72 : Dense.pack (R.drop 72) 3235 22 2 4 0 = vR24_72 :=
  Dense.suffix (start := 72) (count := 8) qR24_80 pR24_72

private noncomputable def vR24_64 : Nat :=
  sevenBlock! R 3235 22 2 4 64 8 vR24_72

private theorem pR24_64 :
    Dense.pack ((R.drop 64).take 8) 3235 22 2 4 vR24_72 = vR24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_64 : Dense.pack (R.drop 64) 3235 22 2 4 0 = vR24_64 :=
  Dense.suffix (start := 64) (count := 8) qR24_72 pR24_64

private noncomputable def vR24_56 : Nat :=
  sevenBlock! R 3235 22 2 4 56 8 vR24_64

private theorem pR24_56 :
    Dense.pack ((R.drop 56).take 8) 3235 22 2 4 vR24_64 = vR24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_56 : Dense.pack (R.drop 56) 3235 22 2 4 0 = vR24_56 :=
  Dense.suffix (start := 56) (count := 8) qR24_64 pR24_56

private noncomputable def vR24_48 : Nat :=
  sevenBlock! R 3235 22 2 4 48 8 vR24_56

private theorem pR24_48 :
    Dense.pack ((R.drop 48).take 8) 3235 22 2 4 vR24_56 = vR24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_48 : Dense.pack (R.drop 48) 3235 22 2 4 0 = vR24_48 :=
  Dense.suffix (start := 48) (count := 8) qR24_56 pR24_48

private noncomputable def vR24_40 : Nat :=
  sevenBlock! R 3235 22 2 4 40 8 vR24_48

private theorem pR24_40 :
    Dense.pack ((R.drop 40).take 8) 3235 22 2 4 vR24_48 = vR24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_40 : Dense.pack (R.drop 40) 3235 22 2 4 0 = vR24_40 :=
  Dense.suffix (start := 40) (count := 8) qR24_48 pR24_40

private noncomputable def vR24_32 : Nat :=
  sevenBlock! R 3235 22 2 4 32 8 vR24_40

private theorem pR24_32 :
    Dense.pack ((R.drop 32).take 8) 3235 22 2 4 vR24_40 = vR24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_32 : Dense.pack (R.drop 32) 3235 22 2 4 0 = vR24_32 :=
  Dense.suffix (start := 32) (count := 8) qR24_40 pR24_32

private noncomputable def vR24_24 : Nat :=
  sevenBlock! R 3235 22 2 4 24 8 vR24_32

private theorem pR24_24 :
    Dense.pack ((R.drop 24).take 8) 3235 22 2 4 vR24_32 = vR24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_24 : Dense.pack (R.drop 24) 3235 22 2 4 0 = vR24_24 :=
  Dense.suffix (start := 24) (count := 8) qR24_32 pR24_24

private noncomputable def vR24_16 : Nat :=
  sevenBlock! R 3235 22 2 4 16 8 vR24_24

private theorem pR24_16 :
    Dense.pack ((R.drop 16).take 8) 3235 22 2 4 vR24_24 = vR24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_16 : Dense.pack (R.drop 16) 3235 22 2 4 0 = vR24_16 :=
  Dense.suffix (start := 16) (count := 8) qR24_24 pR24_16

private noncomputable def vR24_8 : Nat :=
  sevenBlock! R 3235 22 2 4 8 8 vR24_16

private theorem pR24_8 :
    Dense.pack ((R.drop 8).take 8) 3235 22 2 4 vR24_16 = vR24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_8 : Dense.pack (R.drop 8) 3235 22 2 4 0 = vR24_8 :=
  Dense.suffix (start := 8) (count := 8) qR24_16 pR24_8

private theorem pR24_0 :
    Dense.pack (R.take 8) 3235 22 2 4 vR24_8 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_0 : Dense.pack R 3235 22 2 4 0 = result24 :=
  Dense.first (count := 8) qR24_8 pR24_0

private theorem check24 : Dense.widePack L 3235 22 2 4 0 = Dense.widePack R 3235 22 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL24_0,qR24_0]

private noncomputable def vL25_96 : Nat :=
  sevenBlock! L 3235 15 2 5 96 1 0

private theorem qL25_96 : Dense.pack (L.drop 96) 3235 15 2 5 0 = vL25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL25_84 : Nat :=
  sevenBlock! L 3235 15 2 5 84 12 vL25_96

private theorem pL25_84 :
    Dense.pack ((L.drop 84).take 12) 3235 15 2 5 vL25_96 = vL25_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_84 : Dense.pack (L.drop 84) 3235 15 2 5 0 = vL25_84 :=
  Dense.suffix (start := 84) (count := 12) qL25_96 pL25_84

private noncomputable def vL25_72 : Nat :=
  sevenBlock! L 3235 15 2 5 72 12 vL25_84

private theorem pL25_72 :
    Dense.pack ((L.drop 72).take 12) 3235 15 2 5 vL25_84 = vL25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_72 : Dense.pack (L.drop 72) 3235 15 2 5 0 = vL25_72 :=
  Dense.suffix (start := 72) (count := 12) qL25_84 pL25_72

private noncomputable def vL25_60 : Nat :=
  sevenBlock! L 3235 15 2 5 60 12 vL25_72

private theorem pL25_60 :
    Dense.pack ((L.drop 60).take 12) 3235 15 2 5 vL25_72 = vL25_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_60 : Dense.pack (L.drop 60) 3235 15 2 5 0 = vL25_60 :=
  Dense.suffix (start := 60) (count := 12) qL25_72 pL25_60

private noncomputable def vL25_48 : Nat :=
  sevenBlock! L 3235 15 2 5 48 12 vL25_60

private theorem pL25_48 :
    Dense.pack ((L.drop 48).take 12) 3235 15 2 5 vL25_60 = vL25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_48 : Dense.pack (L.drop 48) 3235 15 2 5 0 = vL25_48 :=
  Dense.suffix (start := 48) (count := 12) qL25_60 pL25_48

private noncomputable def vL25_36 : Nat :=
  sevenBlock! L 3235 15 2 5 36 12 vL25_48

private theorem pL25_36 :
    Dense.pack ((L.drop 36).take 12) 3235 15 2 5 vL25_48 = vL25_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_36 : Dense.pack (L.drop 36) 3235 15 2 5 0 = vL25_36 :=
  Dense.suffix (start := 36) (count := 12) qL25_48 pL25_36

private noncomputable def vL25_24 : Nat :=
  sevenBlock! L 3235 15 2 5 24 12 vL25_36

private theorem pL25_24 :
    Dense.pack ((L.drop 24).take 12) 3235 15 2 5 vL25_36 = vL25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_24 : Dense.pack (L.drop 24) 3235 15 2 5 0 = vL25_24 :=
  Dense.suffix (start := 24) (count := 12) qL25_36 pL25_24

private noncomputable def vL25_12 : Nat :=
  sevenBlock! L 3235 15 2 5 12 12 vL25_24

private theorem pL25_12 :
    Dense.pack ((L.drop 12).take 12) 3235 15 2 5 vL25_24 = vL25_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_12 : Dense.pack (L.drop 12) 3235 15 2 5 0 = vL25_12 :=
  Dense.suffix (start := 12) (count := 12) qL25_24 pL25_12

private noncomputable def result25 : Nat :=
  sevenBlock! L 3235 15 2 5 0 12 vL25_12

private theorem pL25_0 :
    Dense.pack (L.take 12) 3235 15 2 5 vL25_12 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_0 : Dense.pack L 3235 15 2 5 0 = result25 :=
  Dense.first (count := 12) qL25_12 pL25_0

private noncomputable def vR25_96 : Nat :=
  sevenBlock! R 3235 15 2 5 96 1 0

private theorem qR25_96 : Dense.pack (R.drop 96) 3235 15 2 5 0 = vR25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR25_84 : Nat :=
  sevenBlock! R 3235 15 2 5 84 12 vR25_96

private theorem pR25_84 :
    Dense.pack ((R.drop 84).take 12) 3235 15 2 5 vR25_96 = vR25_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_84 : Dense.pack (R.drop 84) 3235 15 2 5 0 = vR25_84 :=
  Dense.suffix (start := 84) (count := 12) qR25_96 pR25_84

private noncomputable def vR25_72 : Nat :=
  sevenBlock! R 3235 15 2 5 72 12 vR25_84

private theorem pR25_72 :
    Dense.pack ((R.drop 72).take 12) 3235 15 2 5 vR25_84 = vR25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_72 : Dense.pack (R.drop 72) 3235 15 2 5 0 = vR25_72 :=
  Dense.suffix (start := 72) (count := 12) qR25_84 pR25_72

private noncomputable def vR25_60 : Nat :=
  sevenBlock! R 3235 15 2 5 60 12 vR25_72

private theorem pR25_60 :
    Dense.pack ((R.drop 60).take 12) 3235 15 2 5 vR25_72 = vR25_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_60 : Dense.pack (R.drop 60) 3235 15 2 5 0 = vR25_60 :=
  Dense.suffix (start := 60) (count := 12) qR25_72 pR25_60

private noncomputable def vR25_48 : Nat :=
  sevenBlock! R 3235 15 2 5 48 12 vR25_60

private theorem pR25_48 :
    Dense.pack ((R.drop 48).take 12) 3235 15 2 5 vR25_60 = vR25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_48 : Dense.pack (R.drop 48) 3235 15 2 5 0 = vR25_48 :=
  Dense.suffix (start := 48) (count := 12) qR25_60 pR25_48

private noncomputable def vR25_36 : Nat :=
  sevenBlock! R 3235 15 2 5 36 12 vR25_48

private theorem pR25_36 :
    Dense.pack ((R.drop 36).take 12) 3235 15 2 5 vR25_48 = vR25_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_36 : Dense.pack (R.drop 36) 3235 15 2 5 0 = vR25_36 :=
  Dense.suffix (start := 36) (count := 12) qR25_48 pR25_36

private noncomputable def vR25_24 : Nat :=
  sevenBlock! R 3235 15 2 5 24 12 vR25_36

private theorem pR25_24 :
    Dense.pack ((R.drop 24).take 12) 3235 15 2 5 vR25_36 = vR25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_24 : Dense.pack (R.drop 24) 3235 15 2 5 0 = vR25_24 :=
  Dense.suffix (start := 24) (count := 12) qR25_36 pR25_24

private noncomputable def vR25_12 : Nat :=
  sevenBlock! R 3235 15 2 5 12 12 vR25_24

private theorem pR25_12 :
    Dense.pack ((R.drop 12).take 12) 3235 15 2 5 vR25_24 = vR25_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_12 : Dense.pack (R.drop 12) 3235 15 2 5 0 = vR25_12 :=
  Dense.suffix (start := 12) (count := 12) qR25_24 pR25_12

private theorem pR25_0 :
    Dense.pack (R.take 12) 3235 15 2 5 vR25_12 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_0 : Dense.pack R 3235 15 2 5 0 = result25 :=
  Dense.first (count := 12) qR25_12 pR25_0

private theorem check25 : Dense.widePack L 3235 15 2 5 0 = Dense.widePack R 3235 15 2 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL25_0,qR25_0]

theorem rowA2 : Signed.testRow L R 3235 m axis 2 = true := by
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

end Erdos699.Peaks.Eight.FlatSeven.P96
