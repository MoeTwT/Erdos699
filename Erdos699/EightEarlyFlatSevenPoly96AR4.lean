module

public import Erdos699.EightEarlyFlatSevenPoly96AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatSeven.P96
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check40 : Dense.widePack L 3235 8 4 0 0 = Dense.widePack R 3235 8 4 0 0 := by
  decide +kernel

private noncomputable def vL41_96 : Nat :=
  sevenBlock! L 3235 20 4 1 96 1 0

private theorem qL41_96 : Dense.pack (L.drop 96) 3235 20 4 1 0 = vL41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL41_84 : Nat :=
  sevenBlock! L 3235 20 4 1 84 12 vL41_96

private theorem pL41_84 :
    Dense.pack ((L.drop 84).take 12) 3235 20 4 1 vL41_96 = vL41_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_84 : Dense.pack (L.drop 84) 3235 20 4 1 0 = vL41_84 :=
  Dense.suffix (start := 84) (count := 12) qL41_96 pL41_84

private noncomputable def vL41_72 : Nat :=
  sevenBlock! L 3235 20 4 1 72 12 vL41_84

private theorem pL41_72 :
    Dense.pack ((L.drop 72).take 12) 3235 20 4 1 vL41_84 = vL41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_72 : Dense.pack (L.drop 72) 3235 20 4 1 0 = vL41_72 :=
  Dense.suffix (start := 72) (count := 12) qL41_84 pL41_72

private noncomputable def vL41_60 : Nat :=
  sevenBlock! L 3235 20 4 1 60 12 vL41_72

private theorem pL41_60 :
    Dense.pack ((L.drop 60).take 12) 3235 20 4 1 vL41_72 = vL41_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_60 : Dense.pack (L.drop 60) 3235 20 4 1 0 = vL41_60 :=
  Dense.suffix (start := 60) (count := 12) qL41_72 pL41_60

private noncomputable def vL41_48 : Nat :=
  sevenBlock! L 3235 20 4 1 48 12 vL41_60

private theorem pL41_48 :
    Dense.pack ((L.drop 48).take 12) 3235 20 4 1 vL41_60 = vL41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_48 : Dense.pack (L.drop 48) 3235 20 4 1 0 = vL41_48 :=
  Dense.suffix (start := 48) (count := 12) qL41_60 pL41_48

private noncomputable def vL41_36 : Nat :=
  sevenBlock! L 3235 20 4 1 36 12 vL41_48

private theorem pL41_36 :
    Dense.pack ((L.drop 36).take 12) 3235 20 4 1 vL41_48 = vL41_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_36 : Dense.pack (L.drop 36) 3235 20 4 1 0 = vL41_36 :=
  Dense.suffix (start := 36) (count := 12) qL41_48 pL41_36

private noncomputable def vL41_24 : Nat :=
  sevenBlock! L 3235 20 4 1 24 12 vL41_36

private theorem pL41_24 :
    Dense.pack ((L.drop 24).take 12) 3235 20 4 1 vL41_36 = vL41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_24 : Dense.pack (L.drop 24) 3235 20 4 1 0 = vL41_24 :=
  Dense.suffix (start := 24) (count := 12) qL41_36 pL41_24

private noncomputable def vL41_12 : Nat :=
  sevenBlock! L 3235 20 4 1 12 12 vL41_24

private theorem pL41_12 :
    Dense.pack ((L.drop 12).take 12) 3235 20 4 1 vL41_24 = vL41_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_12 : Dense.pack (L.drop 12) 3235 20 4 1 0 = vL41_12 :=
  Dense.suffix (start := 12) (count := 12) qL41_24 pL41_12

private noncomputable def result41 : Nat :=
  sevenBlock! L 3235 20 4 1 0 12 vL41_12

private theorem pL41_0 :
    Dense.pack (L.take 12) 3235 20 4 1 vL41_12 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_0 : Dense.pack L 3235 20 4 1 0 = result41 :=
  Dense.first (count := 12) qL41_12 pL41_0

private noncomputable def vR41_96 : Nat :=
  sevenBlock! R 3235 20 4 1 96 1 0

private theorem qR41_96 : Dense.pack (R.drop 96) 3235 20 4 1 0 = vR41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR41_84 : Nat :=
  sevenBlock! R 3235 20 4 1 84 12 vR41_96

private theorem pR41_84 :
    Dense.pack ((R.drop 84).take 12) 3235 20 4 1 vR41_96 = vR41_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_84 : Dense.pack (R.drop 84) 3235 20 4 1 0 = vR41_84 :=
  Dense.suffix (start := 84) (count := 12) qR41_96 pR41_84

private noncomputable def vR41_72 : Nat :=
  sevenBlock! R 3235 20 4 1 72 12 vR41_84

private theorem pR41_72 :
    Dense.pack ((R.drop 72).take 12) 3235 20 4 1 vR41_84 = vR41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_72 : Dense.pack (R.drop 72) 3235 20 4 1 0 = vR41_72 :=
  Dense.suffix (start := 72) (count := 12) qR41_84 pR41_72

private noncomputable def vR41_60 : Nat :=
  sevenBlock! R 3235 20 4 1 60 12 vR41_72

private theorem pR41_60 :
    Dense.pack ((R.drop 60).take 12) 3235 20 4 1 vR41_72 = vR41_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_60 : Dense.pack (R.drop 60) 3235 20 4 1 0 = vR41_60 :=
  Dense.suffix (start := 60) (count := 12) qR41_72 pR41_60

private noncomputable def vR41_48 : Nat :=
  sevenBlock! R 3235 20 4 1 48 12 vR41_60

private theorem pR41_48 :
    Dense.pack ((R.drop 48).take 12) 3235 20 4 1 vR41_60 = vR41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_48 : Dense.pack (R.drop 48) 3235 20 4 1 0 = vR41_48 :=
  Dense.suffix (start := 48) (count := 12) qR41_60 pR41_48

private noncomputable def vR41_36 : Nat :=
  sevenBlock! R 3235 20 4 1 36 12 vR41_48

private theorem pR41_36 :
    Dense.pack ((R.drop 36).take 12) 3235 20 4 1 vR41_48 = vR41_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_36 : Dense.pack (R.drop 36) 3235 20 4 1 0 = vR41_36 :=
  Dense.suffix (start := 36) (count := 12) qR41_48 pR41_36

private noncomputable def vR41_24 : Nat :=
  sevenBlock! R 3235 20 4 1 24 12 vR41_36

private theorem pR41_24 :
    Dense.pack ((R.drop 24).take 12) 3235 20 4 1 vR41_36 = vR41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_24 : Dense.pack (R.drop 24) 3235 20 4 1 0 = vR41_24 :=
  Dense.suffix (start := 24) (count := 12) qR41_36 pR41_24

private noncomputable def vR41_12 : Nat :=
  sevenBlock! R 3235 20 4 1 12 12 vR41_24

private theorem pR41_12 :
    Dense.pack ((R.drop 12).take 12) 3235 20 4 1 vR41_24 = vR41_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_12 : Dense.pack (R.drop 12) 3235 20 4 1 0 = vR41_12 :=
  Dense.suffix (start := 12) (count := 12) qR41_24 pR41_12

private theorem pR41_0 :
    Dense.pack (R.take 12) 3235 20 4 1 vR41_12 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_0 : Dense.pack R 3235 20 4 1 0 = result41 :=
  Dense.first (count := 12) qR41_12 pR41_0

private theorem check41 : Dense.widePack L 3235 20 4 1 0 = Dense.widePack R 3235 20 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL41_0,qR41_0]

private noncomputable def vL42_96 : Nat :=
  sevenBlock! L 3235 22 4 2 96 1 0

private theorem qL42_96 : Dense.pack (L.drop 96) 3235 22 4 2 0 = vL42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL42_88 : Nat :=
  sevenBlock! L 3235 22 4 2 88 8 vL42_96

private theorem pL42_88 :
    Dense.pack ((L.drop 88).take 8) 3235 22 4 2 vL42_96 = vL42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_88 : Dense.pack (L.drop 88) 3235 22 4 2 0 = vL42_88 :=
  Dense.suffix (start := 88) (count := 8) qL42_96 pL42_88

private noncomputable def vL42_80 : Nat :=
  sevenBlock! L 3235 22 4 2 80 8 vL42_88

private theorem pL42_80 :
    Dense.pack ((L.drop 80).take 8) 3235 22 4 2 vL42_88 = vL42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_80 : Dense.pack (L.drop 80) 3235 22 4 2 0 = vL42_80 :=
  Dense.suffix (start := 80) (count := 8) qL42_88 pL42_80

private noncomputable def vL42_72 : Nat :=
  sevenBlock! L 3235 22 4 2 72 8 vL42_80

private theorem pL42_72 :
    Dense.pack ((L.drop 72).take 8) 3235 22 4 2 vL42_80 = vL42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_72 : Dense.pack (L.drop 72) 3235 22 4 2 0 = vL42_72 :=
  Dense.suffix (start := 72) (count := 8) qL42_80 pL42_72

private noncomputable def vL42_64 : Nat :=
  sevenBlock! L 3235 22 4 2 64 8 vL42_72

private theorem pL42_64 :
    Dense.pack ((L.drop 64).take 8) 3235 22 4 2 vL42_72 = vL42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_64 : Dense.pack (L.drop 64) 3235 22 4 2 0 = vL42_64 :=
  Dense.suffix (start := 64) (count := 8) qL42_72 pL42_64

private noncomputable def vL42_56 : Nat :=
  sevenBlock! L 3235 22 4 2 56 8 vL42_64

private theorem pL42_56 :
    Dense.pack ((L.drop 56).take 8) 3235 22 4 2 vL42_64 = vL42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_56 : Dense.pack (L.drop 56) 3235 22 4 2 0 = vL42_56 :=
  Dense.suffix (start := 56) (count := 8) qL42_64 pL42_56

private noncomputable def vL42_48 : Nat :=
  sevenBlock! L 3235 22 4 2 48 8 vL42_56

private theorem pL42_48 :
    Dense.pack ((L.drop 48).take 8) 3235 22 4 2 vL42_56 = vL42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_48 : Dense.pack (L.drop 48) 3235 22 4 2 0 = vL42_48 :=
  Dense.suffix (start := 48) (count := 8) qL42_56 pL42_48

private noncomputable def vL42_40 : Nat :=
  sevenBlock! L 3235 22 4 2 40 8 vL42_48

private theorem pL42_40 :
    Dense.pack ((L.drop 40).take 8) 3235 22 4 2 vL42_48 = vL42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_40 : Dense.pack (L.drop 40) 3235 22 4 2 0 = vL42_40 :=
  Dense.suffix (start := 40) (count := 8) qL42_48 pL42_40

private noncomputable def vL42_32 : Nat :=
  sevenBlock! L 3235 22 4 2 32 8 vL42_40

private theorem pL42_32 :
    Dense.pack ((L.drop 32).take 8) 3235 22 4 2 vL42_40 = vL42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_32 : Dense.pack (L.drop 32) 3235 22 4 2 0 = vL42_32 :=
  Dense.suffix (start := 32) (count := 8) qL42_40 pL42_32

private noncomputable def vL42_24 : Nat :=
  sevenBlock! L 3235 22 4 2 24 8 vL42_32

private theorem pL42_24 :
    Dense.pack ((L.drop 24).take 8) 3235 22 4 2 vL42_32 = vL42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_24 : Dense.pack (L.drop 24) 3235 22 4 2 0 = vL42_24 :=
  Dense.suffix (start := 24) (count := 8) qL42_32 pL42_24

private noncomputable def vL42_16 : Nat :=
  sevenBlock! L 3235 22 4 2 16 8 vL42_24

private theorem pL42_16 :
    Dense.pack ((L.drop 16).take 8) 3235 22 4 2 vL42_24 = vL42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_16 : Dense.pack (L.drop 16) 3235 22 4 2 0 = vL42_16 :=
  Dense.suffix (start := 16) (count := 8) qL42_24 pL42_16

private noncomputable def vL42_8 : Nat :=
  sevenBlock! L 3235 22 4 2 8 8 vL42_16

private theorem pL42_8 :
    Dense.pack ((L.drop 8).take 8) 3235 22 4 2 vL42_16 = vL42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_8 : Dense.pack (L.drop 8) 3235 22 4 2 0 = vL42_8 :=
  Dense.suffix (start := 8) (count := 8) qL42_16 pL42_8

private noncomputable def result42 : Nat :=
  sevenBlock! L 3235 22 4 2 0 8 vL42_8

private theorem pL42_0 :
    Dense.pack (L.take 8) 3235 22 4 2 vL42_8 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_0 : Dense.pack L 3235 22 4 2 0 = result42 :=
  Dense.first (count := 8) qL42_8 pL42_0

private noncomputable def vR42_96 : Nat :=
  sevenBlock! R 3235 22 4 2 96 1 0

private theorem qR42_96 : Dense.pack (R.drop 96) 3235 22 4 2 0 = vR42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR42_88 : Nat :=
  sevenBlock! R 3235 22 4 2 88 8 vR42_96

private theorem pR42_88 :
    Dense.pack ((R.drop 88).take 8) 3235 22 4 2 vR42_96 = vR42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_88 : Dense.pack (R.drop 88) 3235 22 4 2 0 = vR42_88 :=
  Dense.suffix (start := 88) (count := 8) qR42_96 pR42_88

private noncomputable def vR42_80 : Nat :=
  sevenBlock! R 3235 22 4 2 80 8 vR42_88

private theorem pR42_80 :
    Dense.pack ((R.drop 80).take 8) 3235 22 4 2 vR42_88 = vR42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_80 : Dense.pack (R.drop 80) 3235 22 4 2 0 = vR42_80 :=
  Dense.suffix (start := 80) (count := 8) qR42_88 pR42_80

private noncomputable def vR42_72 : Nat :=
  sevenBlock! R 3235 22 4 2 72 8 vR42_80

private theorem pR42_72 :
    Dense.pack ((R.drop 72).take 8) 3235 22 4 2 vR42_80 = vR42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_72 : Dense.pack (R.drop 72) 3235 22 4 2 0 = vR42_72 :=
  Dense.suffix (start := 72) (count := 8) qR42_80 pR42_72

private noncomputable def vR42_64 : Nat :=
  sevenBlock! R 3235 22 4 2 64 8 vR42_72

private theorem pR42_64 :
    Dense.pack ((R.drop 64).take 8) 3235 22 4 2 vR42_72 = vR42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_64 : Dense.pack (R.drop 64) 3235 22 4 2 0 = vR42_64 :=
  Dense.suffix (start := 64) (count := 8) qR42_72 pR42_64

private noncomputable def vR42_56 : Nat :=
  sevenBlock! R 3235 22 4 2 56 8 vR42_64

private theorem pR42_56 :
    Dense.pack ((R.drop 56).take 8) 3235 22 4 2 vR42_64 = vR42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_56 : Dense.pack (R.drop 56) 3235 22 4 2 0 = vR42_56 :=
  Dense.suffix (start := 56) (count := 8) qR42_64 pR42_56

private noncomputable def vR42_48 : Nat :=
  sevenBlock! R 3235 22 4 2 48 8 vR42_56

private theorem pR42_48 :
    Dense.pack ((R.drop 48).take 8) 3235 22 4 2 vR42_56 = vR42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_48 : Dense.pack (R.drop 48) 3235 22 4 2 0 = vR42_48 :=
  Dense.suffix (start := 48) (count := 8) qR42_56 pR42_48

private noncomputable def vR42_40 : Nat :=
  sevenBlock! R 3235 22 4 2 40 8 vR42_48

private theorem pR42_40 :
    Dense.pack ((R.drop 40).take 8) 3235 22 4 2 vR42_48 = vR42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_40 : Dense.pack (R.drop 40) 3235 22 4 2 0 = vR42_40 :=
  Dense.suffix (start := 40) (count := 8) qR42_48 pR42_40

private noncomputable def vR42_32 : Nat :=
  sevenBlock! R 3235 22 4 2 32 8 vR42_40

private theorem pR42_32 :
    Dense.pack ((R.drop 32).take 8) 3235 22 4 2 vR42_40 = vR42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_32 : Dense.pack (R.drop 32) 3235 22 4 2 0 = vR42_32 :=
  Dense.suffix (start := 32) (count := 8) qR42_40 pR42_32

private noncomputable def vR42_24 : Nat :=
  sevenBlock! R 3235 22 4 2 24 8 vR42_32

private theorem pR42_24 :
    Dense.pack ((R.drop 24).take 8) 3235 22 4 2 vR42_32 = vR42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_24 : Dense.pack (R.drop 24) 3235 22 4 2 0 = vR42_24 :=
  Dense.suffix (start := 24) (count := 8) qR42_32 pR42_24

private noncomputable def vR42_16 : Nat :=
  sevenBlock! R 3235 22 4 2 16 8 vR42_24

private theorem pR42_16 :
    Dense.pack ((R.drop 16).take 8) 3235 22 4 2 vR42_24 = vR42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_16 : Dense.pack (R.drop 16) 3235 22 4 2 0 = vR42_16 :=
  Dense.suffix (start := 16) (count := 8) qR42_24 pR42_16

private noncomputable def vR42_8 : Nat :=
  sevenBlock! R 3235 22 4 2 8 8 vR42_16

private theorem pR42_8 :
    Dense.pack ((R.drop 8).take 8) 3235 22 4 2 vR42_16 = vR42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_8 : Dense.pack (R.drop 8) 3235 22 4 2 0 = vR42_8 :=
  Dense.suffix (start := 8) (count := 8) qR42_16 pR42_8

private theorem pR42_0 :
    Dense.pack (R.take 8) 3235 22 4 2 vR42_8 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_0 : Dense.pack R 3235 22 4 2 0 = result42 :=
  Dense.first (count := 8) qR42_8 pR42_0

private theorem check42 : Dense.widePack L 3235 22 4 2 0 = Dense.widePack R 3235 22 4 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL42_0,qR42_0]

private noncomputable def vL43_96 : Nat :=
  sevenBlock! L 3235 26 4 3 96 1 0

private theorem qL43_96 : Dense.pack (L.drop 96) 3235 26 4 3 0 = vL43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL43_88 : Nat :=
  sevenBlock! L 3235 26 4 3 88 8 vL43_96

private theorem pL43_88 :
    Dense.pack ((L.drop 88).take 8) 3235 26 4 3 vL43_96 = vL43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_88 : Dense.pack (L.drop 88) 3235 26 4 3 0 = vL43_88 :=
  Dense.suffix (start := 88) (count := 8) qL43_96 pL43_88

private noncomputable def vL43_80 : Nat :=
  sevenBlock! L 3235 26 4 3 80 8 vL43_88

private theorem pL43_80 :
    Dense.pack ((L.drop 80).take 8) 3235 26 4 3 vL43_88 = vL43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_80 : Dense.pack (L.drop 80) 3235 26 4 3 0 = vL43_80 :=
  Dense.suffix (start := 80) (count := 8) qL43_88 pL43_80

private noncomputable def vL43_72 : Nat :=
  sevenBlock! L 3235 26 4 3 72 8 vL43_80

private theorem pL43_72 :
    Dense.pack ((L.drop 72).take 8) 3235 26 4 3 vL43_80 = vL43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_72 : Dense.pack (L.drop 72) 3235 26 4 3 0 = vL43_72 :=
  Dense.suffix (start := 72) (count := 8) qL43_80 pL43_72

private noncomputable def vL43_64 : Nat :=
  sevenBlock! L 3235 26 4 3 64 8 vL43_72

private theorem pL43_64 :
    Dense.pack ((L.drop 64).take 8) 3235 26 4 3 vL43_72 = vL43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_64 : Dense.pack (L.drop 64) 3235 26 4 3 0 = vL43_64 :=
  Dense.suffix (start := 64) (count := 8) qL43_72 pL43_64

private noncomputable def vL43_56 : Nat :=
  sevenBlock! L 3235 26 4 3 56 8 vL43_64

private theorem pL43_56 :
    Dense.pack ((L.drop 56).take 8) 3235 26 4 3 vL43_64 = vL43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_56 : Dense.pack (L.drop 56) 3235 26 4 3 0 = vL43_56 :=
  Dense.suffix (start := 56) (count := 8) qL43_64 pL43_56

private noncomputable def vL43_48 : Nat :=
  sevenBlock! L 3235 26 4 3 48 8 vL43_56

private theorem pL43_48 :
    Dense.pack ((L.drop 48).take 8) 3235 26 4 3 vL43_56 = vL43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_48 : Dense.pack (L.drop 48) 3235 26 4 3 0 = vL43_48 :=
  Dense.suffix (start := 48) (count := 8) qL43_56 pL43_48

private noncomputable def vL43_40 : Nat :=
  sevenBlock! L 3235 26 4 3 40 8 vL43_48

private theorem pL43_40 :
    Dense.pack ((L.drop 40).take 8) 3235 26 4 3 vL43_48 = vL43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_40 : Dense.pack (L.drop 40) 3235 26 4 3 0 = vL43_40 :=
  Dense.suffix (start := 40) (count := 8) qL43_48 pL43_40

private noncomputable def vL43_32 : Nat :=
  sevenBlock! L 3235 26 4 3 32 8 vL43_40

private theorem pL43_32 :
    Dense.pack ((L.drop 32).take 8) 3235 26 4 3 vL43_40 = vL43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_32 : Dense.pack (L.drop 32) 3235 26 4 3 0 = vL43_32 :=
  Dense.suffix (start := 32) (count := 8) qL43_40 pL43_32

private noncomputable def vL43_24 : Nat :=
  sevenBlock! L 3235 26 4 3 24 8 vL43_32

private theorem pL43_24 :
    Dense.pack ((L.drop 24).take 8) 3235 26 4 3 vL43_32 = vL43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_24 : Dense.pack (L.drop 24) 3235 26 4 3 0 = vL43_24 :=
  Dense.suffix (start := 24) (count := 8) qL43_32 pL43_24

private noncomputable def vL43_16 : Nat :=
  sevenBlock! L 3235 26 4 3 16 8 vL43_24

private theorem pL43_16 :
    Dense.pack ((L.drop 16).take 8) 3235 26 4 3 vL43_24 = vL43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_16 : Dense.pack (L.drop 16) 3235 26 4 3 0 = vL43_16 :=
  Dense.suffix (start := 16) (count := 8) qL43_24 pL43_16

private noncomputable def vL43_8 : Nat :=
  sevenBlock! L 3235 26 4 3 8 8 vL43_16

private theorem pL43_8 :
    Dense.pack ((L.drop 8).take 8) 3235 26 4 3 vL43_16 = vL43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_8 : Dense.pack (L.drop 8) 3235 26 4 3 0 = vL43_8 :=
  Dense.suffix (start := 8) (count := 8) qL43_16 pL43_8

private noncomputable def result43 : Nat :=
  sevenBlock! L 3235 26 4 3 0 8 vL43_8

private theorem pL43_0 :
    Dense.pack (L.take 8) 3235 26 4 3 vL43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_0 : Dense.pack L 3235 26 4 3 0 = result43 :=
  Dense.first (count := 8) qL43_8 pL43_0

private noncomputable def vR43_96 : Nat :=
  sevenBlock! R 3235 26 4 3 96 1 0

private theorem qR43_96 : Dense.pack (R.drop 96) 3235 26 4 3 0 = vR43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR43_88 : Nat :=
  sevenBlock! R 3235 26 4 3 88 8 vR43_96

private theorem pR43_88 :
    Dense.pack ((R.drop 88).take 8) 3235 26 4 3 vR43_96 = vR43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_88 : Dense.pack (R.drop 88) 3235 26 4 3 0 = vR43_88 :=
  Dense.suffix (start := 88) (count := 8) qR43_96 pR43_88

private noncomputable def vR43_80 : Nat :=
  sevenBlock! R 3235 26 4 3 80 8 vR43_88

private theorem pR43_80 :
    Dense.pack ((R.drop 80).take 8) 3235 26 4 3 vR43_88 = vR43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_80 : Dense.pack (R.drop 80) 3235 26 4 3 0 = vR43_80 :=
  Dense.suffix (start := 80) (count := 8) qR43_88 pR43_80

private noncomputable def vR43_72 : Nat :=
  sevenBlock! R 3235 26 4 3 72 8 vR43_80

private theorem pR43_72 :
    Dense.pack ((R.drop 72).take 8) 3235 26 4 3 vR43_80 = vR43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_72 : Dense.pack (R.drop 72) 3235 26 4 3 0 = vR43_72 :=
  Dense.suffix (start := 72) (count := 8) qR43_80 pR43_72

private noncomputable def vR43_64 : Nat :=
  sevenBlock! R 3235 26 4 3 64 8 vR43_72

private theorem pR43_64 :
    Dense.pack ((R.drop 64).take 8) 3235 26 4 3 vR43_72 = vR43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_64 : Dense.pack (R.drop 64) 3235 26 4 3 0 = vR43_64 :=
  Dense.suffix (start := 64) (count := 8) qR43_72 pR43_64

private noncomputable def vR43_56 : Nat :=
  sevenBlock! R 3235 26 4 3 56 8 vR43_64

private theorem pR43_56 :
    Dense.pack ((R.drop 56).take 8) 3235 26 4 3 vR43_64 = vR43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_56 : Dense.pack (R.drop 56) 3235 26 4 3 0 = vR43_56 :=
  Dense.suffix (start := 56) (count := 8) qR43_64 pR43_56

private noncomputable def vR43_48 : Nat :=
  sevenBlock! R 3235 26 4 3 48 8 vR43_56

private theorem pR43_48 :
    Dense.pack ((R.drop 48).take 8) 3235 26 4 3 vR43_56 = vR43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_48 : Dense.pack (R.drop 48) 3235 26 4 3 0 = vR43_48 :=
  Dense.suffix (start := 48) (count := 8) qR43_56 pR43_48

private noncomputable def vR43_40 : Nat :=
  sevenBlock! R 3235 26 4 3 40 8 vR43_48

private theorem pR43_40 :
    Dense.pack ((R.drop 40).take 8) 3235 26 4 3 vR43_48 = vR43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_40 : Dense.pack (R.drop 40) 3235 26 4 3 0 = vR43_40 :=
  Dense.suffix (start := 40) (count := 8) qR43_48 pR43_40

private noncomputable def vR43_32 : Nat :=
  sevenBlock! R 3235 26 4 3 32 8 vR43_40

private theorem pR43_32 :
    Dense.pack ((R.drop 32).take 8) 3235 26 4 3 vR43_40 = vR43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_32 : Dense.pack (R.drop 32) 3235 26 4 3 0 = vR43_32 :=
  Dense.suffix (start := 32) (count := 8) qR43_40 pR43_32

private noncomputable def vR43_24 : Nat :=
  sevenBlock! R 3235 26 4 3 24 8 vR43_32

private theorem pR43_24 :
    Dense.pack ((R.drop 24).take 8) 3235 26 4 3 vR43_32 = vR43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_24 : Dense.pack (R.drop 24) 3235 26 4 3 0 = vR43_24 :=
  Dense.suffix (start := 24) (count := 8) qR43_32 pR43_24

private noncomputable def vR43_16 : Nat :=
  sevenBlock! R 3235 26 4 3 16 8 vR43_24

private theorem pR43_16 :
    Dense.pack ((R.drop 16).take 8) 3235 26 4 3 vR43_24 = vR43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_16 : Dense.pack (R.drop 16) 3235 26 4 3 0 = vR43_16 :=
  Dense.suffix (start := 16) (count := 8) qR43_24 pR43_16

private noncomputable def vR43_8 : Nat :=
  sevenBlock! R 3235 26 4 3 8 8 vR43_16

private theorem pR43_8 :
    Dense.pack ((R.drop 8).take 8) 3235 26 4 3 vR43_16 = vR43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_8 : Dense.pack (R.drop 8) 3235 26 4 3 0 = vR43_8 :=
  Dense.suffix (start := 8) (count := 8) qR43_16 pR43_8

private theorem pR43_0 :
    Dense.pack (R.take 8) 3235 26 4 3 vR43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_0 : Dense.pack R 3235 26 4 3 0 = result43 :=
  Dense.first (count := 8) qR43_8 pR43_0

private theorem check43 : Dense.widePack L 3235 26 4 3 0 = Dense.widePack R 3235 26 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL43_0,qR43_0]

theorem rowA4 : Signed.testRow L R 3235 m axis 4 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 4 := ht
  interval_cases t
  · exact Or.inr check40
  · exact Or.inr check41
  · exact Or.inr check42
  · exact Or.inr check43

end Erdos699.Peaks.Eight.FlatSeven.P96
