module

public import Erdos699.EightEarlySides1620Poly102AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 3 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1620.P102
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL30_96 : Nat :=
  sevenBlock! L 2410 24 3 0 96 7 0

private theorem qL30_96 : Dense.pack (L.drop 96) 2410 24 3 0 0 = vL30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL30_88 : Nat :=
  sevenBlock! L 2410 24 3 0 88 8 vL30_96

private theorem pL30_88 :
    Dense.pack ((L.drop 88).take 8) 2410 24 3 0 vL30_96 = vL30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_88 : Dense.pack (L.drop 88) 2410 24 3 0 0 = vL30_88 :=
  Dense.suffix (start := 88) (count := 8) qL30_96 pL30_88

private noncomputable def vL30_80 : Nat :=
  sevenBlock! L 2410 24 3 0 80 8 vL30_88

private theorem pL30_80 :
    Dense.pack ((L.drop 80).take 8) 2410 24 3 0 vL30_88 = vL30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_80 : Dense.pack (L.drop 80) 2410 24 3 0 0 = vL30_80 :=
  Dense.suffix (start := 80) (count := 8) qL30_88 pL30_80

private noncomputable def vL30_72 : Nat :=
  sevenBlock! L 2410 24 3 0 72 8 vL30_80

private theorem pL30_72 :
    Dense.pack ((L.drop 72).take 8) 2410 24 3 0 vL30_80 = vL30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_72 : Dense.pack (L.drop 72) 2410 24 3 0 0 = vL30_72 :=
  Dense.suffix (start := 72) (count := 8) qL30_80 pL30_72

private noncomputable def vL30_64 : Nat :=
  sevenBlock! L 2410 24 3 0 64 8 vL30_72

private theorem pL30_64 :
    Dense.pack ((L.drop 64).take 8) 2410 24 3 0 vL30_72 = vL30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_64 : Dense.pack (L.drop 64) 2410 24 3 0 0 = vL30_64 :=
  Dense.suffix (start := 64) (count := 8) qL30_72 pL30_64

private noncomputable def vL30_56 : Nat :=
  sevenBlock! L 2410 24 3 0 56 8 vL30_64

private theorem pL30_56 :
    Dense.pack ((L.drop 56).take 8) 2410 24 3 0 vL30_64 = vL30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_56 : Dense.pack (L.drop 56) 2410 24 3 0 0 = vL30_56 :=
  Dense.suffix (start := 56) (count := 8) qL30_64 pL30_56

private noncomputable def vL30_48 : Nat :=
  sevenBlock! L 2410 24 3 0 48 8 vL30_56

private theorem pL30_48 :
    Dense.pack ((L.drop 48).take 8) 2410 24 3 0 vL30_56 = vL30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_48 : Dense.pack (L.drop 48) 2410 24 3 0 0 = vL30_48 :=
  Dense.suffix (start := 48) (count := 8) qL30_56 pL30_48

private noncomputable def vL30_40 : Nat :=
  sevenBlock! L 2410 24 3 0 40 8 vL30_48

private theorem pL30_40 :
    Dense.pack ((L.drop 40).take 8) 2410 24 3 0 vL30_48 = vL30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_40 : Dense.pack (L.drop 40) 2410 24 3 0 0 = vL30_40 :=
  Dense.suffix (start := 40) (count := 8) qL30_48 pL30_40

private noncomputable def vL30_32 : Nat :=
  sevenBlock! L 2410 24 3 0 32 8 vL30_40

private theorem pL30_32 :
    Dense.pack ((L.drop 32).take 8) 2410 24 3 0 vL30_40 = vL30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_32 : Dense.pack (L.drop 32) 2410 24 3 0 0 = vL30_32 :=
  Dense.suffix (start := 32) (count := 8) qL30_40 pL30_32

private noncomputable def vL30_24 : Nat :=
  sevenBlock! L 2410 24 3 0 24 8 vL30_32

private theorem pL30_24 :
    Dense.pack ((L.drop 24).take 8) 2410 24 3 0 vL30_32 = vL30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_24 : Dense.pack (L.drop 24) 2410 24 3 0 0 = vL30_24 :=
  Dense.suffix (start := 24) (count := 8) qL30_32 pL30_24

private noncomputable def vL30_16 : Nat :=
  sevenBlock! L 2410 24 3 0 16 8 vL30_24

private theorem pL30_16 :
    Dense.pack ((L.drop 16).take 8) 2410 24 3 0 vL30_24 = vL30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_16 : Dense.pack (L.drop 16) 2410 24 3 0 0 = vL30_16 :=
  Dense.suffix (start := 16) (count := 8) qL30_24 pL30_16

private noncomputable def vL30_8 : Nat :=
  sevenBlock! L 2410 24 3 0 8 8 vL30_16

private theorem pL30_8 :
    Dense.pack ((L.drop 8).take 8) 2410 24 3 0 vL30_16 = vL30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_8 : Dense.pack (L.drop 8) 2410 24 3 0 0 = vL30_8 :=
  Dense.suffix (start := 8) (count := 8) qL30_16 pL30_8

private noncomputable def result30 : Nat :=
  sevenBlock! L 2410 24 3 0 0 8 vL30_8

private theorem pL30_0 :
    Dense.pack (L.take 8) 2410 24 3 0 vL30_8 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_0 : Dense.pack L 2410 24 3 0 0 = result30 :=
  Dense.first (count := 8) qL30_8 pL30_0

private noncomputable def vR30_96 : Nat :=
  sevenBlock! R 2410 24 3 0 96 7 0

private theorem qR30_96 : Dense.pack (R.drop 96) 2410 24 3 0 0 = vR30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR30_88 : Nat :=
  sevenBlock! R 2410 24 3 0 88 8 vR30_96

private theorem pR30_88 :
    Dense.pack ((R.drop 88).take 8) 2410 24 3 0 vR30_96 = vR30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_88 : Dense.pack (R.drop 88) 2410 24 3 0 0 = vR30_88 :=
  Dense.suffix (start := 88) (count := 8) qR30_96 pR30_88

private noncomputable def vR30_80 : Nat :=
  sevenBlock! R 2410 24 3 0 80 8 vR30_88

private theorem pR30_80 :
    Dense.pack ((R.drop 80).take 8) 2410 24 3 0 vR30_88 = vR30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_80 : Dense.pack (R.drop 80) 2410 24 3 0 0 = vR30_80 :=
  Dense.suffix (start := 80) (count := 8) qR30_88 pR30_80

private noncomputable def vR30_72 : Nat :=
  sevenBlock! R 2410 24 3 0 72 8 vR30_80

private theorem pR30_72 :
    Dense.pack ((R.drop 72).take 8) 2410 24 3 0 vR30_80 = vR30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_72 : Dense.pack (R.drop 72) 2410 24 3 0 0 = vR30_72 :=
  Dense.suffix (start := 72) (count := 8) qR30_80 pR30_72

private noncomputable def vR30_64 : Nat :=
  sevenBlock! R 2410 24 3 0 64 8 vR30_72

private theorem pR30_64 :
    Dense.pack ((R.drop 64).take 8) 2410 24 3 0 vR30_72 = vR30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_64 : Dense.pack (R.drop 64) 2410 24 3 0 0 = vR30_64 :=
  Dense.suffix (start := 64) (count := 8) qR30_72 pR30_64

private noncomputable def vR30_56 : Nat :=
  sevenBlock! R 2410 24 3 0 56 8 vR30_64

private theorem pR30_56 :
    Dense.pack ((R.drop 56).take 8) 2410 24 3 0 vR30_64 = vR30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_56 : Dense.pack (R.drop 56) 2410 24 3 0 0 = vR30_56 :=
  Dense.suffix (start := 56) (count := 8) qR30_64 pR30_56

private noncomputable def vR30_48 : Nat :=
  sevenBlock! R 2410 24 3 0 48 8 vR30_56

private theorem pR30_48 :
    Dense.pack ((R.drop 48).take 8) 2410 24 3 0 vR30_56 = vR30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_48 : Dense.pack (R.drop 48) 2410 24 3 0 0 = vR30_48 :=
  Dense.suffix (start := 48) (count := 8) qR30_56 pR30_48

private noncomputable def vR30_40 : Nat :=
  sevenBlock! R 2410 24 3 0 40 8 vR30_48

private theorem pR30_40 :
    Dense.pack ((R.drop 40).take 8) 2410 24 3 0 vR30_48 = vR30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_40 : Dense.pack (R.drop 40) 2410 24 3 0 0 = vR30_40 :=
  Dense.suffix (start := 40) (count := 8) qR30_48 pR30_40

private noncomputable def vR30_32 : Nat :=
  sevenBlock! R 2410 24 3 0 32 8 vR30_40

private theorem pR30_32 :
    Dense.pack ((R.drop 32).take 8) 2410 24 3 0 vR30_40 = vR30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_32 : Dense.pack (R.drop 32) 2410 24 3 0 0 = vR30_32 :=
  Dense.suffix (start := 32) (count := 8) qR30_40 pR30_32

private noncomputable def vR30_24 : Nat :=
  sevenBlock! R 2410 24 3 0 24 8 vR30_32

private theorem pR30_24 :
    Dense.pack ((R.drop 24).take 8) 2410 24 3 0 vR30_32 = vR30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_24 : Dense.pack (R.drop 24) 2410 24 3 0 0 = vR30_24 :=
  Dense.suffix (start := 24) (count := 8) qR30_32 pR30_24

private noncomputable def vR30_16 : Nat :=
  sevenBlock! R 2410 24 3 0 16 8 vR30_24

private theorem pR30_16 :
    Dense.pack ((R.drop 16).take 8) 2410 24 3 0 vR30_24 = vR30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_16 : Dense.pack (R.drop 16) 2410 24 3 0 0 = vR30_16 :=
  Dense.suffix (start := 16) (count := 8) qR30_24 pR30_16

private noncomputable def vR30_8 : Nat :=
  sevenBlock! R 2410 24 3 0 8 8 vR30_16

private theorem pR30_8 :
    Dense.pack ((R.drop 8).take 8) 2410 24 3 0 vR30_16 = vR30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_8 : Dense.pack (R.drop 8) 2410 24 3 0 0 = vR30_8 :=
  Dense.suffix (start := 8) (count := 8) qR30_16 pR30_8

private theorem pR30_0 :
    Dense.pack (R.take 8) 2410 24 3 0 vR30_8 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_0 : Dense.pack R 2410 24 3 0 0 = result30 :=
  Dense.first (count := 8) qR30_8 pR30_0

private theorem check30 : Dense.widePack L 2410 24 3 0 0 = Dense.widePack R 2410 24 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL30_0,qR30_0]

private noncomputable def vL31_96 : Nat :=
  sevenBlock! L 2410 21 3 1 96 7 0

private theorem qL31_96 : Dense.pack (L.drop 96) 2410 21 3 1 0 = vL31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL31_84 : Nat :=
  sevenBlock! L 2410 21 3 1 84 12 vL31_96

private theorem pL31_84 :
    Dense.pack ((L.drop 84).take 12) 2410 21 3 1 vL31_96 = vL31_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_84 : Dense.pack (L.drop 84) 2410 21 3 1 0 = vL31_84 :=
  Dense.suffix (start := 84) (count := 12) qL31_96 pL31_84

private noncomputable def vL31_72 : Nat :=
  sevenBlock! L 2410 21 3 1 72 12 vL31_84

private theorem pL31_72 :
    Dense.pack ((L.drop 72).take 12) 2410 21 3 1 vL31_84 = vL31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_72 : Dense.pack (L.drop 72) 2410 21 3 1 0 = vL31_72 :=
  Dense.suffix (start := 72) (count := 12) qL31_84 pL31_72

private noncomputable def vL31_60 : Nat :=
  sevenBlock! L 2410 21 3 1 60 12 vL31_72

private theorem pL31_60 :
    Dense.pack ((L.drop 60).take 12) 2410 21 3 1 vL31_72 = vL31_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_60 : Dense.pack (L.drop 60) 2410 21 3 1 0 = vL31_60 :=
  Dense.suffix (start := 60) (count := 12) qL31_72 pL31_60

private noncomputable def vL31_48 : Nat :=
  sevenBlock! L 2410 21 3 1 48 12 vL31_60

private theorem pL31_48 :
    Dense.pack ((L.drop 48).take 12) 2410 21 3 1 vL31_60 = vL31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_48 : Dense.pack (L.drop 48) 2410 21 3 1 0 = vL31_48 :=
  Dense.suffix (start := 48) (count := 12) qL31_60 pL31_48

private noncomputable def vL31_36 : Nat :=
  sevenBlock! L 2410 21 3 1 36 12 vL31_48

private theorem pL31_36 :
    Dense.pack ((L.drop 36).take 12) 2410 21 3 1 vL31_48 = vL31_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_36 : Dense.pack (L.drop 36) 2410 21 3 1 0 = vL31_36 :=
  Dense.suffix (start := 36) (count := 12) qL31_48 pL31_36

private noncomputable def vL31_24 : Nat :=
  sevenBlock! L 2410 21 3 1 24 12 vL31_36

private theorem pL31_24 :
    Dense.pack ((L.drop 24).take 12) 2410 21 3 1 vL31_36 = vL31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_24 : Dense.pack (L.drop 24) 2410 21 3 1 0 = vL31_24 :=
  Dense.suffix (start := 24) (count := 12) qL31_36 pL31_24

private noncomputable def vL31_12 : Nat :=
  sevenBlock! L 2410 21 3 1 12 12 vL31_24

private theorem pL31_12 :
    Dense.pack ((L.drop 12).take 12) 2410 21 3 1 vL31_24 = vL31_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_12 : Dense.pack (L.drop 12) 2410 21 3 1 0 = vL31_12 :=
  Dense.suffix (start := 12) (count := 12) qL31_24 pL31_12

private noncomputable def result31 : Nat :=
  sevenBlock! L 2410 21 3 1 0 12 vL31_12

private theorem pL31_0 :
    Dense.pack (L.take 12) 2410 21 3 1 vL31_12 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_0 : Dense.pack L 2410 21 3 1 0 = result31 :=
  Dense.first (count := 12) qL31_12 pL31_0

private noncomputable def vR31_96 : Nat :=
  sevenBlock! R 2410 21 3 1 96 7 0

private theorem qR31_96 : Dense.pack (R.drop 96) 2410 21 3 1 0 = vR31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR31_84 : Nat :=
  sevenBlock! R 2410 21 3 1 84 12 vR31_96

private theorem pR31_84 :
    Dense.pack ((R.drop 84).take 12) 2410 21 3 1 vR31_96 = vR31_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_84 : Dense.pack (R.drop 84) 2410 21 3 1 0 = vR31_84 :=
  Dense.suffix (start := 84) (count := 12) qR31_96 pR31_84

private noncomputable def vR31_72 : Nat :=
  sevenBlock! R 2410 21 3 1 72 12 vR31_84

private theorem pR31_72 :
    Dense.pack ((R.drop 72).take 12) 2410 21 3 1 vR31_84 = vR31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_72 : Dense.pack (R.drop 72) 2410 21 3 1 0 = vR31_72 :=
  Dense.suffix (start := 72) (count := 12) qR31_84 pR31_72

private noncomputable def vR31_60 : Nat :=
  sevenBlock! R 2410 21 3 1 60 12 vR31_72

private theorem pR31_60 :
    Dense.pack ((R.drop 60).take 12) 2410 21 3 1 vR31_72 = vR31_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_60 : Dense.pack (R.drop 60) 2410 21 3 1 0 = vR31_60 :=
  Dense.suffix (start := 60) (count := 12) qR31_72 pR31_60

private noncomputable def vR31_48 : Nat :=
  sevenBlock! R 2410 21 3 1 48 12 vR31_60

private theorem pR31_48 :
    Dense.pack ((R.drop 48).take 12) 2410 21 3 1 vR31_60 = vR31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_48 : Dense.pack (R.drop 48) 2410 21 3 1 0 = vR31_48 :=
  Dense.suffix (start := 48) (count := 12) qR31_60 pR31_48

private noncomputable def vR31_36 : Nat :=
  sevenBlock! R 2410 21 3 1 36 12 vR31_48

private theorem pR31_36 :
    Dense.pack ((R.drop 36).take 12) 2410 21 3 1 vR31_48 = vR31_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_36 : Dense.pack (R.drop 36) 2410 21 3 1 0 = vR31_36 :=
  Dense.suffix (start := 36) (count := 12) qR31_48 pR31_36

private noncomputable def vR31_24 : Nat :=
  sevenBlock! R 2410 21 3 1 24 12 vR31_36

private theorem pR31_24 :
    Dense.pack ((R.drop 24).take 12) 2410 21 3 1 vR31_36 = vR31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_24 : Dense.pack (R.drop 24) 2410 21 3 1 0 = vR31_24 :=
  Dense.suffix (start := 24) (count := 12) qR31_36 pR31_24

private noncomputable def vR31_12 : Nat :=
  sevenBlock! R 2410 21 3 1 12 12 vR31_24

private theorem pR31_12 :
    Dense.pack ((R.drop 12).take 12) 2410 21 3 1 vR31_24 = vR31_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_12 : Dense.pack (R.drop 12) 2410 21 3 1 0 = vR31_12 :=
  Dense.suffix (start := 12) (count := 12) qR31_24 pR31_12

private theorem pR31_0 :
    Dense.pack (R.take 12) 2410 21 3 1 vR31_12 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_0 : Dense.pack R 2410 21 3 1 0 = result31 :=
  Dense.first (count := 12) qR31_12 pR31_0

private theorem check31 : Dense.widePack L 2410 21 3 1 0 = Dense.widePack R 2410 21 3 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL31_0,qR31_0]

private noncomputable def vL32_96 : Nat :=
  sevenBlock! L 2410 18 3 2 96 7 0

private theorem qL32_96 : Dense.pack (L.drop 96) 2410 18 3 2 0 = vL32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL32_84 : Nat :=
  sevenBlock! L 2410 18 3 2 84 12 vL32_96

private theorem pL32_84 :
    Dense.pack ((L.drop 84).take 12) 2410 18 3 2 vL32_96 = vL32_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_84 : Dense.pack (L.drop 84) 2410 18 3 2 0 = vL32_84 :=
  Dense.suffix (start := 84) (count := 12) qL32_96 pL32_84

private noncomputable def vL32_72 : Nat :=
  sevenBlock! L 2410 18 3 2 72 12 vL32_84

private theorem pL32_72 :
    Dense.pack ((L.drop 72).take 12) 2410 18 3 2 vL32_84 = vL32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_72 : Dense.pack (L.drop 72) 2410 18 3 2 0 = vL32_72 :=
  Dense.suffix (start := 72) (count := 12) qL32_84 pL32_72

private noncomputable def vL32_60 : Nat :=
  sevenBlock! L 2410 18 3 2 60 12 vL32_72

private theorem pL32_60 :
    Dense.pack ((L.drop 60).take 12) 2410 18 3 2 vL32_72 = vL32_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_60 : Dense.pack (L.drop 60) 2410 18 3 2 0 = vL32_60 :=
  Dense.suffix (start := 60) (count := 12) qL32_72 pL32_60

private noncomputable def vL32_48 : Nat :=
  sevenBlock! L 2410 18 3 2 48 12 vL32_60

private theorem pL32_48 :
    Dense.pack ((L.drop 48).take 12) 2410 18 3 2 vL32_60 = vL32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_48 : Dense.pack (L.drop 48) 2410 18 3 2 0 = vL32_48 :=
  Dense.suffix (start := 48) (count := 12) qL32_60 pL32_48

private noncomputable def vL32_36 : Nat :=
  sevenBlock! L 2410 18 3 2 36 12 vL32_48

private theorem pL32_36 :
    Dense.pack ((L.drop 36).take 12) 2410 18 3 2 vL32_48 = vL32_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_36 : Dense.pack (L.drop 36) 2410 18 3 2 0 = vL32_36 :=
  Dense.suffix (start := 36) (count := 12) qL32_48 pL32_36

private noncomputable def vL32_24 : Nat :=
  sevenBlock! L 2410 18 3 2 24 12 vL32_36

private theorem pL32_24 :
    Dense.pack ((L.drop 24).take 12) 2410 18 3 2 vL32_36 = vL32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_24 : Dense.pack (L.drop 24) 2410 18 3 2 0 = vL32_24 :=
  Dense.suffix (start := 24) (count := 12) qL32_36 pL32_24

private noncomputable def vL32_12 : Nat :=
  sevenBlock! L 2410 18 3 2 12 12 vL32_24

private theorem pL32_12 :
    Dense.pack ((L.drop 12).take 12) 2410 18 3 2 vL32_24 = vL32_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_12 : Dense.pack (L.drop 12) 2410 18 3 2 0 = vL32_12 :=
  Dense.suffix (start := 12) (count := 12) qL32_24 pL32_12

private noncomputable def result32 : Nat :=
  sevenBlock! L 2410 18 3 2 0 12 vL32_12

private theorem pL32_0 :
    Dense.pack (L.take 12) 2410 18 3 2 vL32_12 = result32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_0 : Dense.pack L 2410 18 3 2 0 = result32 :=
  Dense.first (count := 12) qL32_12 pL32_0

private noncomputable def vR32_96 : Nat :=
  sevenBlock! R 2410 18 3 2 96 7 0

private theorem qR32_96 : Dense.pack (R.drop 96) 2410 18 3 2 0 = vR32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR32_84 : Nat :=
  sevenBlock! R 2410 18 3 2 84 12 vR32_96

private theorem pR32_84 :
    Dense.pack ((R.drop 84).take 12) 2410 18 3 2 vR32_96 = vR32_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_84 : Dense.pack (R.drop 84) 2410 18 3 2 0 = vR32_84 :=
  Dense.suffix (start := 84) (count := 12) qR32_96 pR32_84

private noncomputable def vR32_72 : Nat :=
  sevenBlock! R 2410 18 3 2 72 12 vR32_84

private theorem pR32_72 :
    Dense.pack ((R.drop 72).take 12) 2410 18 3 2 vR32_84 = vR32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_72 : Dense.pack (R.drop 72) 2410 18 3 2 0 = vR32_72 :=
  Dense.suffix (start := 72) (count := 12) qR32_84 pR32_72

private noncomputable def vR32_60 : Nat :=
  sevenBlock! R 2410 18 3 2 60 12 vR32_72

private theorem pR32_60 :
    Dense.pack ((R.drop 60).take 12) 2410 18 3 2 vR32_72 = vR32_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_60 : Dense.pack (R.drop 60) 2410 18 3 2 0 = vR32_60 :=
  Dense.suffix (start := 60) (count := 12) qR32_72 pR32_60

private noncomputable def vR32_48 : Nat :=
  sevenBlock! R 2410 18 3 2 48 12 vR32_60

private theorem pR32_48 :
    Dense.pack ((R.drop 48).take 12) 2410 18 3 2 vR32_60 = vR32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_48 : Dense.pack (R.drop 48) 2410 18 3 2 0 = vR32_48 :=
  Dense.suffix (start := 48) (count := 12) qR32_60 pR32_48

private noncomputable def vR32_36 : Nat :=
  sevenBlock! R 2410 18 3 2 36 12 vR32_48

private theorem pR32_36 :
    Dense.pack ((R.drop 36).take 12) 2410 18 3 2 vR32_48 = vR32_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_36 : Dense.pack (R.drop 36) 2410 18 3 2 0 = vR32_36 :=
  Dense.suffix (start := 36) (count := 12) qR32_48 pR32_36

private noncomputable def vR32_24 : Nat :=
  sevenBlock! R 2410 18 3 2 24 12 vR32_36

private theorem pR32_24 :
    Dense.pack ((R.drop 24).take 12) 2410 18 3 2 vR32_36 = vR32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_24 : Dense.pack (R.drop 24) 2410 18 3 2 0 = vR32_24 :=
  Dense.suffix (start := 24) (count := 12) qR32_36 pR32_24

private noncomputable def vR32_12 : Nat :=
  sevenBlock! R 2410 18 3 2 12 12 vR32_24

private theorem pR32_12 :
    Dense.pack ((R.drop 12).take 12) 2410 18 3 2 vR32_24 = vR32_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_12 : Dense.pack (R.drop 12) 2410 18 3 2 0 = vR32_12 :=
  Dense.suffix (start := 12) (count := 12) qR32_24 pR32_12

private theorem pR32_0 :
    Dense.pack (R.take 12) 2410 18 3 2 vR32_12 = result32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_0 : Dense.pack R 2410 18 3 2 0 = result32 :=
  Dense.first (count := 12) qR32_12 pR32_0

private theorem check32 : Dense.widePack L 2410 18 3 2 0 = Dense.widePack R 2410 18 3 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL32_0,qR32_0]

private theorem check33 : Dense.widePack L 2410 9 3 3 0 = Dense.widePack R 2410 9 3 3 0 := by
  decide +kernel

private noncomputable def vL34_96 : Nat :=
  sevenBlock! L 2410 29 3 4 96 7 0

private theorem qL34_96 : Dense.pack (L.drop 96) 2410 29 3 4 0 = vL34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL34_88 : Nat :=
  sevenBlock! L 2410 29 3 4 88 8 vL34_96

private theorem pL34_88 :
    Dense.pack ((L.drop 88).take 8) 2410 29 3 4 vL34_96 = vL34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_88 : Dense.pack (L.drop 88) 2410 29 3 4 0 = vL34_88 :=
  Dense.suffix (start := 88) (count := 8) qL34_96 pL34_88

private noncomputable def vL34_80 : Nat :=
  sevenBlock! L 2410 29 3 4 80 8 vL34_88

private theorem pL34_80 :
    Dense.pack ((L.drop 80).take 8) 2410 29 3 4 vL34_88 = vL34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_80 : Dense.pack (L.drop 80) 2410 29 3 4 0 = vL34_80 :=
  Dense.suffix (start := 80) (count := 8) qL34_88 pL34_80

private noncomputable def vL34_72 : Nat :=
  sevenBlock! L 2410 29 3 4 72 8 vL34_80

private theorem pL34_72 :
    Dense.pack ((L.drop 72).take 8) 2410 29 3 4 vL34_80 = vL34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_72 : Dense.pack (L.drop 72) 2410 29 3 4 0 = vL34_72 :=
  Dense.suffix (start := 72) (count := 8) qL34_80 pL34_72

private noncomputable def vL34_64 : Nat :=
  sevenBlock! L 2410 29 3 4 64 8 vL34_72

private theorem pL34_64 :
    Dense.pack ((L.drop 64).take 8) 2410 29 3 4 vL34_72 = vL34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_64 : Dense.pack (L.drop 64) 2410 29 3 4 0 = vL34_64 :=
  Dense.suffix (start := 64) (count := 8) qL34_72 pL34_64

private noncomputable def vL34_56 : Nat :=
  sevenBlock! L 2410 29 3 4 56 8 vL34_64

private theorem pL34_56 :
    Dense.pack ((L.drop 56).take 8) 2410 29 3 4 vL34_64 = vL34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_56 : Dense.pack (L.drop 56) 2410 29 3 4 0 = vL34_56 :=
  Dense.suffix (start := 56) (count := 8) qL34_64 pL34_56

private noncomputable def vL34_48 : Nat :=
  sevenBlock! L 2410 29 3 4 48 8 vL34_56

private theorem pL34_48 :
    Dense.pack ((L.drop 48).take 8) 2410 29 3 4 vL34_56 = vL34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_48 : Dense.pack (L.drop 48) 2410 29 3 4 0 = vL34_48 :=
  Dense.suffix (start := 48) (count := 8) qL34_56 pL34_48

private noncomputable def vL34_40 : Nat :=
  sevenBlock! L 2410 29 3 4 40 8 vL34_48

private theorem pL34_40 :
    Dense.pack ((L.drop 40).take 8) 2410 29 3 4 vL34_48 = vL34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_40 : Dense.pack (L.drop 40) 2410 29 3 4 0 = vL34_40 :=
  Dense.suffix (start := 40) (count := 8) qL34_48 pL34_40

private noncomputable def vL34_32 : Nat :=
  sevenBlock! L 2410 29 3 4 32 8 vL34_40

private theorem pL34_32 :
    Dense.pack ((L.drop 32).take 8) 2410 29 3 4 vL34_40 = vL34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_32 : Dense.pack (L.drop 32) 2410 29 3 4 0 = vL34_32 :=
  Dense.suffix (start := 32) (count := 8) qL34_40 pL34_32

private noncomputable def vL34_24 : Nat :=
  sevenBlock! L 2410 29 3 4 24 8 vL34_32

private theorem pL34_24 :
    Dense.pack ((L.drop 24).take 8) 2410 29 3 4 vL34_32 = vL34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_24 : Dense.pack (L.drop 24) 2410 29 3 4 0 = vL34_24 :=
  Dense.suffix (start := 24) (count := 8) qL34_32 pL34_24

private noncomputable def vL34_16 : Nat :=
  sevenBlock! L 2410 29 3 4 16 8 vL34_24

private theorem pL34_16 :
    Dense.pack ((L.drop 16).take 8) 2410 29 3 4 vL34_24 = vL34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_16 : Dense.pack (L.drop 16) 2410 29 3 4 0 = vL34_16 :=
  Dense.suffix (start := 16) (count := 8) qL34_24 pL34_16

private noncomputable def vL34_8 : Nat :=
  sevenBlock! L 2410 29 3 4 8 8 vL34_16

private theorem pL34_8 :
    Dense.pack ((L.drop 8).take 8) 2410 29 3 4 vL34_16 = vL34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_8 : Dense.pack (L.drop 8) 2410 29 3 4 0 = vL34_8 :=
  Dense.suffix (start := 8) (count := 8) qL34_16 pL34_8

private noncomputable def result34 : Nat :=
  sevenBlock! L 2410 29 3 4 0 8 vL34_8

private theorem pL34_0 :
    Dense.pack (L.take 8) 2410 29 3 4 vL34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_0 : Dense.pack L 2410 29 3 4 0 = result34 :=
  Dense.first (count := 8) qL34_8 pL34_0

private noncomputable def vR34_96 : Nat :=
  sevenBlock! R 2410 29 3 4 96 7 0

private theorem qR34_96 : Dense.pack (R.drop 96) 2410 29 3 4 0 = vR34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR34_88 : Nat :=
  sevenBlock! R 2410 29 3 4 88 8 vR34_96

private theorem pR34_88 :
    Dense.pack ((R.drop 88).take 8) 2410 29 3 4 vR34_96 = vR34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_88 : Dense.pack (R.drop 88) 2410 29 3 4 0 = vR34_88 :=
  Dense.suffix (start := 88) (count := 8) qR34_96 pR34_88

private noncomputable def vR34_80 : Nat :=
  sevenBlock! R 2410 29 3 4 80 8 vR34_88

private theorem pR34_80 :
    Dense.pack ((R.drop 80).take 8) 2410 29 3 4 vR34_88 = vR34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_80 : Dense.pack (R.drop 80) 2410 29 3 4 0 = vR34_80 :=
  Dense.suffix (start := 80) (count := 8) qR34_88 pR34_80

private noncomputable def vR34_72 : Nat :=
  sevenBlock! R 2410 29 3 4 72 8 vR34_80

private theorem pR34_72 :
    Dense.pack ((R.drop 72).take 8) 2410 29 3 4 vR34_80 = vR34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_72 : Dense.pack (R.drop 72) 2410 29 3 4 0 = vR34_72 :=
  Dense.suffix (start := 72) (count := 8) qR34_80 pR34_72

private noncomputable def vR34_64 : Nat :=
  sevenBlock! R 2410 29 3 4 64 8 vR34_72

private theorem pR34_64 :
    Dense.pack ((R.drop 64).take 8) 2410 29 3 4 vR34_72 = vR34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_64 : Dense.pack (R.drop 64) 2410 29 3 4 0 = vR34_64 :=
  Dense.suffix (start := 64) (count := 8) qR34_72 pR34_64

private noncomputable def vR34_56 : Nat :=
  sevenBlock! R 2410 29 3 4 56 8 vR34_64

private theorem pR34_56 :
    Dense.pack ((R.drop 56).take 8) 2410 29 3 4 vR34_64 = vR34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_56 : Dense.pack (R.drop 56) 2410 29 3 4 0 = vR34_56 :=
  Dense.suffix (start := 56) (count := 8) qR34_64 pR34_56

private noncomputable def vR34_48 : Nat :=
  sevenBlock! R 2410 29 3 4 48 8 vR34_56

private theorem pR34_48 :
    Dense.pack ((R.drop 48).take 8) 2410 29 3 4 vR34_56 = vR34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_48 : Dense.pack (R.drop 48) 2410 29 3 4 0 = vR34_48 :=
  Dense.suffix (start := 48) (count := 8) qR34_56 pR34_48

private noncomputable def vR34_40 : Nat :=
  sevenBlock! R 2410 29 3 4 40 8 vR34_48

private theorem pR34_40 :
    Dense.pack ((R.drop 40).take 8) 2410 29 3 4 vR34_48 = vR34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_40 : Dense.pack (R.drop 40) 2410 29 3 4 0 = vR34_40 :=
  Dense.suffix (start := 40) (count := 8) qR34_48 pR34_40

private noncomputable def vR34_32 : Nat :=
  sevenBlock! R 2410 29 3 4 32 8 vR34_40

private theorem pR34_32 :
    Dense.pack ((R.drop 32).take 8) 2410 29 3 4 vR34_40 = vR34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_32 : Dense.pack (R.drop 32) 2410 29 3 4 0 = vR34_32 :=
  Dense.suffix (start := 32) (count := 8) qR34_40 pR34_32

private noncomputable def vR34_24 : Nat :=
  sevenBlock! R 2410 29 3 4 24 8 vR34_32

private theorem pR34_24 :
    Dense.pack ((R.drop 24).take 8) 2410 29 3 4 vR34_32 = vR34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_24 : Dense.pack (R.drop 24) 2410 29 3 4 0 = vR34_24 :=
  Dense.suffix (start := 24) (count := 8) qR34_32 pR34_24

private noncomputable def vR34_16 : Nat :=
  sevenBlock! R 2410 29 3 4 16 8 vR34_24

private theorem pR34_16 :
    Dense.pack ((R.drop 16).take 8) 2410 29 3 4 vR34_24 = vR34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_16 : Dense.pack (R.drop 16) 2410 29 3 4 0 = vR34_16 :=
  Dense.suffix (start := 16) (count := 8) qR34_24 pR34_16

private noncomputable def vR34_8 : Nat :=
  sevenBlock! R 2410 29 3 4 8 8 vR34_16

private theorem pR34_8 :
    Dense.pack ((R.drop 8).take 8) 2410 29 3 4 vR34_16 = vR34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_8 : Dense.pack (R.drop 8) 2410 29 3 4 0 = vR34_8 :=
  Dense.suffix (start := 8) (count := 8) qR34_16 pR34_8

private theorem pR34_0 :
    Dense.pack (R.take 8) 2410 29 3 4 vR34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_0 : Dense.pack R 2410 29 3 4 0 = result34 :=
  Dense.first (count := 8) qR34_8 pR34_0

private theorem check34 : Dense.widePack L 2410 29 3 4 0 = Dense.widePack R 2410 29 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL34_0,qR34_0]

theorem rowA3 : Signed.testRow L R 2410 m axis 3 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 5 := ht
  interval_cases t
  · exact Or.inr check30
  · exact Or.inr check31
  · exact Or.inr check32
  · exact Or.inr check33
  · exact Or.inr check34

end Erdos699.Peaks.Eight.Sides1620.P102
