module

public import Erdos699.EightEarlySides1620Poly102AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1620.P102
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL40_96 : Nat :=
  sevenBlock! L 2410 22 4 0 96 7 0

private theorem qL40_96 : Dense.pack (L.drop 96) 2410 22 4 0 0 = vL40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL40_88 : Nat :=
  sevenBlock! L 2410 22 4 0 88 8 vL40_96

private theorem pL40_88 :
    Dense.pack ((L.drop 88).take 8) 2410 22 4 0 vL40_96 = vL40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_88 : Dense.pack (L.drop 88) 2410 22 4 0 0 = vL40_88 :=
  Dense.suffix (start := 88) (count := 8) qL40_96 pL40_88

private noncomputable def vL40_80 : Nat :=
  sevenBlock! L 2410 22 4 0 80 8 vL40_88

private theorem pL40_80 :
    Dense.pack ((L.drop 80).take 8) 2410 22 4 0 vL40_88 = vL40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_80 : Dense.pack (L.drop 80) 2410 22 4 0 0 = vL40_80 :=
  Dense.suffix (start := 80) (count := 8) qL40_88 pL40_80

private noncomputable def vL40_72 : Nat :=
  sevenBlock! L 2410 22 4 0 72 8 vL40_80

private theorem pL40_72 :
    Dense.pack ((L.drop 72).take 8) 2410 22 4 0 vL40_80 = vL40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_72 : Dense.pack (L.drop 72) 2410 22 4 0 0 = vL40_72 :=
  Dense.suffix (start := 72) (count := 8) qL40_80 pL40_72

private noncomputable def vL40_64 : Nat :=
  sevenBlock! L 2410 22 4 0 64 8 vL40_72

private theorem pL40_64 :
    Dense.pack ((L.drop 64).take 8) 2410 22 4 0 vL40_72 = vL40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_64 : Dense.pack (L.drop 64) 2410 22 4 0 0 = vL40_64 :=
  Dense.suffix (start := 64) (count := 8) qL40_72 pL40_64

private noncomputable def vL40_56 : Nat :=
  sevenBlock! L 2410 22 4 0 56 8 vL40_64

private theorem pL40_56 :
    Dense.pack ((L.drop 56).take 8) 2410 22 4 0 vL40_64 = vL40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_56 : Dense.pack (L.drop 56) 2410 22 4 0 0 = vL40_56 :=
  Dense.suffix (start := 56) (count := 8) qL40_64 pL40_56

private noncomputable def vL40_48 : Nat :=
  sevenBlock! L 2410 22 4 0 48 8 vL40_56

private theorem pL40_48 :
    Dense.pack ((L.drop 48).take 8) 2410 22 4 0 vL40_56 = vL40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_48 : Dense.pack (L.drop 48) 2410 22 4 0 0 = vL40_48 :=
  Dense.suffix (start := 48) (count := 8) qL40_56 pL40_48

private noncomputable def vL40_40 : Nat :=
  sevenBlock! L 2410 22 4 0 40 8 vL40_48

private theorem pL40_40 :
    Dense.pack ((L.drop 40).take 8) 2410 22 4 0 vL40_48 = vL40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_40 : Dense.pack (L.drop 40) 2410 22 4 0 0 = vL40_40 :=
  Dense.suffix (start := 40) (count := 8) qL40_48 pL40_40

private noncomputable def vL40_32 : Nat :=
  sevenBlock! L 2410 22 4 0 32 8 vL40_40

private theorem pL40_32 :
    Dense.pack ((L.drop 32).take 8) 2410 22 4 0 vL40_40 = vL40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_32 : Dense.pack (L.drop 32) 2410 22 4 0 0 = vL40_32 :=
  Dense.suffix (start := 32) (count := 8) qL40_40 pL40_32

private noncomputable def vL40_24 : Nat :=
  sevenBlock! L 2410 22 4 0 24 8 vL40_32

private theorem pL40_24 :
    Dense.pack ((L.drop 24).take 8) 2410 22 4 0 vL40_32 = vL40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_24 : Dense.pack (L.drop 24) 2410 22 4 0 0 = vL40_24 :=
  Dense.suffix (start := 24) (count := 8) qL40_32 pL40_24

private noncomputable def vL40_16 : Nat :=
  sevenBlock! L 2410 22 4 0 16 8 vL40_24

private theorem pL40_16 :
    Dense.pack ((L.drop 16).take 8) 2410 22 4 0 vL40_24 = vL40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_16 : Dense.pack (L.drop 16) 2410 22 4 0 0 = vL40_16 :=
  Dense.suffix (start := 16) (count := 8) qL40_24 pL40_16

private noncomputable def vL40_8 : Nat :=
  sevenBlock! L 2410 22 4 0 8 8 vL40_16

private theorem pL40_8 :
    Dense.pack ((L.drop 8).take 8) 2410 22 4 0 vL40_16 = vL40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_8 : Dense.pack (L.drop 8) 2410 22 4 0 0 = vL40_8 :=
  Dense.suffix (start := 8) (count := 8) qL40_16 pL40_8

private noncomputable def result40 : Nat :=
  sevenBlock! L 2410 22 4 0 0 8 vL40_8

private theorem pL40_0 :
    Dense.pack (L.take 8) 2410 22 4 0 vL40_8 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_0 : Dense.pack L 2410 22 4 0 0 = result40 :=
  Dense.first (count := 8) qL40_8 pL40_0

private noncomputable def vR40_96 : Nat :=
  sevenBlock! R 2410 22 4 0 96 7 0

private theorem qR40_96 : Dense.pack (R.drop 96) 2410 22 4 0 0 = vR40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR40_88 : Nat :=
  sevenBlock! R 2410 22 4 0 88 8 vR40_96

private theorem pR40_88 :
    Dense.pack ((R.drop 88).take 8) 2410 22 4 0 vR40_96 = vR40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_88 : Dense.pack (R.drop 88) 2410 22 4 0 0 = vR40_88 :=
  Dense.suffix (start := 88) (count := 8) qR40_96 pR40_88

private noncomputable def vR40_80 : Nat :=
  sevenBlock! R 2410 22 4 0 80 8 vR40_88

private theorem pR40_80 :
    Dense.pack ((R.drop 80).take 8) 2410 22 4 0 vR40_88 = vR40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_80 : Dense.pack (R.drop 80) 2410 22 4 0 0 = vR40_80 :=
  Dense.suffix (start := 80) (count := 8) qR40_88 pR40_80

private noncomputable def vR40_72 : Nat :=
  sevenBlock! R 2410 22 4 0 72 8 vR40_80

private theorem pR40_72 :
    Dense.pack ((R.drop 72).take 8) 2410 22 4 0 vR40_80 = vR40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_72 : Dense.pack (R.drop 72) 2410 22 4 0 0 = vR40_72 :=
  Dense.suffix (start := 72) (count := 8) qR40_80 pR40_72

private noncomputable def vR40_64 : Nat :=
  sevenBlock! R 2410 22 4 0 64 8 vR40_72

private theorem pR40_64 :
    Dense.pack ((R.drop 64).take 8) 2410 22 4 0 vR40_72 = vR40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_64 : Dense.pack (R.drop 64) 2410 22 4 0 0 = vR40_64 :=
  Dense.suffix (start := 64) (count := 8) qR40_72 pR40_64

private noncomputable def vR40_56 : Nat :=
  sevenBlock! R 2410 22 4 0 56 8 vR40_64

private theorem pR40_56 :
    Dense.pack ((R.drop 56).take 8) 2410 22 4 0 vR40_64 = vR40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_56 : Dense.pack (R.drop 56) 2410 22 4 0 0 = vR40_56 :=
  Dense.suffix (start := 56) (count := 8) qR40_64 pR40_56

private noncomputable def vR40_48 : Nat :=
  sevenBlock! R 2410 22 4 0 48 8 vR40_56

private theorem pR40_48 :
    Dense.pack ((R.drop 48).take 8) 2410 22 4 0 vR40_56 = vR40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_48 : Dense.pack (R.drop 48) 2410 22 4 0 0 = vR40_48 :=
  Dense.suffix (start := 48) (count := 8) qR40_56 pR40_48

private noncomputable def vR40_40 : Nat :=
  sevenBlock! R 2410 22 4 0 40 8 vR40_48

private theorem pR40_40 :
    Dense.pack ((R.drop 40).take 8) 2410 22 4 0 vR40_48 = vR40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_40 : Dense.pack (R.drop 40) 2410 22 4 0 0 = vR40_40 :=
  Dense.suffix (start := 40) (count := 8) qR40_48 pR40_40

private noncomputable def vR40_32 : Nat :=
  sevenBlock! R 2410 22 4 0 32 8 vR40_40

private theorem pR40_32 :
    Dense.pack ((R.drop 32).take 8) 2410 22 4 0 vR40_40 = vR40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_32 : Dense.pack (R.drop 32) 2410 22 4 0 0 = vR40_32 :=
  Dense.suffix (start := 32) (count := 8) qR40_40 pR40_32

private noncomputable def vR40_24 : Nat :=
  sevenBlock! R 2410 22 4 0 24 8 vR40_32

private theorem pR40_24 :
    Dense.pack ((R.drop 24).take 8) 2410 22 4 0 vR40_32 = vR40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_24 : Dense.pack (R.drop 24) 2410 22 4 0 0 = vR40_24 :=
  Dense.suffix (start := 24) (count := 8) qR40_32 pR40_24

private noncomputable def vR40_16 : Nat :=
  sevenBlock! R 2410 22 4 0 16 8 vR40_24

private theorem pR40_16 :
    Dense.pack ((R.drop 16).take 8) 2410 22 4 0 vR40_24 = vR40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_16 : Dense.pack (R.drop 16) 2410 22 4 0 0 = vR40_16 :=
  Dense.suffix (start := 16) (count := 8) qR40_24 pR40_16

private noncomputable def vR40_8 : Nat :=
  sevenBlock! R 2410 22 4 0 8 8 vR40_16

private theorem pR40_8 :
    Dense.pack ((R.drop 8).take 8) 2410 22 4 0 vR40_16 = vR40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_8 : Dense.pack (R.drop 8) 2410 22 4 0 0 = vR40_8 :=
  Dense.suffix (start := 8) (count := 8) qR40_16 pR40_8

private theorem pR40_0 :
    Dense.pack (R.take 8) 2410 22 4 0 vR40_8 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_0 : Dense.pack R 2410 22 4 0 0 = result40 :=
  Dense.first (count := 8) qR40_8 pR40_0

private theorem check40 : Dense.widePack L 2410 22 4 0 0 = Dense.widePack R 2410 22 4 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL40_0,qR40_0]

private noncomputable def vL41_96 : Nat :=
  sevenBlock! L 2410 23 4 1 96 7 0

private theorem qL41_96 : Dense.pack (L.drop 96) 2410 23 4 1 0 = vL41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL41_88 : Nat :=
  sevenBlock! L 2410 23 4 1 88 8 vL41_96

private theorem pL41_88 :
    Dense.pack ((L.drop 88).take 8) 2410 23 4 1 vL41_96 = vL41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_88 : Dense.pack (L.drop 88) 2410 23 4 1 0 = vL41_88 :=
  Dense.suffix (start := 88) (count := 8) qL41_96 pL41_88

private noncomputable def vL41_80 : Nat :=
  sevenBlock! L 2410 23 4 1 80 8 vL41_88

private theorem pL41_80 :
    Dense.pack ((L.drop 80).take 8) 2410 23 4 1 vL41_88 = vL41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_80 : Dense.pack (L.drop 80) 2410 23 4 1 0 = vL41_80 :=
  Dense.suffix (start := 80) (count := 8) qL41_88 pL41_80

private noncomputable def vL41_72 : Nat :=
  sevenBlock! L 2410 23 4 1 72 8 vL41_80

private theorem pL41_72 :
    Dense.pack ((L.drop 72).take 8) 2410 23 4 1 vL41_80 = vL41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_72 : Dense.pack (L.drop 72) 2410 23 4 1 0 = vL41_72 :=
  Dense.suffix (start := 72) (count := 8) qL41_80 pL41_72

private noncomputable def vL41_64 : Nat :=
  sevenBlock! L 2410 23 4 1 64 8 vL41_72

private theorem pL41_64 :
    Dense.pack ((L.drop 64).take 8) 2410 23 4 1 vL41_72 = vL41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_64 : Dense.pack (L.drop 64) 2410 23 4 1 0 = vL41_64 :=
  Dense.suffix (start := 64) (count := 8) qL41_72 pL41_64

private noncomputable def vL41_56 : Nat :=
  sevenBlock! L 2410 23 4 1 56 8 vL41_64

private theorem pL41_56 :
    Dense.pack ((L.drop 56).take 8) 2410 23 4 1 vL41_64 = vL41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_56 : Dense.pack (L.drop 56) 2410 23 4 1 0 = vL41_56 :=
  Dense.suffix (start := 56) (count := 8) qL41_64 pL41_56

private noncomputable def vL41_48 : Nat :=
  sevenBlock! L 2410 23 4 1 48 8 vL41_56

private theorem pL41_48 :
    Dense.pack ((L.drop 48).take 8) 2410 23 4 1 vL41_56 = vL41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_48 : Dense.pack (L.drop 48) 2410 23 4 1 0 = vL41_48 :=
  Dense.suffix (start := 48) (count := 8) qL41_56 pL41_48

private noncomputable def vL41_40 : Nat :=
  sevenBlock! L 2410 23 4 1 40 8 vL41_48

private theorem pL41_40 :
    Dense.pack ((L.drop 40).take 8) 2410 23 4 1 vL41_48 = vL41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_40 : Dense.pack (L.drop 40) 2410 23 4 1 0 = vL41_40 :=
  Dense.suffix (start := 40) (count := 8) qL41_48 pL41_40

private noncomputable def vL41_32 : Nat :=
  sevenBlock! L 2410 23 4 1 32 8 vL41_40

private theorem pL41_32 :
    Dense.pack ((L.drop 32).take 8) 2410 23 4 1 vL41_40 = vL41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_32 : Dense.pack (L.drop 32) 2410 23 4 1 0 = vL41_32 :=
  Dense.suffix (start := 32) (count := 8) qL41_40 pL41_32

private noncomputable def vL41_24 : Nat :=
  sevenBlock! L 2410 23 4 1 24 8 vL41_32

private theorem pL41_24 :
    Dense.pack ((L.drop 24).take 8) 2410 23 4 1 vL41_32 = vL41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_24 : Dense.pack (L.drop 24) 2410 23 4 1 0 = vL41_24 :=
  Dense.suffix (start := 24) (count := 8) qL41_32 pL41_24

private noncomputable def vL41_16 : Nat :=
  sevenBlock! L 2410 23 4 1 16 8 vL41_24

private theorem pL41_16 :
    Dense.pack ((L.drop 16).take 8) 2410 23 4 1 vL41_24 = vL41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_16 : Dense.pack (L.drop 16) 2410 23 4 1 0 = vL41_16 :=
  Dense.suffix (start := 16) (count := 8) qL41_24 pL41_16

private noncomputable def vL41_8 : Nat :=
  sevenBlock! L 2410 23 4 1 8 8 vL41_16

private theorem pL41_8 :
    Dense.pack ((L.drop 8).take 8) 2410 23 4 1 vL41_16 = vL41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_8 : Dense.pack (L.drop 8) 2410 23 4 1 0 = vL41_8 :=
  Dense.suffix (start := 8) (count := 8) qL41_16 pL41_8

private noncomputable def result41 : Nat :=
  sevenBlock! L 2410 23 4 1 0 8 vL41_8

private theorem pL41_0 :
    Dense.pack (L.take 8) 2410 23 4 1 vL41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_0 : Dense.pack L 2410 23 4 1 0 = result41 :=
  Dense.first (count := 8) qL41_8 pL41_0

private noncomputable def vR41_96 : Nat :=
  sevenBlock! R 2410 23 4 1 96 7 0

private theorem qR41_96 : Dense.pack (R.drop 96) 2410 23 4 1 0 = vR41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR41_88 : Nat :=
  sevenBlock! R 2410 23 4 1 88 8 vR41_96

private theorem pR41_88 :
    Dense.pack ((R.drop 88).take 8) 2410 23 4 1 vR41_96 = vR41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_88 : Dense.pack (R.drop 88) 2410 23 4 1 0 = vR41_88 :=
  Dense.suffix (start := 88) (count := 8) qR41_96 pR41_88

private noncomputable def vR41_80 : Nat :=
  sevenBlock! R 2410 23 4 1 80 8 vR41_88

private theorem pR41_80 :
    Dense.pack ((R.drop 80).take 8) 2410 23 4 1 vR41_88 = vR41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_80 : Dense.pack (R.drop 80) 2410 23 4 1 0 = vR41_80 :=
  Dense.suffix (start := 80) (count := 8) qR41_88 pR41_80

private noncomputable def vR41_72 : Nat :=
  sevenBlock! R 2410 23 4 1 72 8 vR41_80

private theorem pR41_72 :
    Dense.pack ((R.drop 72).take 8) 2410 23 4 1 vR41_80 = vR41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_72 : Dense.pack (R.drop 72) 2410 23 4 1 0 = vR41_72 :=
  Dense.suffix (start := 72) (count := 8) qR41_80 pR41_72

private noncomputable def vR41_64 : Nat :=
  sevenBlock! R 2410 23 4 1 64 8 vR41_72

private theorem pR41_64 :
    Dense.pack ((R.drop 64).take 8) 2410 23 4 1 vR41_72 = vR41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_64 : Dense.pack (R.drop 64) 2410 23 4 1 0 = vR41_64 :=
  Dense.suffix (start := 64) (count := 8) qR41_72 pR41_64

private noncomputable def vR41_56 : Nat :=
  sevenBlock! R 2410 23 4 1 56 8 vR41_64

private theorem pR41_56 :
    Dense.pack ((R.drop 56).take 8) 2410 23 4 1 vR41_64 = vR41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_56 : Dense.pack (R.drop 56) 2410 23 4 1 0 = vR41_56 :=
  Dense.suffix (start := 56) (count := 8) qR41_64 pR41_56

private noncomputable def vR41_48 : Nat :=
  sevenBlock! R 2410 23 4 1 48 8 vR41_56

private theorem pR41_48 :
    Dense.pack ((R.drop 48).take 8) 2410 23 4 1 vR41_56 = vR41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_48 : Dense.pack (R.drop 48) 2410 23 4 1 0 = vR41_48 :=
  Dense.suffix (start := 48) (count := 8) qR41_56 pR41_48

private noncomputable def vR41_40 : Nat :=
  sevenBlock! R 2410 23 4 1 40 8 vR41_48

private theorem pR41_40 :
    Dense.pack ((R.drop 40).take 8) 2410 23 4 1 vR41_48 = vR41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_40 : Dense.pack (R.drop 40) 2410 23 4 1 0 = vR41_40 :=
  Dense.suffix (start := 40) (count := 8) qR41_48 pR41_40

private noncomputable def vR41_32 : Nat :=
  sevenBlock! R 2410 23 4 1 32 8 vR41_40

private theorem pR41_32 :
    Dense.pack ((R.drop 32).take 8) 2410 23 4 1 vR41_40 = vR41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_32 : Dense.pack (R.drop 32) 2410 23 4 1 0 = vR41_32 :=
  Dense.suffix (start := 32) (count := 8) qR41_40 pR41_32

private noncomputable def vR41_24 : Nat :=
  sevenBlock! R 2410 23 4 1 24 8 vR41_32

private theorem pR41_24 :
    Dense.pack ((R.drop 24).take 8) 2410 23 4 1 vR41_32 = vR41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_24 : Dense.pack (R.drop 24) 2410 23 4 1 0 = vR41_24 :=
  Dense.suffix (start := 24) (count := 8) qR41_32 pR41_24

private noncomputable def vR41_16 : Nat :=
  sevenBlock! R 2410 23 4 1 16 8 vR41_24

private theorem pR41_16 :
    Dense.pack ((R.drop 16).take 8) 2410 23 4 1 vR41_24 = vR41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_16 : Dense.pack (R.drop 16) 2410 23 4 1 0 = vR41_16 :=
  Dense.suffix (start := 16) (count := 8) qR41_24 pR41_16

private noncomputable def vR41_8 : Nat :=
  sevenBlock! R 2410 23 4 1 8 8 vR41_16

private theorem pR41_8 :
    Dense.pack ((R.drop 8).take 8) 2410 23 4 1 vR41_16 = vR41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_8 : Dense.pack (R.drop 8) 2410 23 4 1 0 = vR41_8 :=
  Dense.suffix (start := 8) (count := 8) qR41_16 pR41_8

private theorem pR41_0 :
    Dense.pack (R.take 8) 2410 23 4 1 vR41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_0 : Dense.pack R 2410 23 4 1 0 = result41 :=
  Dense.first (count := 8) qR41_8 pR41_0

private theorem check41 : Dense.widePack L 2410 23 4 1 0 = Dense.widePack R 2410 23 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL41_0,qR41_0]

private theorem check42 : Dense.widePack L 2410 11 4 2 0 = Dense.widePack R 2410 11 4 2 0 := by
  decide +kernel

private noncomputable def vL43_96 : Nat :=
  sevenBlock! L 2410 29 4 3 96 7 0

private theorem qL43_96 : Dense.pack (L.drop 96) 2410 29 4 3 0 = vL43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL43_88 : Nat :=
  sevenBlock! L 2410 29 4 3 88 8 vL43_96

private theorem pL43_88 :
    Dense.pack ((L.drop 88).take 8) 2410 29 4 3 vL43_96 = vL43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_88 : Dense.pack (L.drop 88) 2410 29 4 3 0 = vL43_88 :=
  Dense.suffix (start := 88) (count := 8) qL43_96 pL43_88

private noncomputable def vL43_80 : Nat :=
  sevenBlock! L 2410 29 4 3 80 8 vL43_88

private theorem pL43_80 :
    Dense.pack ((L.drop 80).take 8) 2410 29 4 3 vL43_88 = vL43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_80 : Dense.pack (L.drop 80) 2410 29 4 3 0 = vL43_80 :=
  Dense.suffix (start := 80) (count := 8) qL43_88 pL43_80

private noncomputable def vL43_72 : Nat :=
  sevenBlock! L 2410 29 4 3 72 8 vL43_80

private theorem pL43_72 :
    Dense.pack ((L.drop 72).take 8) 2410 29 4 3 vL43_80 = vL43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_72 : Dense.pack (L.drop 72) 2410 29 4 3 0 = vL43_72 :=
  Dense.suffix (start := 72) (count := 8) qL43_80 pL43_72

private noncomputable def vL43_64 : Nat :=
  sevenBlock! L 2410 29 4 3 64 8 vL43_72

private theorem pL43_64 :
    Dense.pack ((L.drop 64).take 8) 2410 29 4 3 vL43_72 = vL43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_64 : Dense.pack (L.drop 64) 2410 29 4 3 0 = vL43_64 :=
  Dense.suffix (start := 64) (count := 8) qL43_72 pL43_64

private noncomputable def vL43_56 : Nat :=
  sevenBlock! L 2410 29 4 3 56 8 vL43_64

private theorem pL43_56 :
    Dense.pack ((L.drop 56).take 8) 2410 29 4 3 vL43_64 = vL43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_56 : Dense.pack (L.drop 56) 2410 29 4 3 0 = vL43_56 :=
  Dense.suffix (start := 56) (count := 8) qL43_64 pL43_56

private noncomputable def vL43_48 : Nat :=
  sevenBlock! L 2410 29 4 3 48 8 vL43_56

private theorem pL43_48 :
    Dense.pack ((L.drop 48).take 8) 2410 29 4 3 vL43_56 = vL43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_48 : Dense.pack (L.drop 48) 2410 29 4 3 0 = vL43_48 :=
  Dense.suffix (start := 48) (count := 8) qL43_56 pL43_48

private noncomputable def vL43_40 : Nat :=
  sevenBlock! L 2410 29 4 3 40 8 vL43_48

private theorem pL43_40 :
    Dense.pack ((L.drop 40).take 8) 2410 29 4 3 vL43_48 = vL43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_40 : Dense.pack (L.drop 40) 2410 29 4 3 0 = vL43_40 :=
  Dense.suffix (start := 40) (count := 8) qL43_48 pL43_40

private noncomputable def vL43_32 : Nat :=
  sevenBlock! L 2410 29 4 3 32 8 vL43_40

private theorem pL43_32 :
    Dense.pack ((L.drop 32).take 8) 2410 29 4 3 vL43_40 = vL43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_32 : Dense.pack (L.drop 32) 2410 29 4 3 0 = vL43_32 :=
  Dense.suffix (start := 32) (count := 8) qL43_40 pL43_32

private noncomputable def vL43_24 : Nat :=
  sevenBlock! L 2410 29 4 3 24 8 vL43_32

private theorem pL43_24 :
    Dense.pack ((L.drop 24).take 8) 2410 29 4 3 vL43_32 = vL43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_24 : Dense.pack (L.drop 24) 2410 29 4 3 0 = vL43_24 :=
  Dense.suffix (start := 24) (count := 8) qL43_32 pL43_24

private noncomputable def vL43_16 : Nat :=
  sevenBlock! L 2410 29 4 3 16 8 vL43_24

private theorem pL43_16 :
    Dense.pack ((L.drop 16).take 8) 2410 29 4 3 vL43_24 = vL43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_16 : Dense.pack (L.drop 16) 2410 29 4 3 0 = vL43_16 :=
  Dense.suffix (start := 16) (count := 8) qL43_24 pL43_16

private noncomputable def vL43_8 : Nat :=
  sevenBlock! L 2410 29 4 3 8 8 vL43_16

private theorem pL43_8 :
    Dense.pack ((L.drop 8).take 8) 2410 29 4 3 vL43_16 = vL43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_8 : Dense.pack (L.drop 8) 2410 29 4 3 0 = vL43_8 :=
  Dense.suffix (start := 8) (count := 8) qL43_16 pL43_8

private noncomputable def result43 : Nat :=
  sevenBlock! L 2410 29 4 3 0 8 vL43_8

private theorem pL43_0 :
    Dense.pack (L.take 8) 2410 29 4 3 vL43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_0 : Dense.pack L 2410 29 4 3 0 = result43 :=
  Dense.first (count := 8) qL43_8 pL43_0

private noncomputable def vR43_96 : Nat :=
  sevenBlock! R 2410 29 4 3 96 7 0

private theorem qR43_96 : Dense.pack (R.drop 96) 2410 29 4 3 0 = vR43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR43_88 : Nat :=
  sevenBlock! R 2410 29 4 3 88 8 vR43_96

private theorem pR43_88 :
    Dense.pack ((R.drop 88).take 8) 2410 29 4 3 vR43_96 = vR43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_88 : Dense.pack (R.drop 88) 2410 29 4 3 0 = vR43_88 :=
  Dense.suffix (start := 88) (count := 8) qR43_96 pR43_88

private noncomputable def vR43_80 : Nat :=
  sevenBlock! R 2410 29 4 3 80 8 vR43_88

private theorem pR43_80 :
    Dense.pack ((R.drop 80).take 8) 2410 29 4 3 vR43_88 = vR43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_80 : Dense.pack (R.drop 80) 2410 29 4 3 0 = vR43_80 :=
  Dense.suffix (start := 80) (count := 8) qR43_88 pR43_80

private noncomputable def vR43_72 : Nat :=
  sevenBlock! R 2410 29 4 3 72 8 vR43_80

private theorem pR43_72 :
    Dense.pack ((R.drop 72).take 8) 2410 29 4 3 vR43_80 = vR43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_72 : Dense.pack (R.drop 72) 2410 29 4 3 0 = vR43_72 :=
  Dense.suffix (start := 72) (count := 8) qR43_80 pR43_72

private noncomputable def vR43_64 : Nat :=
  sevenBlock! R 2410 29 4 3 64 8 vR43_72

private theorem pR43_64 :
    Dense.pack ((R.drop 64).take 8) 2410 29 4 3 vR43_72 = vR43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_64 : Dense.pack (R.drop 64) 2410 29 4 3 0 = vR43_64 :=
  Dense.suffix (start := 64) (count := 8) qR43_72 pR43_64

private noncomputable def vR43_56 : Nat :=
  sevenBlock! R 2410 29 4 3 56 8 vR43_64

private theorem pR43_56 :
    Dense.pack ((R.drop 56).take 8) 2410 29 4 3 vR43_64 = vR43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_56 : Dense.pack (R.drop 56) 2410 29 4 3 0 = vR43_56 :=
  Dense.suffix (start := 56) (count := 8) qR43_64 pR43_56

private noncomputable def vR43_48 : Nat :=
  sevenBlock! R 2410 29 4 3 48 8 vR43_56

private theorem pR43_48 :
    Dense.pack ((R.drop 48).take 8) 2410 29 4 3 vR43_56 = vR43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_48 : Dense.pack (R.drop 48) 2410 29 4 3 0 = vR43_48 :=
  Dense.suffix (start := 48) (count := 8) qR43_56 pR43_48

private noncomputable def vR43_40 : Nat :=
  sevenBlock! R 2410 29 4 3 40 8 vR43_48

private theorem pR43_40 :
    Dense.pack ((R.drop 40).take 8) 2410 29 4 3 vR43_48 = vR43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_40 : Dense.pack (R.drop 40) 2410 29 4 3 0 = vR43_40 :=
  Dense.suffix (start := 40) (count := 8) qR43_48 pR43_40

private noncomputable def vR43_32 : Nat :=
  sevenBlock! R 2410 29 4 3 32 8 vR43_40

private theorem pR43_32 :
    Dense.pack ((R.drop 32).take 8) 2410 29 4 3 vR43_40 = vR43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_32 : Dense.pack (R.drop 32) 2410 29 4 3 0 = vR43_32 :=
  Dense.suffix (start := 32) (count := 8) qR43_40 pR43_32

private noncomputable def vR43_24 : Nat :=
  sevenBlock! R 2410 29 4 3 24 8 vR43_32

private theorem pR43_24 :
    Dense.pack ((R.drop 24).take 8) 2410 29 4 3 vR43_32 = vR43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_24 : Dense.pack (R.drop 24) 2410 29 4 3 0 = vR43_24 :=
  Dense.suffix (start := 24) (count := 8) qR43_32 pR43_24

private noncomputable def vR43_16 : Nat :=
  sevenBlock! R 2410 29 4 3 16 8 vR43_24

private theorem pR43_16 :
    Dense.pack ((R.drop 16).take 8) 2410 29 4 3 vR43_24 = vR43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_16 : Dense.pack (R.drop 16) 2410 29 4 3 0 = vR43_16 :=
  Dense.suffix (start := 16) (count := 8) qR43_24 pR43_16

private noncomputable def vR43_8 : Nat :=
  sevenBlock! R 2410 29 4 3 8 8 vR43_16

private theorem pR43_8 :
    Dense.pack ((R.drop 8).take 8) 2410 29 4 3 vR43_16 = vR43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_8 : Dense.pack (R.drop 8) 2410 29 4 3 0 = vR43_8 :=
  Dense.suffix (start := 8) (count := 8) qR43_16 pR43_8

private theorem pR43_0 :
    Dense.pack (R.take 8) 2410 29 4 3 vR43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_0 : Dense.pack R 2410 29 4 3 0 = result43 :=
  Dense.first (count := 8) qR43_8 pR43_0

private theorem check43 : Dense.widePack L 2410 29 4 3 0 = Dense.widePack R 2410 29 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL43_0,qR43_0]

theorem rowA4 : Signed.testRow L R 2410 m axis 4 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 4 := ht
  interval_cases t
  · exact Or.inr check40
  · exact Or.inr check41
  · exact Or.inr check42
  · exact Or.inr check43

end Erdos699.Peaks.Eight.Sides1620.P102
