module

public import Erdos699.EightEarlySides2016Poly101AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 0 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides2016.P101
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL00_96 : Nat :=
  sevenBlock! L 2831 29 0 0 96 6 0

private theorem qL00_96 : Dense.pack (L.drop 96) 2831 29 0 0 0 = vL00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL00_88 : Nat :=
  sevenBlock! L 2831 29 0 0 88 8 vL00_96

private theorem pL00_88 :
    Dense.pack ((L.drop 88).take 8) 2831 29 0 0 vL00_96 = vL00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_88 : Dense.pack (L.drop 88) 2831 29 0 0 0 = vL00_88 :=
  Dense.suffix (start := 88) (count := 8) qL00_96 pL00_88

private noncomputable def vL00_80 : Nat :=
  sevenBlock! L 2831 29 0 0 80 8 vL00_88

private theorem pL00_80 :
    Dense.pack ((L.drop 80).take 8) 2831 29 0 0 vL00_88 = vL00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_80 : Dense.pack (L.drop 80) 2831 29 0 0 0 = vL00_80 :=
  Dense.suffix (start := 80) (count := 8) qL00_88 pL00_80

private noncomputable def vL00_72 : Nat :=
  sevenBlock! L 2831 29 0 0 72 8 vL00_80

private theorem pL00_72 :
    Dense.pack ((L.drop 72).take 8) 2831 29 0 0 vL00_80 = vL00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_72 : Dense.pack (L.drop 72) 2831 29 0 0 0 = vL00_72 :=
  Dense.suffix (start := 72) (count := 8) qL00_80 pL00_72

private noncomputable def vL00_64 : Nat :=
  sevenBlock! L 2831 29 0 0 64 8 vL00_72

private theorem pL00_64 :
    Dense.pack ((L.drop 64).take 8) 2831 29 0 0 vL00_72 = vL00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_64 : Dense.pack (L.drop 64) 2831 29 0 0 0 = vL00_64 :=
  Dense.suffix (start := 64) (count := 8) qL00_72 pL00_64

private noncomputable def vL00_56 : Nat :=
  sevenBlock! L 2831 29 0 0 56 8 vL00_64

private theorem pL00_56 :
    Dense.pack ((L.drop 56).take 8) 2831 29 0 0 vL00_64 = vL00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_56 : Dense.pack (L.drop 56) 2831 29 0 0 0 = vL00_56 :=
  Dense.suffix (start := 56) (count := 8) qL00_64 pL00_56

private noncomputable def vL00_48 : Nat :=
  sevenBlock! L 2831 29 0 0 48 8 vL00_56

private theorem pL00_48 :
    Dense.pack ((L.drop 48).take 8) 2831 29 0 0 vL00_56 = vL00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_48 : Dense.pack (L.drop 48) 2831 29 0 0 0 = vL00_48 :=
  Dense.suffix (start := 48) (count := 8) qL00_56 pL00_48

private noncomputable def vL00_40 : Nat :=
  sevenBlock! L 2831 29 0 0 40 8 vL00_48

private theorem pL00_40 :
    Dense.pack ((L.drop 40).take 8) 2831 29 0 0 vL00_48 = vL00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_40 : Dense.pack (L.drop 40) 2831 29 0 0 0 = vL00_40 :=
  Dense.suffix (start := 40) (count := 8) qL00_48 pL00_40

private noncomputable def vL00_32 : Nat :=
  sevenBlock! L 2831 29 0 0 32 8 vL00_40

private theorem pL00_32 :
    Dense.pack ((L.drop 32).take 8) 2831 29 0 0 vL00_40 = vL00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_32 : Dense.pack (L.drop 32) 2831 29 0 0 0 = vL00_32 :=
  Dense.suffix (start := 32) (count := 8) qL00_40 pL00_32

private noncomputable def vL00_24 : Nat :=
  sevenBlock! L 2831 29 0 0 24 8 vL00_32

private theorem pL00_24 :
    Dense.pack ((L.drop 24).take 8) 2831 29 0 0 vL00_32 = vL00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_24 : Dense.pack (L.drop 24) 2831 29 0 0 0 = vL00_24 :=
  Dense.suffix (start := 24) (count := 8) qL00_32 pL00_24

private noncomputable def vL00_16 : Nat :=
  sevenBlock! L 2831 29 0 0 16 8 vL00_24

private theorem pL00_16 :
    Dense.pack ((L.drop 16).take 8) 2831 29 0 0 vL00_24 = vL00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_16 : Dense.pack (L.drop 16) 2831 29 0 0 0 = vL00_16 :=
  Dense.suffix (start := 16) (count := 8) qL00_24 pL00_16

private noncomputable def vL00_8 : Nat :=
  sevenBlock! L 2831 29 0 0 8 8 vL00_16

private theorem pL00_8 :
    Dense.pack ((L.drop 8).take 8) 2831 29 0 0 vL00_16 = vL00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_8 : Dense.pack (L.drop 8) 2831 29 0 0 0 = vL00_8 :=
  Dense.suffix (start := 8) (count := 8) qL00_16 pL00_8

private noncomputable def result00 : Nat :=
  sevenBlock! L 2831 29 0 0 0 8 vL00_8

private theorem pL00_0 :
    Dense.pack (L.take 8) 2831 29 0 0 vL00_8 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_0 : Dense.pack L 2831 29 0 0 0 = result00 :=
  Dense.first (count := 8) qL00_8 pL00_0

private noncomputable def vR00_96 : Nat :=
  sevenBlock! R 2831 29 0 0 96 6 0

private theorem qR00_96 : Dense.pack (R.drop 96) 2831 29 0 0 0 = vR00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR00_88 : Nat :=
  sevenBlock! R 2831 29 0 0 88 8 vR00_96

private theorem pR00_88 :
    Dense.pack ((R.drop 88).take 8) 2831 29 0 0 vR00_96 = vR00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_88 : Dense.pack (R.drop 88) 2831 29 0 0 0 = vR00_88 :=
  Dense.suffix (start := 88) (count := 8) qR00_96 pR00_88

private noncomputable def vR00_80 : Nat :=
  sevenBlock! R 2831 29 0 0 80 8 vR00_88

private theorem pR00_80 :
    Dense.pack ((R.drop 80).take 8) 2831 29 0 0 vR00_88 = vR00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_80 : Dense.pack (R.drop 80) 2831 29 0 0 0 = vR00_80 :=
  Dense.suffix (start := 80) (count := 8) qR00_88 pR00_80

private noncomputable def vR00_72 : Nat :=
  sevenBlock! R 2831 29 0 0 72 8 vR00_80

private theorem pR00_72 :
    Dense.pack ((R.drop 72).take 8) 2831 29 0 0 vR00_80 = vR00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_72 : Dense.pack (R.drop 72) 2831 29 0 0 0 = vR00_72 :=
  Dense.suffix (start := 72) (count := 8) qR00_80 pR00_72

private noncomputable def vR00_64 : Nat :=
  sevenBlock! R 2831 29 0 0 64 8 vR00_72

private theorem pR00_64 :
    Dense.pack ((R.drop 64).take 8) 2831 29 0 0 vR00_72 = vR00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_64 : Dense.pack (R.drop 64) 2831 29 0 0 0 = vR00_64 :=
  Dense.suffix (start := 64) (count := 8) qR00_72 pR00_64

private noncomputable def vR00_56 : Nat :=
  sevenBlock! R 2831 29 0 0 56 8 vR00_64

private theorem pR00_56 :
    Dense.pack ((R.drop 56).take 8) 2831 29 0 0 vR00_64 = vR00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_56 : Dense.pack (R.drop 56) 2831 29 0 0 0 = vR00_56 :=
  Dense.suffix (start := 56) (count := 8) qR00_64 pR00_56

private noncomputable def vR00_48 : Nat :=
  sevenBlock! R 2831 29 0 0 48 8 vR00_56

private theorem pR00_48 :
    Dense.pack ((R.drop 48).take 8) 2831 29 0 0 vR00_56 = vR00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_48 : Dense.pack (R.drop 48) 2831 29 0 0 0 = vR00_48 :=
  Dense.suffix (start := 48) (count := 8) qR00_56 pR00_48

private noncomputable def vR00_40 : Nat :=
  sevenBlock! R 2831 29 0 0 40 8 vR00_48

private theorem pR00_40 :
    Dense.pack ((R.drop 40).take 8) 2831 29 0 0 vR00_48 = vR00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_40 : Dense.pack (R.drop 40) 2831 29 0 0 0 = vR00_40 :=
  Dense.suffix (start := 40) (count := 8) qR00_48 pR00_40

private noncomputable def vR00_32 : Nat :=
  sevenBlock! R 2831 29 0 0 32 8 vR00_40

private theorem pR00_32 :
    Dense.pack ((R.drop 32).take 8) 2831 29 0 0 vR00_40 = vR00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_32 : Dense.pack (R.drop 32) 2831 29 0 0 0 = vR00_32 :=
  Dense.suffix (start := 32) (count := 8) qR00_40 pR00_32

private noncomputable def vR00_24 : Nat :=
  sevenBlock! R 2831 29 0 0 24 8 vR00_32

private theorem pR00_24 :
    Dense.pack ((R.drop 24).take 8) 2831 29 0 0 vR00_32 = vR00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_24 : Dense.pack (R.drop 24) 2831 29 0 0 0 = vR00_24 :=
  Dense.suffix (start := 24) (count := 8) qR00_32 pR00_24

private noncomputable def vR00_16 : Nat :=
  sevenBlock! R 2831 29 0 0 16 8 vR00_24

private theorem pR00_16 :
    Dense.pack ((R.drop 16).take 8) 2831 29 0 0 vR00_24 = vR00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_16 : Dense.pack (R.drop 16) 2831 29 0 0 0 = vR00_16 :=
  Dense.suffix (start := 16) (count := 8) qR00_24 pR00_16

private noncomputable def vR00_8 : Nat :=
  sevenBlock! R 2831 29 0 0 8 8 vR00_16

private theorem pR00_8 :
    Dense.pack ((R.drop 8).take 8) 2831 29 0 0 vR00_16 = vR00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_8 : Dense.pack (R.drop 8) 2831 29 0 0 0 = vR00_8 :=
  Dense.suffix (start := 8) (count := 8) qR00_16 pR00_8

private theorem pR00_0 :
    Dense.pack (R.take 8) 2831 29 0 0 vR00_8 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_0 : Dense.pack R 2831 29 0 0 0 = result00 :=
  Dense.first (count := 8) qR00_8 pR00_0

private theorem check00 : Dense.widePack L 2831 29 0 0 0 = Dense.widePack R 2831 29 0 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL00_0,qR00_0]

private noncomputable def vL01_96 : Nat :=
  sevenBlock! L 2831 14 0 1 96 6 0

private theorem qL01_96 : Dense.pack (L.drop 96) 2831 14 0 1 0 = vL01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL01_84 : Nat :=
  sevenBlock! L 2831 14 0 1 84 12 vL01_96

private theorem pL01_84 :
    Dense.pack ((L.drop 84).take 12) 2831 14 0 1 vL01_96 = vL01_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_84 : Dense.pack (L.drop 84) 2831 14 0 1 0 = vL01_84 :=
  Dense.suffix (start := 84) (count := 12) qL01_96 pL01_84

private noncomputable def vL01_72 : Nat :=
  sevenBlock! L 2831 14 0 1 72 12 vL01_84

private theorem pL01_72 :
    Dense.pack ((L.drop 72).take 12) 2831 14 0 1 vL01_84 = vL01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_72 : Dense.pack (L.drop 72) 2831 14 0 1 0 = vL01_72 :=
  Dense.suffix (start := 72) (count := 12) qL01_84 pL01_72

private noncomputable def vL01_60 : Nat :=
  sevenBlock! L 2831 14 0 1 60 12 vL01_72

private theorem pL01_60 :
    Dense.pack ((L.drop 60).take 12) 2831 14 0 1 vL01_72 = vL01_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_60 : Dense.pack (L.drop 60) 2831 14 0 1 0 = vL01_60 :=
  Dense.suffix (start := 60) (count := 12) qL01_72 pL01_60

private noncomputable def vL01_48 : Nat :=
  sevenBlock! L 2831 14 0 1 48 12 vL01_60

private theorem pL01_48 :
    Dense.pack ((L.drop 48).take 12) 2831 14 0 1 vL01_60 = vL01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_48 : Dense.pack (L.drop 48) 2831 14 0 1 0 = vL01_48 :=
  Dense.suffix (start := 48) (count := 12) qL01_60 pL01_48

private noncomputable def vL01_36 : Nat :=
  sevenBlock! L 2831 14 0 1 36 12 vL01_48

private theorem pL01_36 :
    Dense.pack ((L.drop 36).take 12) 2831 14 0 1 vL01_48 = vL01_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_36 : Dense.pack (L.drop 36) 2831 14 0 1 0 = vL01_36 :=
  Dense.suffix (start := 36) (count := 12) qL01_48 pL01_36

private noncomputable def vL01_24 : Nat :=
  sevenBlock! L 2831 14 0 1 24 12 vL01_36

private theorem pL01_24 :
    Dense.pack ((L.drop 24).take 12) 2831 14 0 1 vL01_36 = vL01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_24 : Dense.pack (L.drop 24) 2831 14 0 1 0 = vL01_24 :=
  Dense.suffix (start := 24) (count := 12) qL01_36 pL01_24

private noncomputable def vL01_12 : Nat :=
  sevenBlock! L 2831 14 0 1 12 12 vL01_24

private theorem pL01_12 :
    Dense.pack ((L.drop 12).take 12) 2831 14 0 1 vL01_24 = vL01_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_12 : Dense.pack (L.drop 12) 2831 14 0 1 0 = vL01_12 :=
  Dense.suffix (start := 12) (count := 12) qL01_24 pL01_12

private noncomputable def result01 : Nat :=
  sevenBlock! L 2831 14 0 1 0 12 vL01_12

private theorem pL01_0 :
    Dense.pack (L.take 12) 2831 14 0 1 vL01_12 = result01 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_0 : Dense.pack L 2831 14 0 1 0 = result01 :=
  Dense.first (count := 12) qL01_12 pL01_0

private noncomputable def vR01_96 : Nat :=
  sevenBlock! R 2831 14 0 1 96 6 0

private theorem qR01_96 : Dense.pack (R.drop 96) 2831 14 0 1 0 = vR01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR01_84 : Nat :=
  sevenBlock! R 2831 14 0 1 84 12 vR01_96

private theorem pR01_84 :
    Dense.pack ((R.drop 84).take 12) 2831 14 0 1 vR01_96 = vR01_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_84 : Dense.pack (R.drop 84) 2831 14 0 1 0 = vR01_84 :=
  Dense.suffix (start := 84) (count := 12) qR01_96 pR01_84

private noncomputable def vR01_72 : Nat :=
  sevenBlock! R 2831 14 0 1 72 12 vR01_84

private theorem pR01_72 :
    Dense.pack ((R.drop 72).take 12) 2831 14 0 1 vR01_84 = vR01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_72 : Dense.pack (R.drop 72) 2831 14 0 1 0 = vR01_72 :=
  Dense.suffix (start := 72) (count := 12) qR01_84 pR01_72

private noncomputable def vR01_60 : Nat :=
  sevenBlock! R 2831 14 0 1 60 12 vR01_72

private theorem pR01_60 :
    Dense.pack ((R.drop 60).take 12) 2831 14 0 1 vR01_72 = vR01_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_60 : Dense.pack (R.drop 60) 2831 14 0 1 0 = vR01_60 :=
  Dense.suffix (start := 60) (count := 12) qR01_72 pR01_60

private noncomputable def vR01_48 : Nat :=
  sevenBlock! R 2831 14 0 1 48 12 vR01_60

private theorem pR01_48 :
    Dense.pack ((R.drop 48).take 12) 2831 14 0 1 vR01_60 = vR01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_48 : Dense.pack (R.drop 48) 2831 14 0 1 0 = vR01_48 :=
  Dense.suffix (start := 48) (count := 12) qR01_60 pR01_48

private noncomputable def vR01_36 : Nat :=
  sevenBlock! R 2831 14 0 1 36 12 vR01_48

private theorem pR01_36 :
    Dense.pack ((R.drop 36).take 12) 2831 14 0 1 vR01_48 = vR01_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_36 : Dense.pack (R.drop 36) 2831 14 0 1 0 = vR01_36 :=
  Dense.suffix (start := 36) (count := 12) qR01_48 pR01_36

private noncomputable def vR01_24 : Nat :=
  sevenBlock! R 2831 14 0 1 24 12 vR01_36

private theorem pR01_24 :
    Dense.pack ((R.drop 24).take 12) 2831 14 0 1 vR01_36 = vR01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_24 : Dense.pack (R.drop 24) 2831 14 0 1 0 = vR01_24 :=
  Dense.suffix (start := 24) (count := 12) qR01_36 pR01_24

private noncomputable def vR01_12 : Nat :=
  sevenBlock! R 2831 14 0 1 12 12 vR01_24

private theorem pR01_12 :
    Dense.pack ((R.drop 12).take 12) 2831 14 0 1 vR01_24 = vR01_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_12 : Dense.pack (R.drop 12) 2831 14 0 1 0 = vR01_12 :=
  Dense.suffix (start := 12) (count := 12) qR01_24 pR01_12

private theorem pR01_0 :
    Dense.pack (R.take 12) 2831 14 0 1 vR01_12 = result01 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_0 : Dense.pack R 2831 14 0 1 0 = result01 :=
  Dense.first (count := 12) qR01_12 pR01_0

private theorem check01 : Dense.widePack L 2831 14 0 1 0 = Dense.widePack R 2831 14 0 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL01_0,qR01_0]

private theorem check02 : Dense.widePack L 2831 5 0 2 0 = Dense.widePack R 2831 5 0 2 0 := by
  decide +kernel

private noncomputable def vL03_96 : Nat :=
  sevenBlock! L 2831 23 0 3 96 6 0

private theorem qL03_96 : Dense.pack (L.drop 96) 2831 23 0 3 0 = vL03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL03_88 : Nat :=
  sevenBlock! L 2831 23 0 3 88 8 vL03_96

private theorem pL03_88 :
    Dense.pack ((L.drop 88).take 8) 2831 23 0 3 vL03_96 = vL03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_88 : Dense.pack (L.drop 88) 2831 23 0 3 0 = vL03_88 :=
  Dense.suffix (start := 88) (count := 8) qL03_96 pL03_88

private noncomputable def vL03_80 : Nat :=
  sevenBlock! L 2831 23 0 3 80 8 vL03_88

private theorem pL03_80 :
    Dense.pack ((L.drop 80).take 8) 2831 23 0 3 vL03_88 = vL03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_80 : Dense.pack (L.drop 80) 2831 23 0 3 0 = vL03_80 :=
  Dense.suffix (start := 80) (count := 8) qL03_88 pL03_80

private noncomputable def vL03_72 : Nat :=
  sevenBlock! L 2831 23 0 3 72 8 vL03_80

private theorem pL03_72 :
    Dense.pack ((L.drop 72).take 8) 2831 23 0 3 vL03_80 = vL03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_72 : Dense.pack (L.drop 72) 2831 23 0 3 0 = vL03_72 :=
  Dense.suffix (start := 72) (count := 8) qL03_80 pL03_72

private noncomputable def vL03_64 : Nat :=
  sevenBlock! L 2831 23 0 3 64 8 vL03_72

private theorem pL03_64 :
    Dense.pack ((L.drop 64).take 8) 2831 23 0 3 vL03_72 = vL03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_64 : Dense.pack (L.drop 64) 2831 23 0 3 0 = vL03_64 :=
  Dense.suffix (start := 64) (count := 8) qL03_72 pL03_64

private noncomputable def vL03_56 : Nat :=
  sevenBlock! L 2831 23 0 3 56 8 vL03_64

private theorem pL03_56 :
    Dense.pack ((L.drop 56).take 8) 2831 23 0 3 vL03_64 = vL03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_56 : Dense.pack (L.drop 56) 2831 23 0 3 0 = vL03_56 :=
  Dense.suffix (start := 56) (count := 8) qL03_64 pL03_56

private noncomputable def vL03_48 : Nat :=
  sevenBlock! L 2831 23 0 3 48 8 vL03_56

private theorem pL03_48 :
    Dense.pack ((L.drop 48).take 8) 2831 23 0 3 vL03_56 = vL03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_48 : Dense.pack (L.drop 48) 2831 23 0 3 0 = vL03_48 :=
  Dense.suffix (start := 48) (count := 8) qL03_56 pL03_48

private noncomputable def vL03_40 : Nat :=
  sevenBlock! L 2831 23 0 3 40 8 vL03_48

private theorem pL03_40 :
    Dense.pack ((L.drop 40).take 8) 2831 23 0 3 vL03_48 = vL03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_40 : Dense.pack (L.drop 40) 2831 23 0 3 0 = vL03_40 :=
  Dense.suffix (start := 40) (count := 8) qL03_48 pL03_40

private noncomputable def vL03_32 : Nat :=
  sevenBlock! L 2831 23 0 3 32 8 vL03_40

private theorem pL03_32 :
    Dense.pack ((L.drop 32).take 8) 2831 23 0 3 vL03_40 = vL03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_32 : Dense.pack (L.drop 32) 2831 23 0 3 0 = vL03_32 :=
  Dense.suffix (start := 32) (count := 8) qL03_40 pL03_32

private noncomputable def vL03_24 : Nat :=
  sevenBlock! L 2831 23 0 3 24 8 vL03_32

private theorem pL03_24 :
    Dense.pack ((L.drop 24).take 8) 2831 23 0 3 vL03_32 = vL03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_24 : Dense.pack (L.drop 24) 2831 23 0 3 0 = vL03_24 :=
  Dense.suffix (start := 24) (count := 8) qL03_32 pL03_24

private noncomputable def vL03_16 : Nat :=
  sevenBlock! L 2831 23 0 3 16 8 vL03_24

private theorem pL03_16 :
    Dense.pack ((L.drop 16).take 8) 2831 23 0 3 vL03_24 = vL03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_16 : Dense.pack (L.drop 16) 2831 23 0 3 0 = vL03_16 :=
  Dense.suffix (start := 16) (count := 8) qL03_24 pL03_16

private noncomputable def vL03_8 : Nat :=
  sevenBlock! L 2831 23 0 3 8 8 vL03_16

private theorem pL03_8 :
    Dense.pack ((L.drop 8).take 8) 2831 23 0 3 vL03_16 = vL03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_8 : Dense.pack (L.drop 8) 2831 23 0 3 0 = vL03_8 :=
  Dense.suffix (start := 8) (count := 8) qL03_16 pL03_8

private noncomputable def result03 : Nat :=
  sevenBlock! L 2831 23 0 3 0 8 vL03_8

private theorem pL03_0 :
    Dense.pack (L.take 8) 2831 23 0 3 vL03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_0 : Dense.pack L 2831 23 0 3 0 = result03 :=
  Dense.first (count := 8) qL03_8 pL03_0

private noncomputable def vR03_96 : Nat :=
  sevenBlock! R 2831 23 0 3 96 6 0

private theorem qR03_96 : Dense.pack (R.drop 96) 2831 23 0 3 0 = vR03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR03_88 : Nat :=
  sevenBlock! R 2831 23 0 3 88 8 vR03_96

private theorem pR03_88 :
    Dense.pack ((R.drop 88).take 8) 2831 23 0 3 vR03_96 = vR03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_88 : Dense.pack (R.drop 88) 2831 23 0 3 0 = vR03_88 :=
  Dense.suffix (start := 88) (count := 8) qR03_96 pR03_88

private noncomputable def vR03_80 : Nat :=
  sevenBlock! R 2831 23 0 3 80 8 vR03_88

private theorem pR03_80 :
    Dense.pack ((R.drop 80).take 8) 2831 23 0 3 vR03_88 = vR03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_80 : Dense.pack (R.drop 80) 2831 23 0 3 0 = vR03_80 :=
  Dense.suffix (start := 80) (count := 8) qR03_88 pR03_80

private noncomputable def vR03_72 : Nat :=
  sevenBlock! R 2831 23 0 3 72 8 vR03_80

private theorem pR03_72 :
    Dense.pack ((R.drop 72).take 8) 2831 23 0 3 vR03_80 = vR03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_72 : Dense.pack (R.drop 72) 2831 23 0 3 0 = vR03_72 :=
  Dense.suffix (start := 72) (count := 8) qR03_80 pR03_72

private noncomputable def vR03_64 : Nat :=
  sevenBlock! R 2831 23 0 3 64 8 vR03_72

private theorem pR03_64 :
    Dense.pack ((R.drop 64).take 8) 2831 23 0 3 vR03_72 = vR03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_64 : Dense.pack (R.drop 64) 2831 23 0 3 0 = vR03_64 :=
  Dense.suffix (start := 64) (count := 8) qR03_72 pR03_64

private noncomputable def vR03_56 : Nat :=
  sevenBlock! R 2831 23 0 3 56 8 vR03_64

private theorem pR03_56 :
    Dense.pack ((R.drop 56).take 8) 2831 23 0 3 vR03_64 = vR03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_56 : Dense.pack (R.drop 56) 2831 23 0 3 0 = vR03_56 :=
  Dense.suffix (start := 56) (count := 8) qR03_64 pR03_56

private noncomputable def vR03_48 : Nat :=
  sevenBlock! R 2831 23 0 3 48 8 vR03_56

private theorem pR03_48 :
    Dense.pack ((R.drop 48).take 8) 2831 23 0 3 vR03_56 = vR03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_48 : Dense.pack (R.drop 48) 2831 23 0 3 0 = vR03_48 :=
  Dense.suffix (start := 48) (count := 8) qR03_56 pR03_48

private noncomputable def vR03_40 : Nat :=
  sevenBlock! R 2831 23 0 3 40 8 vR03_48

private theorem pR03_40 :
    Dense.pack ((R.drop 40).take 8) 2831 23 0 3 vR03_48 = vR03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_40 : Dense.pack (R.drop 40) 2831 23 0 3 0 = vR03_40 :=
  Dense.suffix (start := 40) (count := 8) qR03_48 pR03_40

private noncomputable def vR03_32 : Nat :=
  sevenBlock! R 2831 23 0 3 32 8 vR03_40

private theorem pR03_32 :
    Dense.pack ((R.drop 32).take 8) 2831 23 0 3 vR03_40 = vR03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_32 : Dense.pack (R.drop 32) 2831 23 0 3 0 = vR03_32 :=
  Dense.suffix (start := 32) (count := 8) qR03_40 pR03_32

private noncomputable def vR03_24 : Nat :=
  sevenBlock! R 2831 23 0 3 24 8 vR03_32

private theorem pR03_24 :
    Dense.pack ((R.drop 24).take 8) 2831 23 0 3 vR03_32 = vR03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_24 : Dense.pack (R.drop 24) 2831 23 0 3 0 = vR03_24 :=
  Dense.suffix (start := 24) (count := 8) qR03_32 pR03_24

private noncomputable def vR03_16 : Nat :=
  sevenBlock! R 2831 23 0 3 16 8 vR03_24

private theorem pR03_16 :
    Dense.pack ((R.drop 16).take 8) 2831 23 0 3 vR03_24 = vR03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_16 : Dense.pack (R.drop 16) 2831 23 0 3 0 = vR03_16 :=
  Dense.suffix (start := 16) (count := 8) qR03_24 pR03_16

private noncomputable def vR03_8 : Nat :=
  sevenBlock! R 2831 23 0 3 8 8 vR03_16

private theorem pR03_8 :
    Dense.pack ((R.drop 8).take 8) 2831 23 0 3 vR03_16 = vR03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_8 : Dense.pack (R.drop 8) 2831 23 0 3 0 = vR03_8 :=
  Dense.suffix (start := 8) (count := 8) qR03_16 pR03_8

private theorem pR03_0 :
    Dense.pack (R.take 8) 2831 23 0 3 vR03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_0 : Dense.pack R 2831 23 0 3 0 = result03 :=
  Dense.first (count := 8) qR03_8 pR03_0

private theorem check03 : Dense.widePack L 2831 23 0 3 0 = Dense.widePack R 2831 23 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL03_0,qR03_0]

private noncomputable def vL04_96 : Nat :=
  sevenBlock! L 2831 19 0 4 96 6 0

private theorem qL04_96 : Dense.pack (L.drop 96) 2831 19 0 4 0 = vL04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL04_84 : Nat :=
  sevenBlock! L 2831 19 0 4 84 12 vL04_96

private theorem pL04_84 :
    Dense.pack ((L.drop 84).take 12) 2831 19 0 4 vL04_96 = vL04_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_84 : Dense.pack (L.drop 84) 2831 19 0 4 0 = vL04_84 :=
  Dense.suffix (start := 84) (count := 12) qL04_96 pL04_84

private noncomputable def vL04_72 : Nat :=
  sevenBlock! L 2831 19 0 4 72 12 vL04_84

private theorem pL04_72 :
    Dense.pack ((L.drop 72).take 12) 2831 19 0 4 vL04_84 = vL04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_72 : Dense.pack (L.drop 72) 2831 19 0 4 0 = vL04_72 :=
  Dense.suffix (start := 72) (count := 12) qL04_84 pL04_72

private noncomputable def vL04_60 : Nat :=
  sevenBlock! L 2831 19 0 4 60 12 vL04_72

private theorem pL04_60 :
    Dense.pack ((L.drop 60).take 12) 2831 19 0 4 vL04_72 = vL04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_60 : Dense.pack (L.drop 60) 2831 19 0 4 0 = vL04_60 :=
  Dense.suffix (start := 60) (count := 12) qL04_72 pL04_60

private noncomputable def vL04_48 : Nat :=
  sevenBlock! L 2831 19 0 4 48 12 vL04_60

private theorem pL04_48 :
    Dense.pack ((L.drop 48).take 12) 2831 19 0 4 vL04_60 = vL04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_48 : Dense.pack (L.drop 48) 2831 19 0 4 0 = vL04_48 :=
  Dense.suffix (start := 48) (count := 12) qL04_60 pL04_48

private noncomputable def vL04_36 : Nat :=
  sevenBlock! L 2831 19 0 4 36 12 vL04_48

private theorem pL04_36 :
    Dense.pack ((L.drop 36).take 12) 2831 19 0 4 vL04_48 = vL04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_36 : Dense.pack (L.drop 36) 2831 19 0 4 0 = vL04_36 :=
  Dense.suffix (start := 36) (count := 12) qL04_48 pL04_36

private noncomputable def vL04_24 : Nat :=
  sevenBlock! L 2831 19 0 4 24 12 vL04_36

private theorem pL04_24 :
    Dense.pack ((L.drop 24).take 12) 2831 19 0 4 vL04_36 = vL04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_24 : Dense.pack (L.drop 24) 2831 19 0 4 0 = vL04_24 :=
  Dense.suffix (start := 24) (count := 12) qL04_36 pL04_24

private noncomputable def vL04_12 : Nat :=
  sevenBlock! L 2831 19 0 4 12 12 vL04_24

private theorem pL04_12 :
    Dense.pack ((L.drop 12).take 12) 2831 19 0 4 vL04_24 = vL04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_12 : Dense.pack (L.drop 12) 2831 19 0 4 0 = vL04_12 :=
  Dense.suffix (start := 12) (count := 12) qL04_24 pL04_12

private noncomputable def result04 : Nat :=
  sevenBlock! L 2831 19 0 4 0 12 vL04_12

private theorem pL04_0 :
    Dense.pack (L.take 12) 2831 19 0 4 vL04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_0 : Dense.pack L 2831 19 0 4 0 = result04 :=
  Dense.first (count := 12) qL04_12 pL04_0

private noncomputable def vR04_96 : Nat :=
  sevenBlock! R 2831 19 0 4 96 6 0

private theorem qR04_96 : Dense.pack (R.drop 96) 2831 19 0 4 0 = vR04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR04_84 : Nat :=
  sevenBlock! R 2831 19 0 4 84 12 vR04_96

private theorem pR04_84 :
    Dense.pack ((R.drop 84).take 12) 2831 19 0 4 vR04_96 = vR04_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_84 : Dense.pack (R.drop 84) 2831 19 0 4 0 = vR04_84 :=
  Dense.suffix (start := 84) (count := 12) qR04_96 pR04_84

private noncomputable def vR04_72 : Nat :=
  sevenBlock! R 2831 19 0 4 72 12 vR04_84

private theorem pR04_72 :
    Dense.pack ((R.drop 72).take 12) 2831 19 0 4 vR04_84 = vR04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_72 : Dense.pack (R.drop 72) 2831 19 0 4 0 = vR04_72 :=
  Dense.suffix (start := 72) (count := 12) qR04_84 pR04_72

private noncomputable def vR04_60 : Nat :=
  sevenBlock! R 2831 19 0 4 60 12 vR04_72

private theorem pR04_60 :
    Dense.pack ((R.drop 60).take 12) 2831 19 0 4 vR04_72 = vR04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_60 : Dense.pack (R.drop 60) 2831 19 0 4 0 = vR04_60 :=
  Dense.suffix (start := 60) (count := 12) qR04_72 pR04_60

private noncomputable def vR04_48 : Nat :=
  sevenBlock! R 2831 19 0 4 48 12 vR04_60

private theorem pR04_48 :
    Dense.pack ((R.drop 48).take 12) 2831 19 0 4 vR04_60 = vR04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_48 : Dense.pack (R.drop 48) 2831 19 0 4 0 = vR04_48 :=
  Dense.suffix (start := 48) (count := 12) qR04_60 pR04_48

private noncomputable def vR04_36 : Nat :=
  sevenBlock! R 2831 19 0 4 36 12 vR04_48

private theorem pR04_36 :
    Dense.pack ((R.drop 36).take 12) 2831 19 0 4 vR04_48 = vR04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_36 : Dense.pack (R.drop 36) 2831 19 0 4 0 = vR04_36 :=
  Dense.suffix (start := 36) (count := 12) qR04_48 pR04_36

private noncomputable def vR04_24 : Nat :=
  sevenBlock! R 2831 19 0 4 24 12 vR04_36

private theorem pR04_24 :
    Dense.pack ((R.drop 24).take 12) 2831 19 0 4 vR04_36 = vR04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_24 : Dense.pack (R.drop 24) 2831 19 0 4 0 = vR04_24 :=
  Dense.suffix (start := 24) (count := 12) qR04_36 pR04_24

private noncomputable def vR04_12 : Nat :=
  sevenBlock! R 2831 19 0 4 12 12 vR04_24

private theorem pR04_12 :
    Dense.pack ((R.drop 12).take 12) 2831 19 0 4 vR04_24 = vR04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_12 : Dense.pack (R.drop 12) 2831 19 0 4 0 = vR04_12 :=
  Dense.suffix (start := 12) (count := 12) qR04_24 pR04_12

private theorem pR04_0 :
    Dense.pack (R.take 12) 2831 19 0 4 vR04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_0 : Dense.pack R 2831 19 0 4 0 = result04 :=
  Dense.first (count := 12) qR04_12 pR04_0

private theorem check04 : Dense.widePack L 2831 19 0 4 0 = Dense.widePack R 2831 19 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL04_0,qR04_0]

private theorem check05 : Dense.widePack L 2831 8 0 5 0 = Dense.widePack R 2831 8 0 5 0 := by
  decide +kernel

theorem rowA0 : Signed.testRow L R 2831 m axis 0 = true := by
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
