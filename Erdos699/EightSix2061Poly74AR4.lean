module

public import Erdos699.EightSix2061Poly74AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL40_72 : Nat :=
  sevenBlock! L 794 17 4 0 72 3 0

private theorem qL40_72 : Dense.pack (L.drop 72) 794 17 4 0 0 = vL40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL40_60 : Nat :=
  sevenBlock! L 794 17 4 0 60 12 vL40_72

private theorem pL40_60 :
    Dense.pack ((L.drop 60).take 12) 794 17 4 0 vL40_72 = vL40_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_60 : Dense.pack (L.drop 60) 794 17 4 0 0 = vL40_60 :=
  Dense.suffix (start := 60) (count := 12) qL40_72 pL40_60

private noncomputable def vL40_48 : Nat :=
  sevenBlock! L 794 17 4 0 48 12 vL40_60

private theorem pL40_48 :
    Dense.pack ((L.drop 48).take 12) 794 17 4 0 vL40_60 = vL40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_48 : Dense.pack (L.drop 48) 794 17 4 0 0 = vL40_48 :=
  Dense.suffix (start := 48) (count := 12) qL40_60 pL40_48

private noncomputable def vL40_36 : Nat :=
  sevenBlock! L 794 17 4 0 36 12 vL40_48

private theorem pL40_36 :
    Dense.pack ((L.drop 36).take 12) 794 17 4 0 vL40_48 = vL40_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_36 : Dense.pack (L.drop 36) 794 17 4 0 0 = vL40_36 :=
  Dense.suffix (start := 36) (count := 12) qL40_48 pL40_36

private noncomputable def vL40_24 : Nat :=
  sevenBlock! L 794 17 4 0 24 12 vL40_36

private theorem pL40_24 :
    Dense.pack ((L.drop 24).take 12) 794 17 4 0 vL40_36 = vL40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_24 : Dense.pack (L.drop 24) 794 17 4 0 0 = vL40_24 :=
  Dense.suffix (start := 24) (count := 12) qL40_36 pL40_24

private noncomputable def vL40_12 : Nat :=
  sevenBlock! L 794 17 4 0 12 12 vL40_24

private theorem pL40_12 :
    Dense.pack ((L.drop 12).take 12) 794 17 4 0 vL40_24 = vL40_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_12 : Dense.pack (L.drop 12) 794 17 4 0 0 = vL40_12 :=
  Dense.suffix (start := 12) (count := 12) qL40_24 pL40_12

private noncomputable def result40 : Nat :=
  sevenBlock! L 794 17 4 0 0 12 vL40_12

private theorem pL40_0 :
    Dense.pack (L.take 12) 794 17 4 0 vL40_12 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_0 : Dense.pack L 794 17 4 0 0 = result40 :=
  Dense.first (count := 12) qL40_12 pL40_0

private noncomputable def vR40_72 : Nat :=
  sevenBlock! R 794 17 4 0 72 3 0

private theorem qR40_72 : Dense.pack (R.drop 72) 794 17 4 0 0 = vR40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR40_60 : Nat :=
  sevenBlock! R 794 17 4 0 60 12 vR40_72

private theorem pR40_60 :
    Dense.pack ((R.drop 60).take 12) 794 17 4 0 vR40_72 = vR40_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_60 : Dense.pack (R.drop 60) 794 17 4 0 0 = vR40_60 :=
  Dense.suffix (start := 60) (count := 12) qR40_72 pR40_60

private noncomputable def vR40_48 : Nat :=
  sevenBlock! R 794 17 4 0 48 12 vR40_60

private theorem pR40_48 :
    Dense.pack ((R.drop 48).take 12) 794 17 4 0 vR40_60 = vR40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_48 : Dense.pack (R.drop 48) 794 17 4 0 0 = vR40_48 :=
  Dense.suffix (start := 48) (count := 12) qR40_60 pR40_48

private noncomputable def vR40_36 : Nat :=
  sevenBlock! R 794 17 4 0 36 12 vR40_48

private theorem pR40_36 :
    Dense.pack ((R.drop 36).take 12) 794 17 4 0 vR40_48 = vR40_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_36 : Dense.pack (R.drop 36) 794 17 4 0 0 = vR40_36 :=
  Dense.suffix (start := 36) (count := 12) qR40_48 pR40_36

private noncomputable def vR40_24 : Nat :=
  sevenBlock! R 794 17 4 0 24 12 vR40_36

private theorem pR40_24 :
    Dense.pack ((R.drop 24).take 12) 794 17 4 0 vR40_36 = vR40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_24 : Dense.pack (R.drop 24) 794 17 4 0 0 = vR40_24 :=
  Dense.suffix (start := 24) (count := 12) qR40_36 pR40_24

private noncomputable def vR40_12 : Nat :=
  sevenBlock! R 794 17 4 0 12 12 vR40_24

private theorem pR40_12 :
    Dense.pack ((R.drop 12).take 12) 794 17 4 0 vR40_24 = vR40_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_12 : Dense.pack (R.drop 12) 794 17 4 0 0 = vR40_12 :=
  Dense.suffix (start := 12) (count := 12) qR40_24 pR40_12

private theorem pR40_0 :
    Dense.pack (R.take 12) 794 17 4 0 vR40_12 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_0 : Dense.pack R 794 17 4 0 0 = result40 :=
  Dense.first (count := 12) qR40_12 pR40_0

private theorem check40 : Dense.widePack L 794 17 4 0 0 = Dense.widePack R 794 17 4 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL40_0,qR40_0]

private noncomputable def vL41_72 : Nat :=
  sevenBlock! L 794 16 4 1 72 3 0

private theorem qL41_72 : Dense.pack (L.drop 72) 794 16 4 1 0 = vL41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL41_60 : Nat :=
  sevenBlock! L 794 16 4 1 60 12 vL41_72

private theorem pL41_60 :
    Dense.pack ((L.drop 60).take 12) 794 16 4 1 vL41_72 = vL41_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_60 : Dense.pack (L.drop 60) 794 16 4 1 0 = vL41_60 :=
  Dense.suffix (start := 60) (count := 12) qL41_72 pL41_60

private noncomputable def vL41_48 : Nat :=
  sevenBlock! L 794 16 4 1 48 12 vL41_60

private theorem pL41_48 :
    Dense.pack ((L.drop 48).take 12) 794 16 4 1 vL41_60 = vL41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_48 : Dense.pack (L.drop 48) 794 16 4 1 0 = vL41_48 :=
  Dense.suffix (start := 48) (count := 12) qL41_60 pL41_48

private noncomputable def vL41_36 : Nat :=
  sevenBlock! L 794 16 4 1 36 12 vL41_48

private theorem pL41_36 :
    Dense.pack ((L.drop 36).take 12) 794 16 4 1 vL41_48 = vL41_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_36 : Dense.pack (L.drop 36) 794 16 4 1 0 = vL41_36 :=
  Dense.suffix (start := 36) (count := 12) qL41_48 pL41_36

private noncomputable def vL41_24 : Nat :=
  sevenBlock! L 794 16 4 1 24 12 vL41_36

private theorem pL41_24 :
    Dense.pack ((L.drop 24).take 12) 794 16 4 1 vL41_36 = vL41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_24 : Dense.pack (L.drop 24) 794 16 4 1 0 = vL41_24 :=
  Dense.suffix (start := 24) (count := 12) qL41_36 pL41_24

private noncomputable def vL41_12 : Nat :=
  sevenBlock! L 794 16 4 1 12 12 vL41_24

private theorem pL41_12 :
    Dense.pack ((L.drop 12).take 12) 794 16 4 1 vL41_24 = vL41_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_12 : Dense.pack (L.drop 12) 794 16 4 1 0 = vL41_12 :=
  Dense.suffix (start := 12) (count := 12) qL41_24 pL41_12

private noncomputable def result41 : Nat :=
  sevenBlock! L 794 16 4 1 0 12 vL41_12

private theorem pL41_0 :
    Dense.pack (L.take 12) 794 16 4 1 vL41_12 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_0 : Dense.pack L 794 16 4 1 0 = result41 :=
  Dense.first (count := 12) qL41_12 pL41_0

private noncomputable def vR41_72 : Nat :=
  sevenBlock! R 794 16 4 1 72 3 0

private theorem qR41_72 : Dense.pack (R.drop 72) 794 16 4 1 0 = vR41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR41_60 : Nat :=
  sevenBlock! R 794 16 4 1 60 12 vR41_72

private theorem pR41_60 :
    Dense.pack ((R.drop 60).take 12) 794 16 4 1 vR41_72 = vR41_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_60 : Dense.pack (R.drop 60) 794 16 4 1 0 = vR41_60 :=
  Dense.suffix (start := 60) (count := 12) qR41_72 pR41_60

private noncomputable def vR41_48 : Nat :=
  sevenBlock! R 794 16 4 1 48 12 vR41_60

private theorem pR41_48 :
    Dense.pack ((R.drop 48).take 12) 794 16 4 1 vR41_60 = vR41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_48 : Dense.pack (R.drop 48) 794 16 4 1 0 = vR41_48 :=
  Dense.suffix (start := 48) (count := 12) qR41_60 pR41_48

private noncomputable def vR41_36 : Nat :=
  sevenBlock! R 794 16 4 1 36 12 vR41_48

private theorem pR41_36 :
    Dense.pack ((R.drop 36).take 12) 794 16 4 1 vR41_48 = vR41_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_36 : Dense.pack (R.drop 36) 794 16 4 1 0 = vR41_36 :=
  Dense.suffix (start := 36) (count := 12) qR41_48 pR41_36

private noncomputable def vR41_24 : Nat :=
  sevenBlock! R 794 16 4 1 24 12 vR41_36

private theorem pR41_24 :
    Dense.pack ((R.drop 24).take 12) 794 16 4 1 vR41_36 = vR41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_24 : Dense.pack (R.drop 24) 794 16 4 1 0 = vR41_24 :=
  Dense.suffix (start := 24) (count := 12) qR41_36 pR41_24

private noncomputable def vR41_12 : Nat :=
  sevenBlock! R 794 16 4 1 12 12 vR41_24

private theorem pR41_12 :
    Dense.pack ((R.drop 12).take 12) 794 16 4 1 vR41_24 = vR41_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_12 : Dense.pack (R.drop 12) 794 16 4 1 0 = vR41_12 :=
  Dense.suffix (start := 12) (count := 12) qR41_24 pR41_12

private theorem pR41_0 :
    Dense.pack (R.take 12) 794 16 4 1 vR41_12 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_0 : Dense.pack R 794 16 4 1 0 = result41 :=
  Dense.first (count := 12) qR41_12 pR41_0

private theorem check41 : Dense.widePack L 794 16 4 1 0 = Dense.widePack R 794 16 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL41_0,qR41_0]

private theorem check42 : Dense.widePack L 794 11 4 2 0 = Dense.widePack R 794 11 4 2 0 := by
  decide +kernel

private noncomputable def vL43_72 : Nat :=
  sevenBlock! L 794 22 4 3 72 3 0

private theorem qL43_72 : Dense.pack (L.drop 72) 794 22 4 3 0 = vL43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL43_64 : Nat :=
  sevenBlock! L 794 22 4 3 64 8 vL43_72

private theorem pL43_64 :
    Dense.pack ((L.drop 64).take 8) 794 22 4 3 vL43_72 = vL43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_64 : Dense.pack (L.drop 64) 794 22 4 3 0 = vL43_64 :=
  Dense.suffix (start := 64) (count := 8) qL43_72 pL43_64

private noncomputable def vL43_56 : Nat :=
  sevenBlock! L 794 22 4 3 56 8 vL43_64

private theorem pL43_56 :
    Dense.pack ((L.drop 56).take 8) 794 22 4 3 vL43_64 = vL43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_56 : Dense.pack (L.drop 56) 794 22 4 3 0 = vL43_56 :=
  Dense.suffix (start := 56) (count := 8) qL43_64 pL43_56

private noncomputable def vL43_48 : Nat :=
  sevenBlock! L 794 22 4 3 48 8 vL43_56

private theorem pL43_48 :
    Dense.pack ((L.drop 48).take 8) 794 22 4 3 vL43_56 = vL43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_48 : Dense.pack (L.drop 48) 794 22 4 3 0 = vL43_48 :=
  Dense.suffix (start := 48) (count := 8) qL43_56 pL43_48

private noncomputable def vL43_40 : Nat :=
  sevenBlock! L 794 22 4 3 40 8 vL43_48

private theorem pL43_40 :
    Dense.pack ((L.drop 40).take 8) 794 22 4 3 vL43_48 = vL43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_40 : Dense.pack (L.drop 40) 794 22 4 3 0 = vL43_40 :=
  Dense.suffix (start := 40) (count := 8) qL43_48 pL43_40

private noncomputable def vL43_32 : Nat :=
  sevenBlock! L 794 22 4 3 32 8 vL43_40

private theorem pL43_32 :
    Dense.pack ((L.drop 32).take 8) 794 22 4 3 vL43_40 = vL43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_32 : Dense.pack (L.drop 32) 794 22 4 3 0 = vL43_32 :=
  Dense.suffix (start := 32) (count := 8) qL43_40 pL43_32

private noncomputable def vL43_24 : Nat :=
  sevenBlock! L 794 22 4 3 24 8 vL43_32

private theorem pL43_24 :
    Dense.pack ((L.drop 24).take 8) 794 22 4 3 vL43_32 = vL43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_24 : Dense.pack (L.drop 24) 794 22 4 3 0 = vL43_24 :=
  Dense.suffix (start := 24) (count := 8) qL43_32 pL43_24

private noncomputable def vL43_16 : Nat :=
  sevenBlock! L 794 22 4 3 16 8 vL43_24

private theorem pL43_16 :
    Dense.pack ((L.drop 16).take 8) 794 22 4 3 vL43_24 = vL43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_16 : Dense.pack (L.drop 16) 794 22 4 3 0 = vL43_16 :=
  Dense.suffix (start := 16) (count := 8) qL43_24 pL43_16

private noncomputable def vL43_8 : Nat :=
  sevenBlock! L 794 22 4 3 8 8 vL43_16

private theorem pL43_8 :
    Dense.pack ((L.drop 8).take 8) 794 22 4 3 vL43_16 = vL43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_8 : Dense.pack (L.drop 8) 794 22 4 3 0 = vL43_8 :=
  Dense.suffix (start := 8) (count := 8) qL43_16 pL43_8

private noncomputable def result43 : Nat :=
  sevenBlock! L 794 22 4 3 0 8 vL43_8

private theorem pL43_0 :
    Dense.pack (L.take 8) 794 22 4 3 vL43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_0 : Dense.pack L 794 22 4 3 0 = result43 :=
  Dense.first (count := 8) qL43_8 pL43_0

private noncomputable def vR43_72 : Nat :=
  sevenBlock! R 794 22 4 3 72 3 0

private theorem qR43_72 : Dense.pack (R.drop 72) 794 22 4 3 0 = vR43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR43_64 : Nat :=
  sevenBlock! R 794 22 4 3 64 8 vR43_72

private theorem pR43_64 :
    Dense.pack ((R.drop 64).take 8) 794 22 4 3 vR43_72 = vR43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_64 : Dense.pack (R.drop 64) 794 22 4 3 0 = vR43_64 :=
  Dense.suffix (start := 64) (count := 8) qR43_72 pR43_64

private noncomputable def vR43_56 : Nat :=
  sevenBlock! R 794 22 4 3 56 8 vR43_64

private theorem pR43_56 :
    Dense.pack ((R.drop 56).take 8) 794 22 4 3 vR43_64 = vR43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_56 : Dense.pack (R.drop 56) 794 22 4 3 0 = vR43_56 :=
  Dense.suffix (start := 56) (count := 8) qR43_64 pR43_56

private noncomputable def vR43_48 : Nat :=
  sevenBlock! R 794 22 4 3 48 8 vR43_56

private theorem pR43_48 :
    Dense.pack ((R.drop 48).take 8) 794 22 4 3 vR43_56 = vR43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_48 : Dense.pack (R.drop 48) 794 22 4 3 0 = vR43_48 :=
  Dense.suffix (start := 48) (count := 8) qR43_56 pR43_48

private noncomputable def vR43_40 : Nat :=
  sevenBlock! R 794 22 4 3 40 8 vR43_48

private theorem pR43_40 :
    Dense.pack ((R.drop 40).take 8) 794 22 4 3 vR43_48 = vR43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_40 : Dense.pack (R.drop 40) 794 22 4 3 0 = vR43_40 :=
  Dense.suffix (start := 40) (count := 8) qR43_48 pR43_40

private noncomputable def vR43_32 : Nat :=
  sevenBlock! R 794 22 4 3 32 8 vR43_40

private theorem pR43_32 :
    Dense.pack ((R.drop 32).take 8) 794 22 4 3 vR43_40 = vR43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_32 : Dense.pack (R.drop 32) 794 22 4 3 0 = vR43_32 :=
  Dense.suffix (start := 32) (count := 8) qR43_40 pR43_32

private noncomputable def vR43_24 : Nat :=
  sevenBlock! R 794 22 4 3 24 8 vR43_32

private theorem pR43_24 :
    Dense.pack ((R.drop 24).take 8) 794 22 4 3 vR43_32 = vR43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_24 : Dense.pack (R.drop 24) 794 22 4 3 0 = vR43_24 :=
  Dense.suffix (start := 24) (count := 8) qR43_32 pR43_24

private noncomputable def vR43_16 : Nat :=
  sevenBlock! R 794 22 4 3 16 8 vR43_24

private theorem pR43_16 :
    Dense.pack ((R.drop 16).take 8) 794 22 4 3 vR43_24 = vR43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_16 : Dense.pack (R.drop 16) 794 22 4 3 0 = vR43_16 :=
  Dense.suffix (start := 16) (count := 8) qR43_24 pR43_16

private noncomputable def vR43_8 : Nat :=
  sevenBlock! R 794 22 4 3 8 8 vR43_16

private theorem pR43_8 :
    Dense.pack ((R.drop 8).take 8) 794 22 4 3 vR43_16 = vR43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_8 : Dense.pack (R.drop 8) 794 22 4 3 0 = vR43_8 :=
  Dense.suffix (start := 8) (count := 8) qR43_16 pR43_8

private theorem pR43_0 :
    Dense.pack (R.take 8) 794 22 4 3 vR43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_0 : Dense.pack R 794 22 4 3 0 = result43 :=
  Dense.first (count := 8) qR43_8 pR43_0

private theorem check43 : Dense.widePack L 794 22 4 3 0 = Dense.widePack R 794 22 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL43_0,qR43_0]

theorem rowA4 : Signed.testRow L R 794 m axis 4 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 4 := ht
  interval_cases t
  · exact Or.inr check40
  · exact Or.inr check41
  · exact Or.inr check42
  · exact Or.inr check43

end Erdos699.Peaks.Eight.Six2061.P74
