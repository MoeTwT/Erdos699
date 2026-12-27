module

public import Erdos699.EightEarlyFlatSevenPoly96AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatSeven.P96
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check10 : Dense.widePack L 3235 12 1 0 0 = Dense.widePack R 3235 12 1 0 0 := by
  decide +kernel

private theorem check11 : Dense.widePack L 3235 12 1 1 0 = Dense.widePack R 3235 12 1 1 0 := by
  decide +kernel

private noncomputable def vL12_96 : Nat :=
  sevenBlock! L 3235 24 1 2 96 1 0

private theorem qL12_96 : Dense.pack (L.drop 96) 3235 24 1 2 0 = vL12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL12_88 : Nat :=
  sevenBlock! L 3235 24 1 2 88 8 vL12_96

private theorem pL12_88 :
    Dense.pack ((L.drop 88).take 8) 3235 24 1 2 vL12_96 = vL12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_88 : Dense.pack (L.drop 88) 3235 24 1 2 0 = vL12_88 :=
  Dense.suffix (start := 88) (count := 8) qL12_96 pL12_88

private noncomputable def vL12_80 : Nat :=
  sevenBlock! L 3235 24 1 2 80 8 vL12_88

private theorem pL12_80 :
    Dense.pack ((L.drop 80).take 8) 3235 24 1 2 vL12_88 = vL12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_80 : Dense.pack (L.drop 80) 3235 24 1 2 0 = vL12_80 :=
  Dense.suffix (start := 80) (count := 8) qL12_88 pL12_80

private noncomputable def vL12_72 : Nat :=
  sevenBlock! L 3235 24 1 2 72 8 vL12_80

private theorem pL12_72 :
    Dense.pack ((L.drop 72).take 8) 3235 24 1 2 vL12_80 = vL12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_72 : Dense.pack (L.drop 72) 3235 24 1 2 0 = vL12_72 :=
  Dense.suffix (start := 72) (count := 8) qL12_80 pL12_72

private noncomputable def vL12_64 : Nat :=
  sevenBlock! L 3235 24 1 2 64 8 vL12_72

private theorem pL12_64 :
    Dense.pack ((L.drop 64).take 8) 3235 24 1 2 vL12_72 = vL12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_64 : Dense.pack (L.drop 64) 3235 24 1 2 0 = vL12_64 :=
  Dense.suffix (start := 64) (count := 8) qL12_72 pL12_64

private noncomputable def vL12_56 : Nat :=
  sevenBlock! L 3235 24 1 2 56 8 vL12_64

private theorem pL12_56 :
    Dense.pack ((L.drop 56).take 8) 3235 24 1 2 vL12_64 = vL12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_56 : Dense.pack (L.drop 56) 3235 24 1 2 0 = vL12_56 :=
  Dense.suffix (start := 56) (count := 8) qL12_64 pL12_56

private noncomputable def vL12_48 : Nat :=
  sevenBlock! L 3235 24 1 2 48 8 vL12_56

private theorem pL12_48 :
    Dense.pack ((L.drop 48).take 8) 3235 24 1 2 vL12_56 = vL12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_48 : Dense.pack (L.drop 48) 3235 24 1 2 0 = vL12_48 :=
  Dense.suffix (start := 48) (count := 8) qL12_56 pL12_48

private noncomputable def vL12_40 : Nat :=
  sevenBlock! L 3235 24 1 2 40 8 vL12_48

private theorem pL12_40 :
    Dense.pack ((L.drop 40).take 8) 3235 24 1 2 vL12_48 = vL12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_40 : Dense.pack (L.drop 40) 3235 24 1 2 0 = vL12_40 :=
  Dense.suffix (start := 40) (count := 8) qL12_48 pL12_40

private noncomputable def vL12_32 : Nat :=
  sevenBlock! L 3235 24 1 2 32 8 vL12_40

private theorem pL12_32 :
    Dense.pack ((L.drop 32).take 8) 3235 24 1 2 vL12_40 = vL12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_32 : Dense.pack (L.drop 32) 3235 24 1 2 0 = vL12_32 :=
  Dense.suffix (start := 32) (count := 8) qL12_40 pL12_32

private noncomputable def vL12_24 : Nat :=
  sevenBlock! L 3235 24 1 2 24 8 vL12_32

private theorem pL12_24 :
    Dense.pack ((L.drop 24).take 8) 3235 24 1 2 vL12_32 = vL12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_24 : Dense.pack (L.drop 24) 3235 24 1 2 0 = vL12_24 :=
  Dense.suffix (start := 24) (count := 8) qL12_32 pL12_24

private noncomputable def vL12_16 : Nat :=
  sevenBlock! L 3235 24 1 2 16 8 vL12_24

private theorem pL12_16 :
    Dense.pack ((L.drop 16).take 8) 3235 24 1 2 vL12_24 = vL12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_16 : Dense.pack (L.drop 16) 3235 24 1 2 0 = vL12_16 :=
  Dense.suffix (start := 16) (count := 8) qL12_24 pL12_16

private noncomputable def vL12_8 : Nat :=
  sevenBlock! L 3235 24 1 2 8 8 vL12_16

private theorem pL12_8 :
    Dense.pack ((L.drop 8).take 8) 3235 24 1 2 vL12_16 = vL12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_8 : Dense.pack (L.drop 8) 3235 24 1 2 0 = vL12_8 :=
  Dense.suffix (start := 8) (count := 8) qL12_16 pL12_8

private noncomputable def result12 : Nat :=
  sevenBlock! L 3235 24 1 2 0 8 vL12_8

private theorem pL12_0 :
    Dense.pack (L.take 8) 3235 24 1 2 vL12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_0 : Dense.pack L 3235 24 1 2 0 = result12 :=
  Dense.first (count := 8) qL12_8 pL12_0

private noncomputable def vR12_96 : Nat :=
  sevenBlock! R 3235 24 1 2 96 1 0

private theorem qR12_96 : Dense.pack (R.drop 96) 3235 24 1 2 0 = vR12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR12_88 : Nat :=
  sevenBlock! R 3235 24 1 2 88 8 vR12_96

private theorem pR12_88 :
    Dense.pack ((R.drop 88).take 8) 3235 24 1 2 vR12_96 = vR12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_88 : Dense.pack (R.drop 88) 3235 24 1 2 0 = vR12_88 :=
  Dense.suffix (start := 88) (count := 8) qR12_96 pR12_88

private noncomputable def vR12_80 : Nat :=
  sevenBlock! R 3235 24 1 2 80 8 vR12_88

private theorem pR12_80 :
    Dense.pack ((R.drop 80).take 8) 3235 24 1 2 vR12_88 = vR12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_80 : Dense.pack (R.drop 80) 3235 24 1 2 0 = vR12_80 :=
  Dense.suffix (start := 80) (count := 8) qR12_88 pR12_80

private noncomputable def vR12_72 : Nat :=
  sevenBlock! R 3235 24 1 2 72 8 vR12_80

private theorem pR12_72 :
    Dense.pack ((R.drop 72).take 8) 3235 24 1 2 vR12_80 = vR12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_72 : Dense.pack (R.drop 72) 3235 24 1 2 0 = vR12_72 :=
  Dense.suffix (start := 72) (count := 8) qR12_80 pR12_72

private noncomputable def vR12_64 : Nat :=
  sevenBlock! R 3235 24 1 2 64 8 vR12_72

private theorem pR12_64 :
    Dense.pack ((R.drop 64).take 8) 3235 24 1 2 vR12_72 = vR12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_64 : Dense.pack (R.drop 64) 3235 24 1 2 0 = vR12_64 :=
  Dense.suffix (start := 64) (count := 8) qR12_72 pR12_64

private noncomputable def vR12_56 : Nat :=
  sevenBlock! R 3235 24 1 2 56 8 vR12_64

private theorem pR12_56 :
    Dense.pack ((R.drop 56).take 8) 3235 24 1 2 vR12_64 = vR12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_56 : Dense.pack (R.drop 56) 3235 24 1 2 0 = vR12_56 :=
  Dense.suffix (start := 56) (count := 8) qR12_64 pR12_56

private noncomputable def vR12_48 : Nat :=
  sevenBlock! R 3235 24 1 2 48 8 vR12_56

private theorem pR12_48 :
    Dense.pack ((R.drop 48).take 8) 3235 24 1 2 vR12_56 = vR12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_48 : Dense.pack (R.drop 48) 3235 24 1 2 0 = vR12_48 :=
  Dense.suffix (start := 48) (count := 8) qR12_56 pR12_48

private noncomputable def vR12_40 : Nat :=
  sevenBlock! R 3235 24 1 2 40 8 vR12_48

private theorem pR12_40 :
    Dense.pack ((R.drop 40).take 8) 3235 24 1 2 vR12_48 = vR12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_40 : Dense.pack (R.drop 40) 3235 24 1 2 0 = vR12_40 :=
  Dense.suffix (start := 40) (count := 8) qR12_48 pR12_40

private noncomputable def vR12_32 : Nat :=
  sevenBlock! R 3235 24 1 2 32 8 vR12_40

private theorem pR12_32 :
    Dense.pack ((R.drop 32).take 8) 3235 24 1 2 vR12_40 = vR12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_32 : Dense.pack (R.drop 32) 3235 24 1 2 0 = vR12_32 :=
  Dense.suffix (start := 32) (count := 8) qR12_40 pR12_32

private noncomputable def vR12_24 : Nat :=
  sevenBlock! R 3235 24 1 2 24 8 vR12_32

private theorem pR12_24 :
    Dense.pack ((R.drop 24).take 8) 3235 24 1 2 vR12_32 = vR12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_24 : Dense.pack (R.drop 24) 3235 24 1 2 0 = vR12_24 :=
  Dense.suffix (start := 24) (count := 8) qR12_32 pR12_24

private noncomputable def vR12_16 : Nat :=
  sevenBlock! R 3235 24 1 2 16 8 vR12_24

private theorem pR12_16 :
    Dense.pack ((R.drop 16).take 8) 3235 24 1 2 vR12_24 = vR12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_16 : Dense.pack (R.drop 16) 3235 24 1 2 0 = vR12_16 :=
  Dense.suffix (start := 16) (count := 8) qR12_24 pR12_16

private noncomputable def vR12_8 : Nat :=
  sevenBlock! R 3235 24 1 2 8 8 vR12_16

private theorem pR12_8 :
    Dense.pack ((R.drop 8).take 8) 3235 24 1 2 vR12_16 = vR12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_8 : Dense.pack (R.drop 8) 3235 24 1 2 0 = vR12_8 :=
  Dense.suffix (start := 8) (count := 8) qR12_16 pR12_8

private theorem pR12_0 :
    Dense.pack (R.take 8) 3235 24 1 2 vR12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_0 : Dense.pack R 3235 24 1 2 0 = result12 :=
  Dense.first (count := 8) qR12_8 pR12_0

private theorem check12 : Dense.widePack L 3235 24 1 2 0 = Dense.widePack R 3235 24 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL12_0,qR12_0]

private theorem check13 : Dense.widePack L 3235 6 1 3 0 = Dense.widePack R 3235 6 1 3 0 := by
  decide +kernel

private noncomputable def vL14_96 : Nat :=
  sevenBlock! L 3235 20 1 4 96 1 0

private theorem qL14_96 : Dense.pack (L.drop 96) 3235 20 1 4 0 = vL14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL14_84 : Nat :=
  sevenBlock! L 3235 20 1 4 84 12 vL14_96

private theorem pL14_84 :
    Dense.pack ((L.drop 84).take 12) 3235 20 1 4 vL14_96 = vL14_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_84 : Dense.pack (L.drop 84) 3235 20 1 4 0 = vL14_84 :=
  Dense.suffix (start := 84) (count := 12) qL14_96 pL14_84

private noncomputable def vL14_72 : Nat :=
  sevenBlock! L 3235 20 1 4 72 12 vL14_84

private theorem pL14_72 :
    Dense.pack ((L.drop 72).take 12) 3235 20 1 4 vL14_84 = vL14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_72 : Dense.pack (L.drop 72) 3235 20 1 4 0 = vL14_72 :=
  Dense.suffix (start := 72) (count := 12) qL14_84 pL14_72

private noncomputable def vL14_60 : Nat :=
  sevenBlock! L 3235 20 1 4 60 12 vL14_72

private theorem pL14_60 :
    Dense.pack ((L.drop 60).take 12) 3235 20 1 4 vL14_72 = vL14_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_60 : Dense.pack (L.drop 60) 3235 20 1 4 0 = vL14_60 :=
  Dense.suffix (start := 60) (count := 12) qL14_72 pL14_60

private noncomputable def vL14_48 : Nat :=
  sevenBlock! L 3235 20 1 4 48 12 vL14_60

private theorem pL14_48 :
    Dense.pack ((L.drop 48).take 12) 3235 20 1 4 vL14_60 = vL14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_48 : Dense.pack (L.drop 48) 3235 20 1 4 0 = vL14_48 :=
  Dense.suffix (start := 48) (count := 12) qL14_60 pL14_48

private noncomputable def vL14_36 : Nat :=
  sevenBlock! L 3235 20 1 4 36 12 vL14_48

private theorem pL14_36 :
    Dense.pack ((L.drop 36).take 12) 3235 20 1 4 vL14_48 = vL14_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_36 : Dense.pack (L.drop 36) 3235 20 1 4 0 = vL14_36 :=
  Dense.suffix (start := 36) (count := 12) qL14_48 pL14_36

private noncomputable def vL14_24 : Nat :=
  sevenBlock! L 3235 20 1 4 24 12 vL14_36

private theorem pL14_24 :
    Dense.pack ((L.drop 24).take 12) 3235 20 1 4 vL14_36 = vL14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_24 : Dense.pack (L.drop 24) 3235 20 1 4 0 = vL14_24 :=
  Dense.suffix (start := 24) (count := 12) qL14_36 pL14_24

private noncomputable def vL14_12 : Nat :=
  sevenBlock! L 3235 20 1 4 12 12 vL14_24

private theorem pL14_12 :
    Dense.pack ((L.drop 12).take 12) 3235 20 1 4 vL14_24 = vL14_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_12 : Dense.pack (L.drop 12) 3235 20 1 4 0 = vL14_12 :=
  Dense.suffix (start := 12) (count := 12) qL14_24 pL14_12

private noncomputable def result14 : Nat :=
  sevenBlock! L 3235 20 1 4 0 12 vL14_12

private theorem pL14_0 :
    Dense.pack (L.take 12) 3235 20 1 4 vL14_12 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_0 : Dense.pack L 3235 20 1 4 0 = result14 :=
  Dense.first (count := 12) qL14_12 pL14_0

private noncomputable def vR14_96 : Nat :=
  sevenBlock! R 3235 20 1 4 96 1 0

private theorem qR14_96 : Dense.pack (R.drop 96) 3235 20 1 4 0 = vR14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR14_84 : Nat :=
  sevenBlock! R 3235 20 1 4 84 12 vR14_96

private theorem pR14_84 :
    Dense.pack ((R.drop 84).take 12) 3235 20 1 4 vR14_96 = vR14_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_84 : Dense.pack (R.drop 84) 3235 20 1 4 0 = vR14_84 :=
  Dense.suffix (start := 84) (count := 12) qR14_96 pR14_84

private noncomputable def vR14_72 : Nat :=
  sevenBlock! R 3235 20 1 4 72 12 vR14_84

private theorem pR14_72 :
    Dense.pack ((R.drop 72).take 12) 3235 20 1 4 vR14_84 = vR14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_72 : Dense.pack (R.drop 72) 3235 20 1 4 0 = vR14_72 :=
  Dense.suffix (start := 72) (count := 12) qR14_84 pR14_72

private noncomputable def vR14_60 : Nat :=
  sevenBlock! R 3235 20 1 4 60 12 vR14_72

private theorem pR14_60 :
    Dense.pack ((R.drop 60).take 12) 3235 20 1 4 vR14_72 = vR14_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_60 : Dense.pack (R.drop 60) 3235 20 1 4 0 = vR14_60 :=
  Dense.suffix (start := 60) (count := 12) qR14_72 pR14_60

private noncomputable def vR14_48 : Nat :=
  sevenBlock! R 3235 20 1 4 48 12 vR14_60

private theorem pR14_48 :
    Dense.pack ((R.drop 48).take 12) 3235 20 1 4 vR14_60 = vR14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_48 : Dense.pack (R.drop 48) 3235 20 1 4 0 = vR14_48 :=
  Dense.suffix (start := 48) (count := 12) qR14_60 pR14_48

private noncomputable def vR14_36 : Nat :=
  sevenBlock! R 3235 20 1 4 36 12 vR14_48

private theorem pR14_36 :
    Dense.pack ((R.drop 36).take 12) 3235 20 1 4 vR14_48 = vR14_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_36 : Dense.pack (R.drop 36) 3235 20 1 4 0 = vR14_36 :=
  Dense.suffix (start := 36) (count := 12) qR14_48 pR14_36

private noncomputable def vR14_24 : Nat :=
  sevenBlock! R 3235 20 1 4 24 12 vR14_36

private theorem pR14_24 :
    Dense.pack ((R.drop 24).take 12) 3235 20 1 4 vR14_36 = vR14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_24 : Dense.pack (R.drop 24) 3235 20 1 4 0 = vR14_24 :=
  Dense.suffix (start := 24) (count := 12) qR14_36 pR14_24

private noncomputable def vR14_12 : Nat :=
  sevenBlock! R 3235 20 1 4 12 12 vR14_24

private theorem pR14_12 :
    Dense.pack ((R.drop 12).take 12) 3235 20 1 4 vR14_24 = vR14_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_12 : Dense.pack (R.drop 12) 3235 20 1 4 0 = vR14_12 :=
  Dense.suffix (start := 12) (count := 12) qR14_24 pR14_12

private theorem pR14_0 :
    Dense.pack (R.take 12) 3235 20 1 4 vR14_12 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_0 : Dense.pack R 3235 20 1 4 0 = result14 :=
  Dense.first (count := 12) qR14_12 pR14_0

private theorem check14 : Dense.widePack L 3235 20 1 4 0 = Dense.widePack R 3235 20 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL14_0,qR14_0]

private theorem check15 : Dense.widePack L 3235 12 1 5 0 = Dense.widePack R 3235 12 1 5 0 := by
  decide +kernel

private theorem check16 : Dense.widePack L 3235 5 1 6 0 = Dense.widePack R 3235 5 1 6 0 := by
  decide +kernel

theorem rowA1 : Signed.testRow L R 3235 m axis 1 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 7 := ht
  interval_cases t
  · exact Or.inr check10
  · exact Or.inr check11
  · exact Or.inr check12
  · exact Or.inr check13
  · exact Or.inr check14
  · exact Or.inr check15
  · exact Or.inr check16

end Erdos699.Peaks.Eight.FlatSeven.P96
