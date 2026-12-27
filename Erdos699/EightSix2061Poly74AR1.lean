module

public import Erdos699.EightSix2061Poly74AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check10 : Dense.widePack L 794 11 1 0 0 = Dense.widePack R 794 11 1 0 0 := by
  decide +kernel

private theorem check11 : Dense.widePack L 794 7 1 1 0 = Dense.widePack R 794 7 1 1 0 := by
  decide +kernel

private noncomputable def vL12_72 : Nat :=
  sevenBlock! L 794 17 1 2 72 3 0

private theorem qL12_72 : Dense.pack (L.drop 72) 794 17 1 2 0 = vL12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL12_60 : Nat :=
  sevenBlock! L 794 17 1 2 60 12 vL12_72

private theorem pL12_60 :
    Dense.pack ((L.drop 60).take 12) 794 17 1 2 vL12_72 = vL12_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_60 : Dense.pack (L.drop 60) 794 17 1 2 0 = vL12_60 :=
  Dense.suffix (start := 60) (count := 12) qL12_72 pL12_60

private noncomputable def vL12_48 : Nat :=
  sevenBlock! L 794 17 1 2 48 12 vL12_60

private theorem pL12_48 :
    Dense.pack ((L.drop 48).take 12) 794 17 1 2 vL12_60 = vL12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_48 : Dense.pack (L.drop 48) 794 17 1 2 0 = vL12_48 :=
  Dense.suffix (start := 48) (count := 12) qL12_60 pL12_48

private noncomputable def vL12_36 : Nat :=
  sevenBlock! L 794 17 1 2 36 12 vL12_48

private theorem pL12_36 :
    Dense.pack ((L.drop 36).take 12) 794 17 1 2 vL12_48 = vL12_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_36 : Dense.pack (L.drop 36) 794 17 1 2 0 = vL12_36 :=
  Dense.suffix (start := 36) (count := 12) qL12_48 pL12_36

private noncomputable def vL12_24 : Nat :=
  sevenBlock! L 794 17 1 2 24 12 vL12_36

private theorem pL12_24 :
    Dense.pack ((L.drop 24).take 12) 794 17 1 2 vL12_36 = vL12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_24 : Dense.pack (L.drop 24) 794 17 1 2 0 = vL12_24 :=
  Dense.suffix (start := 24) (count := 12) qL12_36 pL12_24

private noncomputable def vL12_12 : Nat :=
  sevenBlock! L 794 17 1 2 12 12 vL12_24

private theorem pL12_12 :
    Dense.pack ((L.drop 12).take 12) 794 17 1 2 vL12_24 = vL12_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_12 : Dense.pack (L.drop 12) 794 17 1 2 0 = vL12_12 :=
  Dense.suffix (start := 12) (count := 12) qL12_24 pL12_12

private noncomputable def result12 : Nat :=
  sevenBlock! L 794 17 1 2 0 12 vL12_12

private theorem pL12_0 :
    Dense.pack (L.take 12) 794 17 1 2 vL12_12 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_0 : Dense.pack L 794 17 1 2 0 = result12 :=
  Dense.first (count := 12) qL12_12 pL12_0

private noncomputable def vR12_72 : Nat :=
  sevenBlock! R 794 17 1 2 72 3 0

private theorem qR12_72 : Dense.pack (R.drop 72) 794 17 1 2 0 = vR12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR12_60 : Nat :=
  sevenBlock! R 794 17 1 2 60 12 vR12_72

private theorem pR12_60 :
    Dense.pack ((R.drop 60).take 12) 794 17 1 2 vR12_72 = vR12_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_60 : Dense.pack (R.drop 60) 794 17 1 2 0 = vR12_60 :=
  Dense.suffix (start := 60) (count := 12) qR12_72 pR12_60

private noncomputable def vR12_48 : Nat :=
  sevenBlock! R 794 17 1 2 48 12 vR12_60

private theorem pR12_48 :
    Dense.pack ((R.drop 48).take 12) 794 17 1 2 vR12_60 = vR12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_48 : Dense.pack (R.drop 48) 794 17 1 2 0 = vR12_48 :=
  Dense.suffix (start := 48) (count := 12) qR12_60 pR12_48

private noncomputable def vR12_36 : Nat :=
  sevenBlock! R 794 17 1 2 36 12 vR12_48

private theorem pR12_36 :
    Dense.pack ((R.drop 36).take 12) 794 17 1 2 vR12_48 = vR12_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_36 : Dense.pack (R.drop 36) 794 17 1 2 0 = vR12_36 :=
  Dense.suffix (start := 36) (count := 12) qR12_48 pR12_36

private noncomputable def vR12_24 : Nat :=
  sevenBlock! R 794 17 1 2 24 12 vR12_36

private theorem pR12_24 :
    Dense.pack ((R.drop 24).take 12) 794 17 1 2 vR12_36 = vR12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_24 : Dense.pack (R.drop 24) 794 17 1 2 0 = vR12_24 :=
  Dense.suffix (start := 24) (count := 12) qR12_36 pR12_24

private noncomputable def vR12_12 : Nat :=
  sevenBlock! R 794 17 1 2 12 12 vR12_24

private theorem pR12_12 :
    Dense.pack ((R.drop 12).take 12) 794 17 1 2 vR12_24 = vR12_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_12 : Dense.pack (R.drop 12) 794 17 1 2 0 = vR12_12 :=
  Dense.suffix (start := 12) (count := 12) qR12_24 pR12_12

private theorem pR12_0 :
    Dense.pack (R.take 12) 794 17 1 2 vR12_12 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_0 : Dense.pack R 794 17 1 2 0 = result12 :=
  Dense.first (count := 12) qR12_12 pR12_0

private theorem check12 : Dense.widePack L 794 17 1 2 0 = Dense.widePack R 794 17 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL12_0,qR12_0]

private theorem check13 : Dense.widePack L 794 12 1 3 0 = Dense.widePack R 794 12 1 3 0 := by
  decide +kernel

private noncomputable def vL14_72 : Nat :=
  sevenBlock! L 794 16 1 4 72 3 0

private theorem qL14_72 : Dense.pack (L.drop 72) 794 16 1 4 0 = vL14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL14_60 : Nat :=
  sevenBlock! L 794 16 1 4 60 12 vL14_72

private theorem pL14_60 :
    Dense.pack ((L.drop 60).take 12) 794 16 1 4 vL14_72 = vL14_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_60 : Dense.pack (L.drop 60) 794 16 1 4 0 = vL14_60 :=
  Dense.suffix (start := 60) (count := 12) qL14_72 pL14_60

private noncomputable def vL14_48 : Nat :=
  sevenBlock! L 794 16 1 4 48 12 vL14_60

private theorem pL14_48 :
    Dense.pack ((L.drop 48).take 12) 794 16 1 4 vL14_60 = vL14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_48 : Dense.pack (L.drop 48) 794 16 1 4 0 = vL14_48 :=
  Dense.suffix (start := 48) (count := 12) qL14_60 pL14_48

private noncomputable def vL14_36 : Nat :=
  sevenBlock! L 794 16 1 4 36 12 vL14_48

private theorem pL14_36 :
    Dense.pack ((L.drop 36).take 12) 794 16 1 4 vL14_48 = vL14_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_36 : Dense.pack (L.drop 36) 794 16 1 4 0 = vL14_36 :=
  Dense.suffix (start := 36) (count := 12) qL14_48 pL14_36

private noncomputable def vL14_24 : Nat :=
  sevenBlock! L 794 16 1 4 24 12 vL14_36

private theorem pL14_24 :
    Dense.pack ((L.drop 24).take 12) 794 16 1 4 vL14_36 = vL14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_24 : Dense.pack (L.drop 24) 794 16 1 4 0 = vL14_24 :=
  Dense.suffix (start := 24) (count := 12) qL14_36 pL14_24

private noncomputable def vL14_12 : Nat :=
  sevenBlock! L 794 16 1 4 12 12 vL14_24

private theorem pL14_12 :
    Dense.pack ((L.drop 12).take 12) 794 16 1 4 vL14_24 = vL14_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_12 : Dense.pack (L.drop 12) 794 16 1 4 0 = vL14_12 :=
  Dense.suffix (start := 12) (count := 12) qL14_24 pL14_12

private noncomputable def result14 : Nat :=
  sevenBlock! L 794 16 1 4 0 12 vL14_12

private theorem pL14_0 :
    Dense.pack (L.take 12) 794 16 1 4 vL14_12 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_0 : Dense.pack L 794 16 1 4 0 = result14 :=
  Dense.first (count := 12) qL14_12 pL14_0

private noncomputable def vR14_72 : Nat :=
  sevenBlock! R 794 16 1 4 72 3 0

private theorem qR14_72 : Dense.pack (R.drop 72) 794 16 1 4 0 = vR14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR14_60 : Nat :=
  sevenBlock! R 794 16 1 4 60 12 vR14_72

private theorem pR14_60 :
    Dense.pack ((R.drop 60).take 12) 794 16 1 4 vR14_72 = vR14_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_60 : Dense.pack (R.drop 60) 794 16 1 4 0 = vR14_60 :=
  Dense.suffix (start := 60) (count := 12) qR14_72 pR14_60

private noncomputable def vR14_48 : Nat :=
  sevenBlock! R 794 16 1 4 48 12 vR14_60

private theorem pR14_48 :
    Dense.pack ((R.drop 48).take 12) 794 16 1 4 vR14_60 = vR14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_48 : Dense.pack (R.drop 48) 794 16 1 4 0 = vR14_48 :=
  Dense.suffix (start := 48) (count := 12) qR14_60 pR14_48

private noncomputable def vR14_36 : Nat :=
  sevenBlock! R 794 16 1 4 36 12 vR14_48

private theorem pR14_36 :
    Dense.pack ((R.drop 36).take 12) 794 16 1 4 vR14_48 = vR14_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_36 : Dense.pack (R.drop 36) 794 16 1 4 0 = vR14_36 :=
  Dense.suffix (start := 36) (count := 12) qR14_48 pR14_36

private noncomputable def vR14_24 : Nat :=
  sevenBlock! R 794 16 1 4 24 12 vR14_36

private theorem pR14_24 :
    Dense.pack ((R.drop 24).take 12) 794 16 1 4 vR14_36 = vR14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_24 : Dense.pack (R.drop 24) 794 16 1 4 0 = vR14_24 :=
  Dense.suffix (start := 24) (count := 12) qR14_36 pR14_24

private noncomputable def vR14_12 : Nat :=
  sevenBlock! R 794 16 1 4 12 12 vR14_24

private theorem pR14_12 :
    Dense.pack ((R.drop 12).take 12) 794 16 1 4 vR14_24 = vR14_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_12 : Dense.pack (R.drop 12) 794 16 1 4 0 = vR14_12 :=
  Dense.suffix (start := 12) (count := 12) qR14_24 pR14_12

private theorem pR14_0 :
    Dense.pack (R.take 12) 794 16 1 4 vR14_12 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_0 : Dense.pack R 794 16 1 4 0 = result14 :=
  Dense.first (count := 12) qR14_12 pR14_0

private theorem check14 : Dense.widePack L 794 16 1 4 0 = Dense.widePack R 794 16 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL14_0,qR14_0]

private theorem check15 : Dense.widePack L 794 2 1 5 0 = Dense.widePack R 794 2 1 5 0 := by
  decide +kernel

private theorem check16 : Dense.widePack L 794 3 1 6 0 = Dense.widePack R 794 3 1 6 0 := by
  decide +kernel

theorem rowA1 : Signed.testRow L R 794 m axis 1 = true := by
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

end Erdos699.Peaks.Eight.Six2061.P74
