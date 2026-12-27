module

public import Erdos699.EightEarlyFlatSevenPoly96AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinates 5 through 7 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatSeven.P96
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check50 : Dense.widePack L 3235 9 5 0 0 = Dense.widePack R 3235 9 5 0 0 := by
  decide +kernel

private theorem check51 : Dense.widePack L 3235 12 5 1 0 = Dense.widePack R 3235 12 5 1 0 := by
  decide +kernel

private noncomputable def vL52_96 : Nat :=
  sevenBlock! L 3235 15 5 2 96 1 0

private theorem qL52_96 : Dense.pack (L.drop 96) 3235 15 5 2 0 = vL52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL52_84 : Nat :=
  sevenBlock! L 3235 15 5 2 84 12 vL52_96

private theorem pL52_84 :
    Dense.pack ((L.drop 84).take 12) 3235 15 5 2 vL52_96 = vL52_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_84 : Dense.pack (L.drop 84) 3235 15 5 2 0 = vL52_84 :=
  Dense.suffix (start := 84) (count := 12) qL52_96 pL52_84

private noncomputable def vL52_72 : Nat :=
  sevenBlock! L 3235 15 5 2 72 12 vL52_84

private theorem pL52_72 :
    Dense.pack ((L.drop 72).take 12) 3235 15 5 2 vL52_84 = vL52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_72 : Dense.pack (L.drop 72) 3235 15 5 2 0 = vL52_72 :=
  Dense.suffix (start := 72) (count := 12) qL52_84 pL52_72

private noncomputable def vL52_60 : Nat :=
  sevenBlock! L 3235 15 5 2 60 12 vL52_72

private theorem pL52_60 :
    Dense.pack ((L.drop 60).take 12) 3235 15 5 2 vL52_72 = vL52_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_60 : Dense.pack (L.drop 60) 3235 15 5 2 0 = vL52_60 :=
  Dense.suffix (start := 60) (count := 12) qL52_72 pL52_60

private noncomputable def vL52_48 : Nat :=
  sevenBlock! L 3235 15 5 2 48 12 vL52_60

private theorem pL52_48 :
    Dense.pack ((L.drop 48).take 12) 3235 15 5 2 vL52_60 = vL52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_48 : Dense.pack (L.drop 48) 3235 15 5 2 0 = vL52_48 :=
  Dense.suffix (start := 48) (count := 12) qL52_60 pL52_48

private noncomputable def vL52_36 : Nat :=
  sevenBlock! L 3235 15 5 2 36 12 vL52_48

private theorem pL52_36 :
    Dense.pack ((L.drop 36).take 12) 3235 15 5 2 vL52_48 = vL52_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_36 : Dense.pack (L.drop 36) 3235 15 5 2 0 = vL52_36 :=
  Dense.suffix (start := 36) (count := 12) qL52_48 pL52_36

private noncomputable def vL52_24 : Nat :=
  sevenBlock! L 3235 15 5 2 24 12 vL52_36

private theorem pL52_24 :
    Dense.pack ((L.drop 24).take 12) 3235 15 5 2 vL52_36 = vL52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_24 : Dense.pack (L.drop 24) 3235 15 5 2 0 = vL52_24 :=
  Dense.suffix (start := 24) (count := 12) qL52_36 pL52_24

private noncomputable def vL52_12 : Nat :=
  sevenBlock! L 3235 15 5 2 12 12 vL52_24

private theorem pL52_12 :
    Dense.pack ((L.drop 12).take 12) 3235 15 5 2 vL52_24 = vL52_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_12 : Dense.pack (L.drop 12) 3235 15 5 2 0 = vL52_12 :=
  Dense.suffix (start := 12) (count := 12) qL52_24 pL52_12

private noncomputable def result52 : Nat :=
  sevenBlock! L 3235 15 5 2 0 12 vL52_12

private theorem pL52_0 :
    Dense.pack (L.take 12) 3235 15 5 2 vL52_12 = result52 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_0 : Dense.pack L 3235 15 5 2 0 = result52 :=
  Dense.first (count := 12) qL52_12 pL52_0

private noncomputable def vR52_96 : Nat :=
  sevenBlock! R 3235 15 5 2 96 1 0

private theorem qR52_96 : Dense.pack (R.drop 96) 3235 15 5 2 0 = vR52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR52_84 : Nat :=
  sevenBlock! R 3235 15 5 2 84 12 vR52_96

private theorem pR52_84 :
    Dense.pack ((R.drop 84).take 12) 3235 15 5 2 vR52_96 = vR52_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_84 : Dense.pack (R.drop 84) 3235 15 5 2 0 = vR52_84 :=
  Dense.suffix (start := 84) (count := 12) qR52_96 pR52_84

private noncomputable def vR52_72 : Nat :=
  sevenBlock! R 3235 15 5 2 72 12 vR52_84

private theorem pR52_72 :
    Dense.pack ((R.drop 72).take 12) 3235 15 5 2 vR52_84 = vR52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_72 : Dense.pack (R.drop 72) 3235 15 5 2 0 = vR52_72 :=
  Dense.suffix (start := 72) (count := 12) qR52_84 pR52_72

private noncomputable def vR52_60 : Nat :=
  sevenBlock! R 3235 15 5 2 60 12 vR52_72

private theorem pR52_60 :
    Dense.pack ((R.drop 60).take 12) 3235 15 5 2 vR52_72 = vR52_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_60 : Dense.pack (R.drop 60) 3235 15 5 2 0 = vR52_60 :=
  Dense.suffix (start := 60) (count := 12) qR52_72 pR52_60

private noncomputable def vR52_48 : Nat :=
  sevenBlock! R 3235 15 5 2 48 12 vR52_60

private theorem pR52_48 :
    Dense.pack ((R.drop 48).take 12) 3235 15 5 2 vR52_60 = vR52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_48 : Dense.pack (R.drop 48) 3235 15 5 2 0 = vR52_48 :=
  Dense.suffix (start := 48) (count := 12) qR52_60 pR52_48

private noncomputable def vR52_36 : Nat :=
  sevenBlock! R 3235 15 5 2 36 12 vR52_48

private theorem pR52_36 :
    Dense.pack ((R.drop 36).take 12) 3235 15 5 2 vR52_48 = vR52_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_36 : Dense.pack (R.drop 36) 3235 15 5 2 0 = vR52_36 :=
  Dense.suffix (start := 36) (count := 12) qR52_48 pR52_36

private noncomputable def vR52_24 : Nat :=
  sevenBlock! R 3235 15 5 2 24 12 vR52_36

private theorem pR52_24 :
    Dense.pack ((R.drop 24).take 12) 3235 15 5 2 vR52_36 = vR52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_24 : Dense.pack (R.drop 24) 3235 15 5 2 0 = vR52_24 :=
  Dense.suffix (start := 24) (count := 12) qR52_36 pR52_24

private noncomputable def vR52_12 : Nat :=
  sevenBlock! R 3235 15 5 2 12 12 vR52_24

private theorem pR52_12 :
    Dense.pack ((R.drop 12).take 12) 3235 15 5 2 vR52_24 = vR52_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_12 : Dense.pack (R.drop 12) 3235 15 5 2 0 = vR52_12 :=
  Dense.suffix (start := 12) (count := 12) qR52_24 pR52_12

private theorem pR52_0 :
    Dense.pack (R.take 12) 3235 15 5 2 vR52_12 = result52 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_0 : Dense.pack R 3235 15 5 2 0 = result52 :=
  Dense.first (count := 12) qR52_12 pR52_0

private theorem check52 : Dense.widePack L 3235 15 5 2 0 = Dense.widePack R 3235 15 5 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL52_0,qR52_0]

theorem rowA5 : Signed.testRow L R 3235 m axis 5 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 3 := ht
  interval_cases t
  · exact Or.inr check50
  · exact Or.inr check51
  · exact Or.inr check52

private theorem check60 : Dense.widePack L 3235 1 6 0 0 = Dense.widePack R 3235 1 6 0 0 := by
  decide +kernel

private theorem check61 : Dense.widePack L 3235 5 6 1 0 = Dense.widePack R 3235 5 6 1 0 := by
  decide +kernel

theorem rowA6 : Signed.testRow L R 3235 m axis 6 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 2 := ht
  interval_cases t
  · exact Or.inr check60
  · exact Or.inr check61

theorem rowA7 : Signed.testRow L R 3235 m axis 7 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 1 := ht
  interval_cases t
  · exact Or.inl (by decide)

end Erdos699.Peaks.Eight.FlatSeven.P96
