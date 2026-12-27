module

public import Erdos699.EightSix2061Poly74AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check20 : Dense.widePack L 794 8 2 0 0 = Dense.widePack R 794 8 2 0 0 := by
  decide +kernel

private noncomputable def vL21_72 : Nat :=
  sevenBlock! L 794 17 2 1 72 3 0

private theorem qL21_72 : Dense.pack (L.drop 72) 794 17 2 1 0 = vL21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL21_60 : Nat :=
  sevenBlock! L 794 17 2 1 60 12 vL21_72

private theorem pL21_60 :
    Dense.pack ((L.drop 60).take 12) 794 17 2 1 vL21_72 = vL21_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_60 : Dense.pack (L.drop 60) 794 17 2 1 0 = vL21_60 :=
  Dense.suffix (start := 60) (count := 12) qL21_72 pL21_60

private noncomputable def vL21_48 : Nat :=
  sevenBlock! L 794 17 2 1 48 12 vL21_60

private theorem pL21_48 :
    Dense.pack ((L.drop 48).take 12) 794 17 2 1 vL21_60 = vL21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_48 : Dense.pack (L.drop 48) 794 17 2 1 0 = vL21_48 :=
  Dense.suffix (start := 48) (count := 12) qL21_60 pL21_48

private noncomputable def vL21_36 : Nat :=
  sevenBlock! L 794 17 2 1 36 12 vL21_48

private theorem pL21_36 :
    Dense.pack ((L.drop 36).take 12) 794 17 2 1 vL21_48 = vL21_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_36 : Dense.pack (L.drop 36) 794 17 2 1 0 = vL21_36 :=
  Dense.suffix (start := 36) (count := 12) qL21_48 pL21_36

private noncomputable def vL21_24 : Nat :=
  sevenBlock! L 794 17 2 1 24 12 vL21_36

private theorem pL21_24 :
    Dense.pack ((L.drop 24).take 12) 794 17 2 1 vL21_36 = vL21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_24 : Dense.pack (L.drop 24) 794 17 2 1 0 = vL21_24 :=
  Dense.suffix (start := 24) (count := 12) qL21_36 pL21_24

private noncomputable def vL21_12 : Nat :=
  sevenBlock! L 794 17 2 1 12 12 vL21_24

private theorem pL21_12 :
    Dense.pack ((L.drop 12).take 12) 794 17 2 1 vL21_24 = vL21_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_12 : Dense.pack (L.drop 12) 794 17 2 1 0 = vL21_12 :=
  Dense.suffix (start := 12) (count := 12) qL21_24 pL21_12

private noncomputable def result21 : Nat :=
  sevenBlock! L 794 17 2 1 0 12 vL21_12

private theorem pL21_0 :
    Dense.pack (L.take 12) 794 17 2 1 vL21_12 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_0 : Dense.pack L 794 17 2 1 0 = result21 :=
  Dense.first (count := 12) qL21_12 pL21_0

private noncomputable def vR21_72 : Nat :=
  sevenBlock! R 794 17 2 1 72 3 0

private theorem qR21_72 : Dense.pack (R.drop 72) 794 17 2 1 0 = vR21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR21_60 : Nat :=
  sevenBlock! R 794 17 2 1 60 12 vR21_72

private theorem pR21_60 :
    Dense.pack ((R.drop 60).take 12) 794 17 2 1 vR21_72 = vR21_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_60 : Dense.pack (R.drop 60) 794 17 2 1 0 = vR21_60 :=
  Dense.suffix (start := 60) (count := 12) qR21_72 pR21_60

private noncomputable def vR21_48 : Nat :=
  sevenBlock! R 794 17 2 1 48 12 vR21_60

private theorem pR21_48 :
    Dense.pack ((R.drop 48).take 12) 794 17 2 1 vR21_60 = vR21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_48 : Dense.pack (R.drop 48) 794 17 2 1 0 = vR21_48 :=
  Dense.suffix (start := 48) (count := 12) qR21_60 pR21_48

private noncomputable def vR21_36 : Nat :=
  sevenBlock! R 794 17 2 1 36 12 vR21_48

private theorem pR21_36 :
    Dense.pack ((R.drop 36).take 12) 794 17 2 1 vR21_48 = vR21_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_36 : Dense.pack (R.drop 36) 794 17 2 1 0 = vR21_36 :=
  Dense.suffix (start := 36) (count := 12) qR21_48 pR21_36

private noncomputable def vR21_24 : Nat :=
  sevenBlock! R 794 17 2 1 24 12 vR21_36

private theorem pR21_24 :
    Dense.pack ((R.drop 24).take 12) 794 17 2 1 vR21_36 = vR21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_24 : Dense.pack (R.drop 24) 794 17 2 1 0 = vR21_24 :=
  Dense.suffix (start := 24) (count := 12) qR21_36 pR21_24

private noncomputable def vR21_12 : Nat :=
  sevenBlock! R 794 17 2 1 12 12 vR21_24

private theorem pR21_12 :
    Dense.pack ((R.drop 12).take 12) 794 17 2 1 vR21_24 = vR21_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_12 : Dense.pack (R.drop 12) 794 17 2 1 0 = vR21_12 :=
  Dense.suffix (start := 12) (count := 12) qR21_24 pR21_12

private theorem pR21_0 :
    Dense.pack (R.take 12) 794 17 2 1 vR21_12 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_0 : Dense.pack R 794 17 2 1 0 = result21 :=
  Dense.first (count := 12) qR21_12 pR21_0

private theorem check21 : Dense.widePack L 794 17 2 1 0 = Dense.widePack R 794 17 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL21_0,qR21_0]

private theorem check22 : Dense.widePack L 794 11 2 2 0 = Dense.widePack R 794 11 2 2 0 := by
  decide +kernel

private theorem check23 : Dense.widePack L 794 12 2 3 0 = Dense.widePack R 794 12 2 3 0 := by
  decide +kernel

private theorem check24 : Dense.widePack L 794 11 2 4 0 = Dense.widePack R 794 11 2 4 0 := by
  decide +kernel

private theorem check25 : Dense.widePack L 794 12 2 5 0 = Dense.widePack R 794 12 2 5 0 := by
  decide +kernel

theorem rowA2 : Signed.testRow L R 794 m axis 2 = true := by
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

end Erdos699.Peaks.Eight.Six2061.P74
