module

public import Erdos699.EightSix2061Poly74AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 0 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check00 : Dense.widePack L 794 11 0 0 0 = Dense.widePack R 794 11 0 0 0 := by
  decide +kernel

private theorem check01 : Dense.widePack L 794 11 0 1 0 = Dense.widePack R 794 11 0 1 0 := by
  decide +kernel

private theorem check02 : Dense.widePack L 794 8 0 2 0 = Dense.widePack R 794 8 0 2 0 := by
  decide +kernel

private noncomputable def vL03_72 : Nat :=
  sevenBlock! L 794 19 0 3 72 3 0

private theorem qL03_72 : Dense.pack (L.drop 72) 794 19 0 3 0 = vL03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL03_60 : Nat :=
  sevenBlock! L 794 19 0 3 60 12 vL03_72

private theorem pL03_60 :
    Dense.pack ((L.drop 60).take 12) 794 19 0 3 vL03_72 = vL03_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_60 : Dense.pack (L.drop 60) 794 19 0 3 0 = vL03_60 :=
  Dense.suffix (start := 60) (count := 12) qL03_72 pL03_60

private noncomputable def vL03_48 : Nat :=
  sevenBlock! L 794 19 0 3 48 12 vL03_60

private theorem pL03_48 :
    Dense.pack ((L.drop 48).take 12) 794 19 0 3 vL03_60 = vL03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_48 : Dense.pack (L.drop 48) 794 19 0 3 0 = vL03_48 :=
  Dense.suffix (start := 48) (count := 12) qL03_60 pL03_48

private noncomputable def vL03_36 : Nat :=
  sevenBlock! L 794 19 0 3 36 12 vL03_48

private theorem pL03_36 :
    Dense.pack ((L.drop 36).take 12) 794 19 0 3 vL03_48 = vL03_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_36 : Dense.pack (L.drop 36) 794 19 0 3 0 = vL03_36 :=
  Dense.suffix (start := 36) (count := 12) qL03_48 pL03_36

private noncomputable def vL03_24 : Nat :=
  sevenBlock! L 794 19 0 3 24 12 vL03_36

private theorem pL03_24 :
    Dense.pack ((L.drop 24).take 12) 794 19 0 3 vL03_36 = vL03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_24 : Dense.pack (L.drop 24) 794 19 0 3 0 = vL03_24 :=
  Dense.suffix (start := 24) (count := 12) qL03_36 pL03_24

private noncomputable def vL03_12 : Nat :=
  sevenBlock! L 794 19 0 3 12 12 vL03_24

private theorem pL03_12 :
    Dense.pack ((L.drop 12).take 12) 794 19 0 3 vL03_24 = vL03_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_12 : Dense.pack (L.drop 12) 794 19 0 3 0 = vL03_12 :=
  Dense.suffix (start := 12) (count := 12) qL03_24 pL03_12

private noncomputable def result03 : Nat :=
  sevenBlock! L 794 19 0 3 0 12 vL03_12

private theorem pL03_0 :
    Dense.pack (L.take 12) 794 19 0 3 vL03_12 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_0 : Dense.pack L 794 19 0 3 0 = result03 :=
  Dense.first (count := 12) qL03_12 pL03_0

private noncomputable def vR03_72 : Nat :=
  sevenBlock! R 794 19 0 3 72 3 0

private theorem qR03_72 : Dense.pack (R.drop 72) 794 19 0 3 0 = vR03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR03_60 : Nat :=
  sevenBlock! R 794 19 0 3 60 12 vR03_72

private theorem pR03_60 :
    Dense.pack ((R.drop 60).take 12) 794 19 0 3 vR03_72 = vR03_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_60 : Dense.pack (R.drop 60) 794 19 0 3 0 = vR03_60 :=
  Dense.suffix (start := 60) (count := 12) qR03_72 pR03_60

private noncomputable def vR03_48 : Nat :=
  sevenBlock! R 794 19 0 3 48 12 vR03_60

private theorem pR03_48 :
    Dense.pack ((R.drop 48).take 12) 794 19 0 3 vR03_60 = vR03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_48 : Dense.pack (R.drop 48) 794 19 0 3 0 = vR03_48 :=
  Dense.suffix (start := 48) (count := 12) qR03_60 pR03_48

private noncomputable def vR03_36 : Nat :=
  sevenBlock! R 794 19 0 3 36 12 vR03_48

private theorem pR03_36 :
    Dense.pack ((R.drop 36).take 12) 794 19 0 3 vR03_48 = vR03_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_36 : Dense.pack (R.drop 36) 794 19 0 3 0 = vR03_36 :=
  Dense.suffix (start := 36) (count := 12) qR03_48 pR03_36

private noncomputable def vR03_24 : Nat :=
  sevenBlock! R 794 19 0 3 24 12 vR03_36

private theorem pR03_24 :
    Dense.pack ((R.drop 24).take 12) 794 19 0 3 vR03_36 = vR03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_24 : Dense.pack (R.drop 24) 794 19 0 3 0 = vR03_24 :=
  Dense.suffix (start := 24) (count := 12) qR03_36 pR03_24

private noncomputable def vR03_12 : Nat :=
  sevenBlock! R 794 19 0 3 12 12 vR03_24

private theorem pR03_12 :
    Dense.pack ((R.drop 12).take 12) 794 19 0 3 vR03_24 = vR03_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_12 : Dense.pack (R.drop 12) 794 19 0 3 0 = vR03_12 :=
  Dense.suffix (start := 12) (count := 12) qR03_24 pR03_12

private theorem pR03_0 :
    Dense.pack (R.take 12) 794 19 0 3 vR03_12 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_0 : Dense.pack R 794 19 0 3 0 = result03 :=
  Dense.first (count := 12) qR03_12 pR03_0

private theorem check03 : Dense.widePack L 794 19 0 3 0 = Dense.widePack R 794 19 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL03_0,qR03_0]

private noncomputable def vL04_72 : Nat :=
  sevenBlock! L 794 17 0 4 72 3 0

private theorem qL04_72 : Dense.pack (L.drop 72) 794 17 0 4 0 = vL04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL04_60 : Nat :=
  sevenBlock! L 794 17 0 4 60 12 vL04_72

private theorem pL04_60 :
    Dense.pack ((L.drop 60).take 12) 794 17 0 4 vL04_72 = vL04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_60 : Dense.pack (L.drop 60) 794 17 0 4 0 = vL04_60 :=
  Dense.suffix (start := 60) (count := 12) qL04_72 pL04_60

private noncomputable def vL04_48 : Nat :=
  sevenBlock! L 794 17 0 4 48 12 vL04_60

private theorem pL04_48 :
    Dense.pack ((L.drop 48).take 12) 794 17 0 4 vL04_60 = vL04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_48 : Dense.pack (L.drop 48) 794 17 0 4 0 = vL04_48 :=
  Dense.suffix (start := 48) (count := 12) qL04_60 pL04_48

private noncomputable def vL04_36 : Nat :=
  sevenBlock! L 794 17 0 4 36 12 vL04_48

private theorem pL04_36 :
    Dense.pack ((L.drop 36).take 12) 794 17 0 4 vL04_48 = vL04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_36 : Dense.pack (L.drop 36) 794 17 0 4 0 = vL04_36 :=
  Dense.suffix (start := 36) (count := 12) qL04_48 pL04_36

private noncomputable def vL04_24 : Nat :=
  sevenBlock! L 794 17 0 4 24 12 vL04_36

private theorem pL04_24 :
    Dense.pack ((L.drop 24).take 12) 794 17 0 4 vL04_36 = vL04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_24 : Dense.pack (L.drop 24) 794 17 0 4 0 = vL04_24 :=
  Dense.suffix (start := 24) (count := 12) qL04_36 pL04_24

private noncomputable def vL04_12 : Nat :=
  sevenBlock! L 794 17 0 4 12 12 vL04_24

private theorem pL04_12 :
    Dense.pack ((L.drop 12).take 12) 794 17 0 4 vL04_24 = vL04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_12 : Dense.pack (L.drop 12) 794 17 0 4 0 = vL04_12 :=
  Dense.suffix (start := 12) (count := 12) qL04_24 pL04_12

private noncomputable def result04 : Nat :=
  sevenBlock! L 794 17 0 4 0 12 vL04_12

private theorem pL04_0 :
    Dense.pack (L.take 12) 794 17 0 4 vL04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_0 : Dense.pack L 794 17 0 4 0 = result04 :=
  Dense.first (count := 12) qL04_12 pL04_0

private noncomputable def vR04_72 : Nat :=
  sevenBlock! R 794 17 0 4 72 3 0

private theorem qR04_72 : Dense.pack (R.drop 72) 794 17 0 4 0 = vR04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR04_60 : Nat :=
  sevenBlock! R 794 17 0 4 60 12 vR04_72

private theorem pR04_60 :
    Dense.pack ((R.drop 60).take 12) 794 17 0 4 vR04_72 = vR04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_60 : Dense.pack (R.drop 60) 794 17 0 4 0 = vR04_60 :=
  Dense.suffix (start := 60) (count := 12) qR04_72 pR04_60

private noncomputable def vR04_48 : Nat :=
  sevenBlock! R 794 17 0 4 48 12 vR04_60

private theorem pR04_48 :
    Dense.pack ((R.drop 48).take 12) 794 17 0 4 vR04_60 = vR04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_48 : Dense.pack (R.drop 48) 794 17 0 4 0 = vR04_48 :=
  Dense.suffix (start := 48) (count := 12) qR04_60 pR04_48

private noncomputable def vR04_36 : Nat :=
  sevenBlock! R 794 17 0 4 36 12 vR04_48

private theorem pR04_36 :
    Dense.pack ((R.drop 36).take 12) 794 17 0 4 vR04_48 = vR04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_36 : Dense.pack (R.drop 36) 794 17 0 4 0 = vR04_36 :=
  Dense.suffix (start := 36) (count := 12) qR04_48 pR04_36

private noncomputable def vR04_24 : Nat :=
  sevenBlock! R 794 17 0 4 24 12 vR04_36

private theorem pR04_24 :
    Dense.pack ((R.drop 24).take 12) 794 17 0 4 vR04_36 = vR04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_24 : Dense.pack (R.drop 24) 794 17 0 4 0 = vR04_24 :=
  Dense.suffix (start := 24) (count := 12) qR04_36 pR04_24

private noncomputable def vR04_12 : Nat :=
  sevenBlock! R 794 17 0 4 12 12 vR04_24

private theorem pR04_12 :
    Dense.pack ((R.drop 12).take 12) 794 17 0 4 vR04_24 = vR04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_12 : Dense.pack (R.drop 12) 794 17 0 4 0 = vR04_12 :=
  Dense.suffix (start := 12) (count := 12) qR04_24 pR04_12

private theorem pR04_0 :
    Dense.pack (R.take 12) 794 17 0 4 vR04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_0 : Dense.pack R 794 17 0 4 0 = result04 :=
  Dense.first (count := 12) qR04_12 pR04_0

private theorem check04 : Dense.widePack L 794 17 0 4 0 = Dense.widePack R 794 17 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL04_0,qR04_0]

private theorem check05 : Dense.widePack L 794 8 0 5 0 = Dense.widePack R 794 8 0 5 0 := by
  decide +kernel

theorem rowA0 : Signed.testRow L R 794 m axis 0 = true := by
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

end Erdos699.Peaks.Eight.Six2061.P74
