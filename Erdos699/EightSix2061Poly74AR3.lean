module

public import Erdos699.EightSix2061Poly74AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 3 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL30_72 : Nat :=
  sevenBlock! L 794 19 3 0 72 3 0

private theorem qL30_72 : Dense.pack (L.drop 72) 794 19 3 0 0 = vL30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL30_60 : Nat :=
  sevenBlock! L 794 19 3 0 60 12 vL30_72

private theorem pL30_60 :
    Dense.pack ((L.drop 60).take 12) 794 19 3 0 vL30_72 = vL30_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_60 : Dense.pack (L.drop 60) 794 19 3 0 0 = vL30_60 :=
  Dense.suffix (start := 60) (count := 12) qL30_72 pL30_60

private noncomputable def vL30_48 : Nat :=
  sevenBlock! L 794 19 3 0 48 12 vL30_60

private theorem pL30_48 :
    Dense.pack ((L.drop 48).take 12) 794 19 3 0 vL30_60 = vL30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_48 : Dense.pack (L.drop 48) 794 19 3 0 0 = vL30_48 :=
  Dense.suffix (start := 48) (count := 12) qL30_60 pL30_48

private noncomputable def vL30_36 : Nat :=
  sevenBlock! L 794 19 3 0 36 12 vL30_48

private theorem pL30_36 :
    Dense.pack ((L.drop 36).take 12) 794 19 3 0 vL30_48 = vL30_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_36 : Dense.pack (L.drop 36) 794 19 3 0 0 = vL30_36 :=
  Dense.suffix (start := 36) (count := 12) qL30_48 pL30_36

private noncomputable def vL30_24 : Nat :=
  sevenBlock! L 794 19 3 0 24 12 vL30_36

private theorem pL30_24 :
    Dense.pack ((L.drop 24).take 12) 794 19 3 0 vL30_36 = vL30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_24 : Dense.pack (L.drop 24) 794 19 3 0 0 = vL30_24 :=
  Dense.suffix (start := 24) (count := 12) qL30_36 pL30_24

private noncomputable def vL30_12 : Nat :=
  sevenBlock! L 794 19 3 0 12 12 vL30_24

private theorem pL30_12 :
    Dense.pack ((L.drop 12).take 12) 794 19 3 0 vL30_24 = vL30_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_12 : Dense.pack (L.drop 12) 794 19 3 0 0 = vL30_12 :=
  Dense.suffix (start := 12) (count := 12) qL30_24 pL30_12

private noncomputable def result30 : Nat :=
  sevenBlock! L 794 19 3 0 0 12 vL30_12

private theorem pL30_0 :
    Dense.pack (L.take 12) 794 19 3 0 vL30_12 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_0 : Dense.pack L 794 19 3 0 0 = result30 :=
  Dense.first (count := 12) qL30_12 pL30_0

private noncomputable def vR30_72 : Nat :=
  sevenBlock! R 794 19 3 0 72 3 0

private theorem qR30_72 : Dense.pack (R.drop 72) 794 19 3 0 0 = vR30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR30_60 : Nat :=
  sevenBlock! R 794 19 3 0 60 12 vR30_72

private theorem pR30_60 :
    Dense.pack ((R.drop 60).take 12) 794 19 3 0 vR30_72 = vR30_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_60 : Dense.pack (R.drop 60) 794 19 3 0 0 = vR30_60 :=
  Dense.suffix (start := 60) (count := 12) qR30_72 pR30_60

private noncomputable def vR30_48 : Nat :=
  sevenBlock! R 794 19 3 0 48 12 vR30_60

private theorem pR30_48 :
    Dense.pack ((R.drop 48).take 12) 794 19 3 0 vR30_60 = vR30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_48 : Dense.pack (R.drop 48) 794 19 3 0 0 = vR30_48 :=
  Dense.suffix (start := 48) (count := 12) qR30_60 pR30_48

private noncomputable def vR30_36 : Nat :=
  sevenBlock! R 794 19 3 0 36 12 vR30_48

private theorem pR30_36 :
    Dense.pack ((R.drop 36).take 12) 794 19 3 0 vR30_48 = vR30_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_36 : Dense.pack (R.drop 36) 794 19 3 0 0 = vR30_36 :=
  Dense.suffix (start := 36) (count := 12) qR30_48 pR30_36

private noncomputable def vR30_24 : Nat :=
  sevenBlock! R 794 19 3 0 24 12 vR30_36

private theorem pR30_24 :
    Dense.pack ((R.drop 24).take 12) 794 19 3 0 vR30_36 = vR30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_24 : Dense.pack (R.drop 24) 794 19 3 0 0 = vR30_24 :=
  Dense.suffix (start := 24) (count := 12) qR30_36 pR30_24

private noncomputable def vR30_12 : Nat :=
  sevenBlock! R 794 19 3 0 12 12 vR30_24

private theorem pR30_12 :
    Dense.pack ((R.drop 12).take 12) 794 19 3 0 vR30_24 = vR30_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_12 : Dense.pack (R.drop 12) 794 19 3 0 0 = vR30_12 :=
  Dense.suffix (start := 12) (count := 12) qR30_24 pR30_12

private theorem pR30_0 :
    Dense.pack (R.take 12) 794 19 3 0 vR30_12 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_0 : Dense.pack R 794 19 3 0 0 = result30 :=
  Dense.first (count := 12) qR30_12 pR30_0

private theorem check30 : Dense.widePack L 794 19 3 0 0 = Dense.widePack R 794 19 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL30_0,qR30_0]

private theorem check31 : Dense.widePack L 794 12 3 1 0 = Dense.widePack R 794 12 3 1 0 := by
  decide +kernel

private theorem check32 : Dense.widePack L 794 12 3 2 0 = Dense.widePack R 794 12 3 2 0 := by
  decide +kernel

private theorem check33 : Dense.widePack L 794 8 3 3 0 = Dense.widePack R 794 8 3 3 0 := by
  decide +kernel

private noncomputable def vL34_72 : Nat :=
  sevenBlock! L 794 22 3 4 72 3 0

private theorem qL34_72 : Dense.pack (L.drop 72) 794 22 3 4 0 = vL34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL34_64 : Nat :=
  sevenBlock! L 794 22 3 4 64 8 vL34_72

private theorem pL34_64 :
    Dense.pack ((L.drop 64).take 8) 794 22 3 4 vL34_72 = vL34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_64 : Dense.pack (L.drop 64) 794 22 3 4 0 = vL34_64 :=
  Dense.suffix (start := 64) (count := 8) qL34_72 pL34_64

private noncomputable def vL34_56 : Nat :=
  sevenBlock! L 794 22 3 4 56 8 vL34_64

private theorem pL34_56 :
    Dense.pack ((L.drop 56).take 8) 794 22 3 4 vL34_64 = vL34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_56 : Dense.pack (L.drop 56) 794 22 3 4 0 = vL34_56 :=
  Dense.suffix (start := 56) (count := 8) qL34_64 pL34_56

private noncomputable def vL34_48 : Nat :=
  sevenBlock! L 794 22 3 4 48 8 vL34_56

private theorem pL34_48 :
    Dense.pack ((L.drop 48).take 8) 794 22 3 4 vL34_56 = vL34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_48 : Dense.pack (L.drop 48) 794 22 3 4 0 = vL34_48 :=
  Dense.suffix (start := 48) (count := 8) qL34_56 pL34_48

private noncomputable def vL34_40 : Nat :=
  sevenBlock! L 794 22 3 4 40 8 vL34_48

private theorem pL34_40 :
    Dense.pack ((L.drop 40).take 8) 794 22 3 4 vL34_48 = vL34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_40 : Dense.pack (L.drop 40) 794 22 3 4 0 = vL34_40 :=
  Dense.suffix (start := 40) (count := 8) qL34_48 pL34_40

private noncomputable def vL34_32 : Nat :=
  sevenBlock! L 794 22 3 4 32 8 vL34_40

private theorem pL34_32 :
    Dense.pack ((L.drop 32).take 8) 794 22 3 4 vL34_40 = vL34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_32 : Dense.pack (L.drop 32) 794 22 3 4 0 = vL34_32 :=
  Dense.suffix (start := 32) (count := 8) qL34_40 pL34_32

private noncomputable def vL34_24 : Nat :=
  sevenBlock! L 794 22 3 4 24 8 vL34_32

private theorem pL34_24 :
    Dense.pack ((L.drop 24).take 8) 794 22 3 4 vL34_32 = vL34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_24 : Dense.pack (L.drop 24) 794 22 3 4 0 = vL34_24 :=
  Dense.suffix (start := 24) (count := 8) qL34_32 pL34_24

private noncomputable def vL34_16 : Nat :=
  sevenBlock! L 794 22 3 4 16 8 vL34_24

private theorem pL34_16 :
    Dense.pack ((L.drop 16).take 8) 794 22 3 4 vL34_24 = vL34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_16 : Dense.pack (L.drop 16) 794 22 3 4 0 = vL34_16 :=
  Dense.suffix (start := 16) (count := 8) qL34_24 pL34_16

private noncomputable def vL34_8 : Nat :=
  sevenBlock! L 794 22 3 4 8 8 vL34_16

private theorem pL34_8 :
    Dense.pack ((L.drop 8).take 8) 794 22 3 4 vL34_16 = vL34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_8 : Dense.pack (L.drop 8) 794 22 3 4 0 = vL34_8 :=
  Dense.suffix (start := 8) (count := 8) qL34_16 pL34_8

private noncomputable def result34 : Nat :=
  sevenBlock! L 794 22 3 4 0 8 vL34_8

private theorem pL34_0 :
    Dense.pack (L.take 8) 794 22 3 4 vL34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_0 : Dense.pack L 794 22 3 4 0 = result34 :=
  Dense.first (count := 8) qL34_8 pL34_0

private noncomputable def vR34_72 : Nat :=
  sevenBlock! R 794 22 3 4 72 3 0

private theorem qR34_72 : Dense.pack (R.drop 72) 794 22 3 4 0 = vR34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR34_64 : Nat :=
  sevenBlock! R 794 22 3 4 64 8 vR34_72

private theorem pR34_64 :
    Dense.pack ((R.drop 64).take 8) 794 22 3 4 vR34_72 = vR34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_64 : Dense.pack (R.drop 64) 794 22 3 4 0 = vR34_64 :=
  Dense.suffix (start := 64) (count := 8) qR34_72 pR34_64

private noncomputable def vR34_56 : Nat :=
  sevenBlock! R 794 22 3 4 56 8 vR34_64

private theorem pR34_56 :
    Dense.pack ((R.drop 56).take 8) 794 22 3 4 vR34_64 = vR34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_56 : Dense.pack (R.drop 56) 794 22 3 4 0 = vR34_56 :=
  Dense.suffix (start := 56) (count := 8) qR34_64 pR34_56

private noncomputable def vR34_48 : Nat :=
  sevenBlock! R 794 22 3 4 48 8 vR34_56

private theorem pR34_48 :
    Dense.pack ((R.drop 48).take 8) 794 22 3 4 vR34_56 = vR34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_48 : Dense.pack (R.drop 48) 794 22 3 4 0 = vR34_48 :=
  Dense.suffix (start := 48) (count := 8) qR34_56 pR34_48

private noncomputable def vR34_40 : Nat :=
  sevenBlock! R 794 22 3 4 40 8 vR34_48

private theorem pR34_40 :
    Dense.pack ((R.drop 40).take 8) 794 22 3 4 vR34_48 = vR34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_40 : Dense.pack (R.drop 40) 794 22 3 4 0 = vR34_40 :=
  Dense.suffix (start := 40) (count := 8) qR34_48 pR34_40

private noncomputable def vR34_32 : Nat :=
  sevenBlock! R 794 22 3 4 32 8 vR34_40

private theorem pR34_32 :
    Dense.pack ((R.drop 32).take 8) 794 22 3 4 vR34_40 = vR34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_32 : Dense.pack (R.drop 32) 794 22 3 4 0 = vR34_32 :=
  Dense.suffix (start := 32) (count := 8) qR34_40 pR34_32

private noncomputable def vR34_24 : Nat :=
  sevenBlock! R 794 22 3 4 24 8 vR34_32

private theorem pR34_24 :
    Dense.pack ((R.drop 24).take 8) 794 22 3 4 vR34_32 = vR34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_24 : Dense.pack (R.drop 24) 794 22 3 4 0 = vR34_24 :=
  Dense.suffix (start := 24) (count := 8) qR34_32 pR34_24

private noncomputable def vR34_16 : Nat :=
  sevenBlock! R 794 22 3 4 16 8 vR34_24

private theorem pR34_16 :
    Dense.pack ((R.drop 16).take 8) 794 22 3 4 vR34_24 = vR34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_16 : Dense.pack (R.drop 16) 794 22 3 4 0 = vR34_16 :=
  Dense.suffix (start := 16) (count := 8) qR34_24 pR34_16

private noncomputable def vR34_8 : Nat :=
  sevenBlock! R 794 22 3 4 8 8 vR34_16

private theorem pR34_8 :
    Dense.pack ((R.drop 8).take 8) 794 22 3 4 vR34_16 = vR34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_8 : Dense.pack (R.drop 8) 794 22 3 4 0 = vR34_8 :=
  Dense.suffix (start := 8) (count := 8) qR34_16 pR34_8

private theorem pR34_0 :
    Dense.pack (R.take 8) 794 22 3 4 vR34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_0 : Dense.pack R 794 22 3 4 0 = result34 :=
  Dense.first (count := 8) qR34_8 pR34_0

private theorem check34 : Dense.widePack L 794 22 3 4 0 = Dense.widePack R 794 22 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL34_0,qR34_0]

theorem rowA3 : Signed.testRow L R 794 m axis 3 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 5 := ht
  interval_cases t
  · exact Or.inr check30
  · exact Or.inr check31
  · exact Or.inr check32
  · exact Or.inr check33
  · exact Or.inr check34

end Erdos699.Peaks.Eight.Six2061.P74
