module

public import Erdos699.EightSeven2071Poly125AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinates 5 through 7 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071.P125
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL50_120 : Nat :=
  sevenBlock! L 2116 13 5 0 120 6 0

private theorem qL50_120 : Dense.pack (L.drop 120) 2116 13 5 0 0 = vL50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL50_108 : Nat :=
  sevenBlock! L 2116 13 5 0 108 12 vL50_120

private theorem pL50_108 :
    Dense.pack ((L.drop 108).take 12) 2116 13 5 0 vL50_120 = vL50_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_108 : Dense.pack (L.drop 108) 2116 13 5 0 0 = vL50_108 :=
  Dense.suffix (start := 108) (count := 12) qL50_120 pL50_108

private noncomputable def vL50_96 : Nat :=
  sevenBlock! L 2116 13 5 0 96 12 vL50_108

private theorem pL50_96 :
    Dense.pack ((L.drop 96).take 12) 2116 13 5 0 vL50_108 = vL50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_96 : Dense.pack (L.drop 96) 2116 13 5 0 0 = vL50_96 :=
  Dense.suffix (start := 96) (count := 12) qL50_108 pL50_96

private noncomputable def vL50_84 : Nat :=
  sevenBlock! L 2116 13 5 0 84 12 vL50_96

private theorem pL50_84 :
    Dense.pack ((L.drop 84).take 12) 2116 13 5 0 vL50_96 = vL50_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_84 : Dense.pack (L.drop 84) 2116 13 5 0 0 = vL50_84 :=
  Dense.suffix (start := 84) (count := 12) qL50_96 pL50_84

private noncomputable def vL50_72 : Nat :=
  sevenBlock! L 2116 13 5 0 72 12 vL50_84

private theorem pL50_72 :
    Dense.pack ((L.drop 72).take 12) 2116 13 5 0 vL50_84 = vL50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_72 : Dense.pack (L.drop 72) 2116 13 5 0 0 = vL50_72 :=
  Dense.suffix (start := 72) (count := 12) qL50_84 pL50_72

private noncomputable def vL50_60 : Nat :=
  sevenBlock! L 2116 13 5 0 60 12 vL50_72

private theorem pL50_60 :
    Dense.pack ((L.drop 60).take 12) 2116 13 5 0 vL50_72 = vL50_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_60 : Dense.pack (L.drop 60) 2116 13 5 0 0 = vL50_60 :=
  Dense.suffix (start := 60) (count := 12) qL50_72 pL50_60

private noncomputable def vL50_48 : Nat :=
  sevenBlock! L 2116 13 5 0 48 12 vL50_60

private theorem pL50_48 :
    Dense.pack ((L.drop 48).take 12) 2116 13 5 0 vL50_60 = vL50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_48 : Dense.pack (L.drop 48) 2116 13 5 0 0 = vL50_48 :=
  Dense.suffix (start := 48) (count := 12) qL50_60 pL50_48

private noncomputable def vL50_36 : Nat :=
  sevenBlock! L 2116 13 5 0 36 12 vL50_48

private theorem pL50_36 :
    Dense.pack ((L.drop 36).take 12) 2116 13 5 0 vL50_48 = vL50_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_36 : Dense.pack (L.drop 36) 2116 13 5 0 0 = vL50_36 :=
  Dense.suffix (start := 36) (count := 12) qL50_48 pL50_36

private noncomputable def vL50_24 : Nat :=
  sevenBlock! L 2116 13 5 0 24 12 vL50_36

private theorem pL50_24 :
    Dense.pack ((L.drop 24).take 12) 2116 13 5 0 vL50_36 = vL50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_24 : Dense.pack (L.drop 24) 2116 13 5 0 0 = vL50_24 :=
  Dense.suffix (start := 24) (count := 12) qL50_36 pL50_24

private noncomputable def vL50_12 : Nat :=
  sevenBlock! L 2116 13 5 0 12 12 vL50_24

private theorem pL50_12 :
    Dense.pack ((L.drop 12).take 12) 2116 13 5 0 vL50_24 = vL50_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_12 : Dense.pack (L.drop 12) 2116 13 5 0 0 = vL50_12 :=
  Dense.suffix (start := 12) (count := 12) qL50_24 pL50_12

private noncomputable def result50 : Nat :=
  sevenBlock! L 2116 13 5 0 0 12 vL50_12

private theorem pL50_0 :
    Dense.pack (L.take 12) 2116 13 5 0 vL50_12 = result50 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_0 : Dense.pack L 2116 13 5 0 0 = result50 :=
  Dense.first (count := 12) qL50_12 pL50_0

private noncomputable def vR50_120 : Nat :=
  sevenBlock! R 2116 13 5 0 120 6 0

private theorem qR50_120 : Dense.pack (R.drop 120) 2116 13 5 0 0 = vR50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR50_108 : Nat :=
  sevenBlock! R 2116 13 5 0 108 12 vR50_120

private theorem pR50_108 :
    Dense.pack ((R.drop 108).take 12) 2116 13 5 0 vR50_120 = vR50_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_108 : Dense.pack (R.drop 108) 2116 13 5 0 0 = vR50_108 :=
  Dense.suffix (start := 108) (count := 12) qR50_120 pR50_108

private noncomputable def vR50_96 : Nat :=
  sevenBlock! R 2116 13 5 0 96 12 vR50_108

private theorem pR50_96 :
    Dense.pack ((R.drop 96).take 12) 2116 13 5 0 vR50_108 = vR50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_96 : Dense.pack (R.drop 96) 2116 13 5 0 0 = vR50_96 :=
  Dense.suffix (start := 96) (count := 12) qR50_108 pR50_96

private noncomputable def vR50_84 : Nat :=
  sevenBlock! R 2116 13 5 0 84 12 vR50_96

private theorem pR50_84 :
    Dense.pack ((R.drop 84).take 12) 2116 13 5 0 vR50_96 = vR50_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_84 : Dense.pack (R.drop 84) 2116 13 5 0 0 = vR50_84 :=
  Dense.suffix (start := 84) (count := 12) qR50_96 pR50_84

private noncomputable def vR50_72 : Nat :=
  sevenBlock! R 2116 13 5 0 72 12 vR50_84

private theorem pR50_72 :
    Dense.pack ((R.drop 72).take 12) 2116 13 5 0 vR50_84 = vR50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_72 : Dense.pack (R.drop 72) 2116 13 5 0 0 = vR50_72 :=
  Dense.suffix (start := 72) (count := 12) qR50_84 pR50_72

private noncomputable def vR50_60 : Nat :=
  sevenBlock! R 2116 13 5 0 60 12 vR50_72

private theorem pR50_60 :
    Dense.pack ((R.drop 60).take 12) 2116 13 5 0 vR50_72 = vR50_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_60 : Dense.pack (R.drop 60) 2116 13 5 0 0 = vR50_60 :=
  Dense.suffix (start := 60) (count := 12) qR50_72 pR50_60

private noncomputable def vR50_48 : Nat :=
  sevenBlock! R 2116 13 5 0 48 12 vR50_60

private theorem pR50_48 :
    Dense.pack ((R.drop 48).take 12) 2116 13 5 0 vR50_60 = vR50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_48 : Dense.pack (R.drop 48) 2116 13 5 0 0 = vR50_48 :=
  Dense.suffix (start := 48) (count := 12) qR50_60 pR50_48

private noncomputable def vR50_36 : Nat :=
  sevenBlock! R 2116 13 5 0 36 12 vR50_48

private theorem pR50_36 :
    Dense.pack ((R.drop 36).take 12) 2116 13 5 0 vR50_48 = vR50_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_36 : Dense.pack (R.drop 36) 2116 13 5 0 0 = vR50_36 :=
  Dense.suffix (start := 36) (count := 12) qR50_48 pR50_36

private noncomputable def vR50_24 : Nat :=
  sevenBlock! R 2116 13 5 0 24 12 vR50_36

private theorem pR50_24 :
    Dense.pack ((R.drop 24).take 12) 2116 13 5 0 vR50_36 = vR50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_24 : Dense.pack (R.drop 24) 2116 13 5 0 0 = vR50_24 :=
  Dense.suffix (start := 24) (count := 12) qR50_36 pR50_24

private noncomputable def vR50_12 : Nat :=
  sevenBlock! R 2116 13 5 0 12 12 vR50_24

private theorem pR50_12 :
    Dense.pack ((R.drop 12).take 12) 2116 13 5 0 vR50_24 = vR50_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_12 : Dense.pack (R.drop 12) 2116 13 5 0 0 = vR50_12 :=
  Dense.suffix (start := 12) (count := 12) qR50_24 pR50_12

private theorem pR50_0 :
    Dense.pack (R.take 12) 2116 13 5 0 vR50_12 = result50 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_0 : Dense.pack R 2116 13 5 0 0 = result50 :=
  Dense.first (count := 12) qR50_12 pR50_0

private theorem check50 : Dense.widePack L 2116 13 5 0 0 = Dense.widePack R 2116 13 5 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL50_0,qR50_0]

private noncomputable def vL51_120 : Nat :=
  sevenBlock! L 2116 16 5 1 120 6 0

private theorem qL51_120 : Dense.pack (L.drop 120) 2116 16 5 1 0 = vL51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL51_108 : Nat :=
  sevenBlock! L 2116 16 5 1 108 12 vL51_120

private theorem pL51_108 :
    Dense.pack ((L.drop 108).take 12) 2116 16 5 1 vL51_120 = vL51_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_108 : Dense.pack (L.drop 108) 2116 16 5 1 0 = vL51_108 :=
  Dense.suffix (start := 108) (count := 12) qL51_120 pL51_108

private noncomputable def vL51_96 : Nat :=
  sevenBlock! L 2116 16 5 1 96 12 vL51_108

private theorem pL51_96 :
    Dense.pack ((L.drop 96).take 12) 2116 16 5 1 vL51_108 = vL51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_96 : Dense.pack (L.drop 96) 2116 16 5 1 0 = vL51_96 :=
  Dense.suffix (start := 96) (count := 12) qL51_108 pL51_96

private noncomputable def vL51_84 : Nat :=
  sevenBlock! L 2116 16 5 1 84 12 vL51_96

private theorem pL51_84 :
    Dense.pack ((L.drop 84).take 12) 2116 16 5 1 vL51_96 = vL51_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_84 : Dense.pack (L.drop 84) 2116 16 5 1 0 = vL51_84 :=
  Dense.suffix (start := 84) (count := 12) qL51_96 pL51_84

private noncomputable def vL51_72 : Nat :=
  sevenBlock! L 2116 16 5 1 72 12 vL51_84

private theorem pL51_72 :
    Dense.pack ((L.drop 72).take 12) 2116 16 5 1 vL51_84 = vL51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_72 : Dense.pack (L.drop 72) 2116 16 5 1 0 = vL51_72 :=
  Dense.suffix (start := 72) (count := 12) qL51_84 pL51_72

private noncomputable def vL51_60 : Nat :=
  sevenBlock! L 2116 16 5 1 60 12 vL51_72

private theorem pL51_60 :
    Dense.pack ((L.drop 60).take 12) 2116 16 5 1 vL51_72 = vL51_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_60 : Dense.pack (L.drop 60) 2116 16 5 1 0 = vL51_60 :=
  Dense.suffix (start := 60) (count := 12) qL51_72 pL51_60

private noncomputable def vL51_48 : Nat :=
  sevenBlock! L 2116 16 5 1 48 12 vL51_60

private theorem pL51_48 :
    Dense.pack ((L.drop 48).take 12) 2116 16 5 1 vL51_60 = vL51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_48 : Dense.pack (L.drop 48) 2116 16 5 1 0 = vL51_48 :=
  Dense.suffix (start := 48) (count := 12) qL51_60 pL51_48

private noncomputable def vL51_36 : Nat :=
  sevenBlock! L 2116 16 5 1 36 12 vL51_48

private theorem pL51_36 :
    Dense.pack ((L.drop 36).take 12) 2116 16 5 1 vL51_48 = vL51_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_36 : Dense.pack (L.drop 36) 2116 16 5 1 0 = vL51_36 :=
  Dense.suffix (start := 36) (count := 12) qL51_48 pL51_36

private noncomputable def vL51_24 : Nat :=
  sevenBlock! L 2116 16 5 1 24 12 vL51_36

private theorem pL51_24 :
    Dense.pack ((L.drop 24).take 12) 2116 16 5 1 vL51_36 = vL51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_24 : Dense.pack (L.drop 24) 2116 16 5 1 0 = vL51_24 :=
  Dense.suffix (start := 24) (count := 12) qL51_36 pL51_24

private noncomputable def vL51_12 : Nat :=
  sevenBlock! L 2116 16 5 1 12 12 vL51_24

private theorem pL51_12 :
    Dense.pack ((L.drop 12).take 12) 2116 16 5 1 vL51_24 = vL51_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_12 : Dense.pack (L.drop 12) 2116 16 5 1 0 = vL51_12 :=
  Dense.suffix (start := 12) (count := 12) qL51_24 pL51_12

private noncomputable def result51 : Nat :=
  sevenBlock! L 2116 16 5 1 0 12 vL51_12

private theorem pL51_0 :
    Dense.pack (L.take 12) 2116 16 5 1 vL51_12 = result51 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_0 : Dense.pack L 2116 16 5 1 0 = result51 :=
  Dense.first (count := 12) qL51_12 pL51_0

private noncomputable def vR51_120 : Nat :=
  sevenBlock! R 2116 16 5 1 120 6 0

private theorem qR51_120 : Dense.pack (R.drop 120) 2116 16 5 1 0 = vR51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR51_108 : Nat :=
  sevenBlock! R 2116 16 5 1 108 12 vR51_120

private theorem pR51_108 :
    Dense.pack ((R.drop 108).take 12) 2116 16 5 1 vR51_120 = vR51_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_108 : Dense.pack (R.drop 108) 2116 16 5 1 0 = vR51_108 :=
  Dense.suffix (start := 108) (count := 12) qR51_120 pR51_108

private noncomputable def vR51_96 : Nat :=
  sevenBlock! R 2116 16 5 1 96 12 vR51_108

private theorem pR51_96 :
    Dense.pack ((R.drop 96).take 12) 2116 16 5 1 vR51_108 = vR51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_96 : Dense.pack (R.drop 96) 2116 16 5 1 0 = vR51_96 :=
  Dense.suffix (start := 96) (count := 12) qR51_108 pR51_96

private noncomputable def vR51_84 : Nat :=
  sevenBlock! R 2116 16 5 1 84 12 vR51_96

private theorem pR51_84 :
    Dense.pack ((R.drop 84).take 12) 2116 16 5 1 vR51_96 = vR51_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_84 : Dense.pack (R.drop 84) 2116 16 5 1 0 = vR51_84 :=
  Dense.suffix (start := 84) (count := 12) qR51_96 pR51_84

private noncomputable def vR51_72 : Nat :=
  sevenBlock! R 2116 16 5 1 72 12 vR51_84

private theorem pR51_72 :
    Dense.pack ((R.drop 72).take 12) 2116 16 5 1 vR51_84 = vR51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_72 : Dense.pack (R.drop 72) 2116 16 5 1 0 = vR51_72 :=
  Dense.suffix (start := 72) (count := 12) qR51_84 pR51_72

private noncomputable def vR51_60 : Nat :=
  sevenBlock! R 2116 16 5 1 60 12 vR51_72

private theorem pR51_60 :
    Dense.pack ((R.drop 60).take 12) 2116 16 5 1 vR51_72 = vR51_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_60 : Dense.pack (R.drop 60) 2116 16 5 1 0 = vR51_60 :=
  Dense.suffix (start := 60) (count := 12) qR51_72 pR51_60

private noncomputable def vR51_48 : Nat :=
  sevenBlock! R 2116 16 5 1 48 12 vR51_60

private theorem pR51_48 :
    Dense.pack ((R.drop 48).take 12) 2116 16 5 1 vR51_60 = vR51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_48 : Dense.pack (R.drop 48) 2116 16 5 1 0 = vR51_48 :=
  Dense.suffix (start := 48) (count := 12) qR51_60 pR51_48

private noncomputable def vR51_36 : Nat :=
  sevenBlock! R 2116 16 5 1 36 12 vR51_48

private theorem pR51_36 :
    Dense.pack ((R.drop 36).take 12) 2116 16 5 1 vR51_48 = vR51_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_36 : Dense.pack (R.drop 36) 2116 16 5 1 0 = vR51_36 :=
  Dense.suffix (start := 36) (count := 12) qR51_48 pR51_36

private noncomputable def vR51_24 : Nat :=
  sevenBlock! R 2116 16 5 1 24 12 vR51_36

private theorem pR51_24 :
    Dense.pack ((R.drop 24).take 12) 2116 16 5 1 vR51_36 = vR51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_24 : Dense.pack (R.drop 24) 2116 16 5 1 0 = vR51_24 :=
  Dense.suffix (start := 24) (count := 12) qR51_36 pR51_24

private noncomputable def vR51_12 : Nat :=
  sevenBlock! R 2116 16 5 1 12 12 vR51_24

private theorem pR51_12 :
    Dense.pack ((R.drop 12).take 12) 2116 16 5 1 vR51_24 = vR51_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_12 : Dense.pack (R.drop 12) 2116 16 5 1 0 = vR51_12 :=
  Dense.suffix (start := 12) (count := 12) qR51_24 pR51_12

private theorem pR51_0 :
    Dense.pack (R.take 12) 2116 16 5 1 vR51_12 = result51 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_0 : Dense.pack R 2116 16 5 1 0 = result51 :=
  Dense.first (count := 12) qR51_12 pR51_0

private theorem check51 : Dense.widePack L 2116 16 5 1 0 = Dense.widePack R 2116 16 5 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL51_0,qR51_0]

private theorem check52 : Dense.widePack L 2116 8 5 2 0 = Dense.widePack R 2116 8 5 2 0 := by
  decide +kernel

theorem rowA5 : Signed.testRow L R 2116 m axis 5 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 3 := ht
  interval_cases t
  · exact Or.inr check50
  · exact Or.inr check51
  · exact Or.inr check52

private theorem check60 : Dense.widePack L 2116 1 6 0 0 = Dense.widePack R 2116 1 6 0 0 := by
  decide +kernel

theorem rowA6 : Signed.testRow L R 2116 m axis 6 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 2 := ht
  interval_cases t
  · exact Or.inr check60
  · exact Or.inl (by decide)

theorem rowA7 : Signed.testRow L R 2116 m axis 7 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 1 := ht
  interval_cases t
  · exact Or.inl (by decide)

end Erdos699.Peaks.Eight.Seven2071.P125
