module

public import Erdos699.EightSeven2071Poly125AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071.P125
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL10_120 : Nat :=
  sevenBlock! L 2116 13 1 0 120 6 0

private theorem qL10_120 : Dense.pack (L.drop 120) 2116 13 1 0 0 = vL10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL10_108 : Nat :=
  sevenBlock! L 2116 13 1 0 108 12 vL10_120

private theorem pL10_108 :
    Dense.pack ((L.drop 108).take 12) 2116 13 1 0 vL10_120 = vL10_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_108 : Dense.pack (L.drop 108) 2116 13 1 0 0 = vL10_108 :=
  Dense.suffix (start := 108) (count := 12) qL10_120 pL10_108

private noncomputable def vL10_96 : Nat :=
  sevenBlock! L 2116 13 1 0 96 12 vL10_108

private theorem pL10_96 :
    Dense.pack ((L.drop 96).take 12) 2116 13 1 0 vL10_108 = vL10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_96 : Dense.pack (L.drop 96) 2116 13 1 0 0 = vL10_96 :=
  Dense.suffix (start := 96) (count := 12) qL10_108 pL10_96

private noncomputable def vL10_84 : Nat :=
  sevenBlock! L 2116 13 1 0 84 12 vL10_96

private theorem pL10_84 :
    Dense.pack ((L.drop 84).take 12) 2116 13 1 0 vL10_96 = vL10_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_84 : Dense.pack (L.drop 84) 2116 13 1 0 0 = vL10_84 :=
  Dense.suffix (start := 84) (count := 12) qL10_96 pL10_84

private noncomputable def vL10_72 : Nat :=
  sevenBlock! L 2116 13 1 0 72 12 vL10_84

private theorem pL10_72 :
    Dense.pack ((L.drop 72).take 12) 2116 13 1 0 vL10_84 = vL10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_72 : Dense.pack (L.drop 72) 2116 13 1 0 0 = vL10_72 :=
  Dense.suffix (start := 72) (count := 12) qL10_84 pL10_72

private noncomputable def vL10_60 : Nat :=
  sevenBlock! L 2116 13 1 0 60 12 vL10_72

private theorem pL10_60 :
    Dense.pack ((L.drop 60).take 12) 2116 13 1 0 vL10_72 = vL10_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_60 : Dense.pack (L.drop 60) 2116 13 1 0 0 = vL10_60 :=
  Dense.suffix (start := 60) (count := 12) qL10_72 pL10_60

private noncomputable def vL10_48 : Nat :=
  sevenBlock! L 2116 13 1 0 48 12 vL10_60

private theorem pL10_48 :
    Dense.pack ((L.drop 48).take 12) 2116 13 1 0 vL10_60 = vL10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_48 : Dense.pack (L.drop 48) 2116 13 1 0 0 = vL10_48 :=
  Dense.suffix (start := 48) (count := 12) qL10_60 pL10_48

private noncomputable def vL10_36 : Nat :=
  sevenBlock! L 2116 13 1 0 36 12 vL10_48

private theorem pL10_36 :
    Dense.pack ((L.drop 36).take 12) 2116 13 1 0 vL10_48 = vL10_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_36 : Dense.pack (L.drop 36) 2116 13 1 0 0 = vL10_36 :=
  Dense.suffix (start := 36) (count := 12) qL10_48 pL10_36

private noncomputable def vL10_24 : Nat :=
  sevenBlock! L 2116 13 1 0 24 12 vL10_36

private theorem pL10_24 :
    Dense.pack ((L.drop 24).take 12) 2116 13 1 0 vL10_36 = vL10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_24 : Dense.pack (L.drop 24) 2116 13 1 0 0 = vL10_24 :=
  Dense.suffix (start := 24) (count := 12) qL10_36 pL10_24

private noncomputable def vL10_12 : Nat :=
  sevenBlock! L 2116 13 1 0 12 12 vL10_24

private theorem pL10_12 :
    Dense.pack ((L.drop 12).take 12) 2116 13 1 0 vL10_24 = vL10_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_12 : Dense.pack (L.drop 12) 2116 13 1 0 0 = vL10_12 :=
  Dense.suffix (start := 12) (count := 12) qL10_24 pL10_12

private noncomputable def result10 : Nat :=
  sevenBlock! L 2116 13 1 0 0 12 vL10_12

private theorem pL10_0 :
    Dense.pack (L.take 12) 2116 13 1 0 vL10_12 = result10 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_0 : Dense.pack L 2116 13 1 0 0 = result10 :=
  Dense.first (count := 12) qL10_12 pL10_0

private noncomputable def vR10_120 : Nat :=
  sevenBlock! R 2116 13 1 0 120 6 0

private theorem qR10_120 : Dense.pack (R.drop 120) 2116 13 1 0 0 = vR10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR10_108 : Nat :=
  sevenBlock! R 2116 13 1 0 108 12 vR10_120

private theorem pR10_108 :
    Dense.pack ((R.drop 108).take 12) 2116 13 1 0 vR10_120 = vR10_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_108 : Dense.pack (R.drop 108) 2116 13 1 0 0 = vR10_108 :=
  Dense.suffix (start := 108) (count := 12) qR10_120 pR10_108

private noncomputable def vR10_96 : Nat :=
  sevenBlock! R 2116 13 1 0 96 12 vR10_108

private theorem pR10_96 :
    Dense.pack ((R.drop 96).take 12) 2116 13 1 0 vR10_108 = vR10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_96 : Dense.pack (R.drop 96) 2116 13 1 0 0 = vR10_96 :=
  Dense.suffix (start := 96) (count := 12) qR10_108 pR10_96

private noncomputable def vR10_84 : Nat :=
  sevenBlock! R 2116 13 1 0 84 12 vR10_96

private theorem pR10_84 :
    Dense.pack ((R.drop 84).take 12) 2116 13 1 0 vR10_96 = vR10_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_84 : Dense.pack (R.drop 84) 2116 13 1 0 0 = vR10_84 :=
  Dense.suffix (start := 84) (count := 12) qR10_96 pR10_84

private noncomputable def vR10_72 : Nat :=
  sevenBlock! R 2116 13 1 0 72 12 vR10_84

private theorem pR10_72 :
    Dense.pack ((R.drop 72).take 12) 2116 13 1 0 vR10_84 = vR10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_72 : Dense.pack (R.drop 72) 2116 13 1 0 0 = vR10_72 :=
  Dense.suffix (start := 72) (count := 12) qR10_84 pR10_72

private noncomputable def vR10_60 : Nat :=
  sevenBlock! R 2116 13 1 0 60 12 vR10_72

private theorem pR10_60 :
    Dense.pack ((R.drop 60).take 12) 2116 13 1 0 vR10_72 = vR10_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_60 : Dense.pack (R.drop 60) 2116 13 1 0 0 = vR10_60 :=
  Dense.suffix (start := 60) (count := 12) qR10_72 pR10_60

private noncomputable def vR10_48 : Nat :=
  sevenBlock! R 2116 13 1 0 48 12 vR10_60

private theorem pR10_48 :
    Dense.pack ((R.drop 48).take 12) 2116 13 1 0 vR10_60 = vR10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_48 : Dense.pack (R.drop 48) 2116 13 1 0 0 = vR10_48 :=
  Dense.suffix (start := 48) (count := 12) qR10_60 pR10_48

private noncomputable def vR10_36 : Nat :=
  sevenBlock! R 2116 13 1 0 36 12 vR10_48

private theorem pR10_36 :
    Dense.pack ((R.drop 36).take 12) 2116 13 1 0 vR10_48 = vR10_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_36 : Dense.pack (R.drop 36) 2116 13 1 0 0 = vR10_36 :=
  Dense.suffix (start := 36) (count := 12) qR10_48 pR10_36

private noncomputable def vR10_24 : Nat :=
  sevenBlock! R 2116 13 1 0 24 12 vR10_36

private theorem pR10_24 :
    Dense.pack ((R.drop 24).take 12) 2116 13 1 0 vR10_36 = vR10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_24 : Dense.pack (R.drop 24) 2116 13 1 0 0 = vR10_24 :=
  Dense.suffix (start := 24) (count := 12) qR10_36 pR10_24

private noncomputable def vR10_12 : Nat :=
  sevenBlock! R 2116 13 1 0 12 12 vR10_24

private theorem pR10_12 :
    Dense.pack ((R.drop 12).take 12) 2116 13 1 0 vR10_24 = vR10_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_12 : Dense.pack (R.drop 12) 2116 13 1 0 0 = vR10_12 :=
  Dense.suffix (start := 12) (count := 12) qR10_24 pR10_12

private theorem pR10_0 :
    Dense.pack (R.take 12) 2116 13 1 0 vR10_12 = result10 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_0 : Dense.pack R 2116 13 1 0 0 = result10 :=
  Dense.first (count := 12) qR10_12 pR10_0

private theorem check10 : Dense.widePack L 2116 13 1 0 0 = Dense.widePack R 2116 13 1 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL10_0,qR10_0]

private noncomputable def vL11_120 : Nat :=
  sevenBlock! L 2116 15 1 1 120 6 0

private theorem qL11_120 : Dense.pack (L.drop 120) 2116 15 1 1 0 = vL11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL11_108 : Nat :=
  sevenBlock! L 2116 15 1 1 108 12 vL11_120

private theorem pL11_108 :
    Dense.pack ((L.drop 108).take 12) 2116 15 1 1 vL11_120 = vL11_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_108 : Dense.pack (L.drop 108) 2116 15 1 1 0 = vL11_108 :=
  Dense.suffix (start := 108) (count := 12) qL11_120 pL11_108

private noncomputable def vL11_96 : Nat :=
  sevenBlock! L 2116 15 1 1 96 12 vL11_108

private theorem pL11_96 :
    Dense.pack ((L.drop 96).take 12) 2116 15 1 1 vL11_108 = vL11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_96 : Dense.pack (L.drop 96) 2116 15 1 1 0 = vL11_96 :=
  Dense.suffix (start := 96) (count := 12) qL11_108 pL11_96

private noncomputable def vL11_84 : Nat :=
  sevenBlock! L 2116 15 1 1 84 12 vL11_96

private theorem pL11_84 :
    Dense.pack ((L.drop 84).take 12) 2116 15 1 1 vL11_96 = vL11_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_84 : Dense.pack (L.drop 84) 2116 15 1 1 0 = vL11_84 :=
  Dense.suffix (start := 84) (count := 12) qL11_96 pL11_84

private noncomputable def vL11_72 : Nat :=
  sevenBlock! L 2116 15 1 1 72 12 vL11_84

private theorem pL11_72 :
    Dense.pack ((L.drop 72).take 12) 2116 15 1 1 vL11_84 = vL11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_72 : Dense.pack (L.drop 72) 2116 15 1 1 0 = vL11_72 :=
  Dense.suffix (start := 72) (count := 12) qL11_84 pL11_72

private noncomputable def vL11_60 : Nat :=
  sevenBlock! L 2116 15 1 1 60 12 vL11_72

private theorem pL11_60 :
    Dense.pack ((L.drop 60).take 12) 2116 15 1 1 vL11_72 = vL11_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_60 : Dense.pack (L.drop 60) 2116 15 1 1 0 = vL11_60 :=
  Dense.suffix (start := 60) (count := 12) qL11_72 pL11_60

private noncomputable def vL11_48 : Nat :=
  sevenBlock! L 2116 15 1 1 48 12 vL11_60

private theorem pL11_48 :
    Dense.pack ((L.drop 48).take 12) 2116 15 1 1 vL11_60 = vL11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_48 : Dense.pack (L.drop 48) 2116 15 1 1 0 = vL11_48 :=
  Dense.suffix (start := 48) (count := 12) qL11_60 pL11_48

private noncomputable def vL11_36 : Nat :=
  sevenBlock! L 2116 15 1 1 36 12 vL11_48

private theorem pL11_36 :
    Dense.pack ((L.drop 36).take 12) 2116 15 1 1 vL11_48 = vL11_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_36 : Dense.pack (L.drop 36) 2116 15 1 1 0 = vL11_36 :=
  Dense.suffix (start := 36) (count := 12) qL11_48 pL11_36

private noncomputable def vL11_24 : Nat :=
  sevenBlock! L 2116 15 1 1 24 12 vL11_36

private theorem pL11_24 :
    Dense.pack ((L.drop 24).take 12) 2116 15 1 1 vL11_36 = vL11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_24 : Dense.pack (L.drop 24) 2116 15 1 1 0 = vL11_24 :=
  Dense.suffix (start := 24) (count := 12) qL11_36 pL11_24

private noncomputable def vL11_12 : Nat :=
  sevenBlock! L 2116 15 1 1 12 12 vL11_24

private theorem pL11_12 :
    Dense.pack ((L.drop 12).take 12) 2116 15 1 1 vL11_24 = vL11_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_12 : Dense.pack (L.drop 12) 2116 15 1 1 0 = vL11_12 :=
  Dense.suffix (start := 12) (count := 12) qL11_24 pL11_12

private noncomputable def result11 : Nat :=
  sevenBlock! L 2116 15 1 1 0 12 vL11_12

private theorem pL11_0 :
    Dense.pack (L.take 12) 2116 15 1 1 vL11_12 = result11 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_0 : Dense.pack L 2116 15 1 1 0 = result11 :=
  Dense.first (count := 12) qL11_12 pL11_0

private noncomputable def vR11_120 : Nat :=
  sevenBlock! R 2116 15 1 1 120 6 0

private theorem qR11_120 : Dense.pack (R.drop 120) 2116 15 1 1 0 = vR11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR11_108 : Nat :=
  sevenBlock! R 2116 15 1 1 108 12 vR11_120

private theorem pR11_108 :
    Dense.pack ((R.drop 108).take 12) 2116 15 1 1 vR11_120 = vR11_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_108 : Dense.pack (R.drop 108) 2116 15 1 1 0 = vR11_108 :=
  Dense.suffix (start := 108) (count := 12) qR11_120 pR11_108

private noncomputable def vR11_96 : Nat :=
  sevenBlock! R 2116 15 1 1 96 12 vR11_108

private theorem pR11_96 :
    Dense.pack ((R.drop 96).take 12) 2116 15 1 1 vR11_108 = vR11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_96 : Dense.pack (R.drop 96) 2116 15 1 1 0 = vR11_96 :=
  Dense.suffix (start := 96) (count := 12) qR11_108 pR11_96

private noncomputable def vR11_84 : Nat :=
  sevenBlock! R 2116 15 1 1 84 12 vR11_96

private theorem pR11_84 :
    Dense.pack ((R.drop 84).take 12) 2116 15 1 1 vR11_96 = vR11_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_84 : Dense.pack (R.drop 84) 2116 15 1 1 0 = vR11_84 :=
  Dense.suffix (start := 84) (count := 12) qR11_96 pR11_84

private noncomputable def vR11_72 : Nat :=
  sevenBlock! R 2116 15 1 1 72 12 vR11_84

private theorem pR11_72 :
    Dense.pack ((R.drop 72).take 12) 2116 15 1 1 vR11_84 = vR11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_72 : Dense.pack (R.drop 72) 2116 15 1 1 0 = vR11_72 :=
  Dense.suffix (start := 72) (count := 12) qR11_84 pR11_72

private noncomputable def vR11_60 : Nat :=
  sevenBlock! R 2116 15 1 1 60 12 vR11_72

private theorem pR11_60 :
    Dense.pack ((R.drop 60).take 12) 2116 15 1 1 vR11_72 = vR11_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_60 : Dense.pack (R.drop 60) 2116 15 1 1 0 = vR11_60 :=
  Dense.suffix (start := 60) (count := 12) qR11_72 pR11_60

private noncomputable def vR11_48 : Nat :=
  sevenBlock! R 2116 15 1 1 48 12 vR11_60

private theorem pR11_48 :
    Dense.pack ((R.drop 48).take 12) 2116 15 1 1 vR11_60 = vR11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_48 : Dense.pack (R.drop 48) 2116 15 1 1 0 = vR11_48 :=
  Dense.suffix (start := 48) (count := 12) qR11_60 pR11_48

private noncomputable def vR11_36 : Nat :=
  sevenBlock! R 2116 15 1 1 36 12 vR11_48

private theorem pR11_36 :
    Dense.pack ((R.drop 36).take 12) 2116 15 1 1 vR11_48 = vR11_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_36 : Dense.pack (R.drop 36) 2116 15 1 1 0 = vR11_36 :=
  Dense.suffix (start := 36) (count := 12) qR11_48 pR11_36

private noncomputable def vR11_24 : Nat :=
  sevenBlock! R 2116 15 1 1 24 12 vR11_36

private theorem pR11_24 :
    Dense.pack ((R.drop 24).take 12) 2116 15 1 1 vR11_36 = vR11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_24 : Dense.pack (R.drop 24) 2116 15 1 1 0 = vR11_24 :=
  Dense.suffix (start := 24) (count := 12) qR11_36 pR11_24

private noncomputable def vR11_12 : Nat :=
  sevenBlock! R 2116 15 1 1 12 12 vR11_24

private theorem pR11_12 :
    Dense.pack ((R.drop 12).take 12) 2116 15 1 1 vR11_24 = vR11_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_12 : Dense.pack (R.drop 12) 2116 15 1 1 0 = vR11_12 :=
  Dense.suffix (start := 12) (count := 12) qR11_24 pR11_12

private theorem pR11_0 :
    Dense.pack (R.take 12) 2116 15 1 1 vR11_12 = result11 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_0 : Dense.pack R 2116 15 1 1 0 = result11 :=
  Dense.first (count := 12) qR11_12 pR11_0

private theorem check11 : Dense.widePack L 2116 15 1 1 0 = Dense.widePack R 2116 15 1 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL11_0,qR11_0]

private noncomputable def vL12_120 : Nat :=
  sevenBlock! L 2116 30 1 2 120 6 0

private theorem qL12_120 : Dense.pack (L.drop 120) 2116 30 1 2 0 = vL12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL12_112 : Nat :=
  sevenBlock! L 2116 30 1 2 112 8 vL12_120

private theorem pL12_112 :
    Dense.pack ((L.drop 112).take 8) 2116 30 1 2 vL12_120 = vL12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_112 : Dense.pack (L.drop 112) 2116 30 1 2 0 = vL12_112 :=
  Dense.suffix (start := 112) (count := 8) qL12_120 pL12_112

private noncomputable def vL12_104 : Nat :=
  sevenBlock! L 2116 30 1 2 104 8 vL12_112

private theorem pL12_104 :
    Dense.pack ((L.drop 104).take 8) 2116 30 1 2 vL12_112 = vL12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_104 : Dense.pack (L.drop 104) 2116 30 1 2 0 = vL12_104 :=
  Dense.suffix (start := 104) (count := 8) qL12_112 pL12_104

private noncomputable def vL12_96 : Nat :=
  sevenBlock! L 2116 30 1 2 96 8 vL12_104

private theorem pL12_96 :
    Dense.pack ((L.drop 96).take 8) 2116 30 1 2 vL12_104 = vL12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_96 : Dense.pack (L.drop 96) 2116 30 1 2 0 = vL12_96 :=
  Dense.suffix (start := 96) (count := 8) qL12_104 pL12_96

private noncomputable def vL12_88 : Nat :=
  sevenBlock! L 2116 30 1 2 88 8 vL12_96

private theorem pL12_88 :
    Dense.pack ((L.drop 88).take 8) 2116 30 1 2 vL12_96 = vL12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_88 : Dense.pack (L.drop 88) 2116 30 1 2 0 = vL12_88 :=
  Dense.suffix (start := 88) (count := 8) qL12_96 pL12_88

private noncomputable def vL12_80 : Nat :=
  sevenBlock! L 2116 30 1 2 80 8 vL12_88

private theorem pL12_80 :
    Dense.pack ((L.drop 80).take 8) 2116 30 1 2 vL12_88 = vL12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_80 : Dense.pack (L.drop 80) 2116 30 1 2 0 = vL12_80 :=
  Dense.suffix (start := 80) (count := 8) qL12_88 pL12_80

private noncomputable def vL12_72 : Nat :=
  sevenBlock! L 2116 30 1 2 72 8 vL12_80

private theorem pL12_72 :
    Dense.pack ((L.drop 72).take 8) 2116 30 1 2 vL12_80 = vL12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_72 : Dense.pack (L.drop 72) 2116 30 1 2 0 = vL12_72 :=
  Dense.suffix (start := 72) (count := 8) qL12_80 pL12_72

private noncomputable def vL12_64 : Nat :=
  sevenBlock! L 2116 30 1 2 64 8 vL12_72

private theorem pL12_64 :
    Dense.pack ((L.drop 64).take 8) 2116 30 1 2 vL12_72 = vL12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_64 : Dense.pack (L.drop 64) 2116 30 1 2 0 = vL12_64 :=
  Dense.suffix (start := 64) (count := 8) qL12_72 pL12_64

private noncomputable def vL12_56 : Nat :=
  sevenBlock! L 2116 30 1 2 56 8 vL12_64

private theorem pL12_56 :
    Dense.pack ((L.drop 56).take 8) 2116 30 1 2 vL12_64 = vL12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_56 : Dense.pack (L.drop 56) 2116 30 1 2 0 = vL12_56 :=
  Dense.suffix (start := 56) (count := 8) qL12_64 pL12_56

private noncomputable def vL12_48 : Nat :=
  sevenBlock! L 2116 30 1 2 48 8 vL12_56

private theorem pL12_48 :
    Dense.pack ((L.drop 48).take 8) 2116 30 1 2 vL12_56 = vL12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_48 : Dense.pack (L.drop 48) 2116 30 1 2 0 = vL12_48 :=
  Dense.suffix (start := 48) (count := 8) qL12_56 pL12_48

private noncomputable def vL12_40 : Nat :=
  sevenBlock! L 2116 30 1 2 40 8 vL12_48

private theorem pL12_40 :
    Dense.pack ((L.drop 40).take 8) 2116 30 1 2 vL12_48 = vL12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_40 : Dense.pack (L.drop 40) 2116 30 1 2 0 = vL12_40 :=
  Dense.suffix (start := 40) (count := 8) qL12_48 pL12_40

private noncomputable def vL12_32 : Nat :=
  sevenBlock! L 2116 30 1 2 32 8 vL12_40

private theorem pL12_32 :
    Dense.pack ((L.drop 32).take 8) 2116 30 1 2 vL12_40 = vL12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_32 : Dense.pack (L.drop 32) 2116 30 1 2 0 = vL12_32 :=
  Dense.suffix (start := 32) (count := 8) qL12_40 pL12_32

private noncomputable def vL12_24 : Nat :=
  sevenBlock! L 2116 30 1 2 24 8 vL12_32

private theorem pL12_24 :
    Dense.pack ((L.drop 24).take 8) 2116 30 1 2 vL12_32 = vL12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_24 : Dense.pack (L.drop 24) 2116 30 1 2 0 = vL12_24 :=
  Dense.suffix (start := 24) (count := 8) qL12_32 pL12_24

private noncomputable def vL12_16 : Nat :=
  sevenBlock! L 2116 30 1 2 16 8 vL12_24

private theorem pL12_16 :
    Dense.pack ((L.drop 16).take 8) 2116 30 1 2 vL12_24 = vL12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_16 : Dense.pack (L.drop 16) 2116 30 1 2 0 = vL12_16 :=
  Dense.suffix (start := 16) (count := 8) qL12_24 pL12_16

private noncomputable def vL12_8 : Nat :=
  sevenBlock! L 2116 30 1 2 8 8 vL12_16

private theorem pL12_8 :
    Dense.pack ((L.drop 8).take 8) 2116 30 1 2 vL12_16 = vL12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_8 : Dense.pack (L.drop 8) 2116 30 1 2 0 = vL12_8 :=
  Dense.suffix (start := 8) (count := 8) qL12_16 pL12_8

private noncomputable def result12 : Nat :=
  sevenBlock! L 2116 30 1 2 0 8 vL12_8

private theorem pL12_0 :
    Dense.pack (L.take 8) 2116 30 1 2 vL12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_0 : Dense.pack L 2116 30 1 2 0 = result12 :=
  Dense.first (count := 8) qL12_8 pL12_0

private noncomputable def vR12_120 : Nat :=
  sevenBlock! R 2116 30 1 2 120 6 0

private theorem qR12_120 : Dense.pack (R.drop 120) 2116 30 1 2 0 = vR12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR12_112 : Nat :=
  sevenBlock! R 2116 30 1 2 112 8 vR12_120

private theorem pR12_112 :
    Dense.pack ((R.drop 112).take 8) 2116 30 1 2 vR12_120 = vR12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_112 : Dense.pack (R.drop 112) 2116 30 1 2 0 = vR12_112 :=
  Dense.suffix (start := 112) (count := 8) qR12_120 pR12_112

private noncomputable def vR12_104 : Nat :=
  sevenBlock! R 2116 30 1 2 104 8 vR12_112

private theorem pR12_104 :
    Dense.pack ((R.drop 104).take 8) 2116 30 1 2 vR12_112 = vR12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_104 : Dense.pack (R.drop 104) 2116 30 1 2 0 = vR12_104 :=
  Dense.suffix (start := 104) (count := 8) qR12_112 pR12_104

private noncomputable def vR12_96 : Nat :=
  sevenBlock! R 2116 30 1 2 96 8 vR12_104

private theorem pR12_96 :
    Dense.pack ((R.drop 96).take 8) 2116 30 1 2 vR12_104 = vR12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_96 : Dense.pack (R.drop 96) 2116 30 1 2 0 = vR12_96 :=
  Dense.suffix (start := 96) (count := 8) qR12_104 pR12_96

private noncomputable def vR12_88 : Nat :=
  sevenBlock! R 2116 30 1 2 88 8 vR12_96

private theorem pR12_88 :
    Dense.pack ((R.drop 88).take 8) 2116 30 1 2 vR12_96 = vR12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_88 : Dense.pack (R.drop 88) 2116 30 1 2 0 = vR12_88 :=
  Dense.suffix (start := 88) (count := 8) qR12_96 pR12_88

private noncomputable def vR12_80 : Nat :=
  sevenBlock! R 2116 30 1 2 80 8 vR12_88

private theorem pR12_80 :
    Dense.pack ((R.drop 80).take 8) 2116 30 1 2 vR12_88 = vR12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_80 : Dense.pack (R.drop 80) 2116 30 1 2 0 = vR12_80 :=
  Dense.suffix (start := 80) (count := 8) qR12_88 pR12_80

private noncomputable def vR12_72 : Nat :=
  sevenBlock! R 2116 30 1 2 72 8 vR12_80

private theorem pR12_72 :
    Dense.pack ((R.drop 72).take 8) 2116 30 1 2 vR12_80 = vR12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_72 : Dense.pack (R.drop 72) 2116 30 1 2 0 = vR12_72 :=
  Dense.suffix (start := 72) (count := 8) qR12_80 pR12_72

private noncomputable def vR12_64 : Nat :=
  sevenBlock! R 2116 30 1 2 64 8 vR12_72

private theorem pR12_64 :
    Dense.pack ((R.drop 64).take 8) 2116 30 1 2 vR12_72 = vR12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_64 : Dense.pack (R.drop 64) 2116 30 1 2 0 = vR12_64 :=
  Dense.suffix (start := 64) (count := 8) qR12_72 pR12_64

private noncomputable def vR12_56 : Nat :=
  sevenBlock! R 2116 30 1 2 56 8 vR12_64

private theorem pR12_56 :
    Dense.pack ((R.drop 56).take 8) 2116 30 1 2 vR12_64 = vR12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_56 : Dense.pack (R.drop 56) 2116 30 1 2 0 = vR12_56 :=
  Dense.suffix (start := 56) (count := 8) qR12_64 pR12_56

private noncomputable def vR12_48 : Nat :=
  sevenBlock! R 2116 30 1 2 48 8 vR12_56

private theorem pR12_48 :
    Dense.pack ((R.drop 48).take 8) 2116 30 1 2 vR12_56 = vR12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_48 : Dense.pack (R.drop 48) 2116 30 1 2 0 = vR12_48 :=
  Dense.suffix (start := 48) (count := 8) qR12_56 pR12_48

private noncomputable def vR12_40 : Nat :=
  sevenBlock! R 2116 30 1 2 40 8 vR12_48

private theorem pR12_40 :
    Dense.pack ((R.drop 40).take 8) 2116 30 1 2 vR12_48 = vR12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_40 : Dense.pack (R.drop 40) 2116 30 1 2 0 = vR12_40 :=
  Dense.suffix (start := 40) (count := 8) qR12_48 pR12_40

private noncomputable def vR12_32 : Nat :=
  sevenBlock! R 2116 30 1 2 32 8 vR12_40

private theorem pR12_32 :
    Dense.pack ((R.drop 32).take 8) 2116 30 1 2 vR12_40 = vR12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_32 : Dense.pack (R.drop 32) 2116 30 1 2 0 = vR12_32 :=
  Dense.suffix (start := 32) (count := 8) qR12_40 pR12_32

private noncomputable def vR12_24 : Nat :=
  sevenBlock! R 2116 30 1 2 24 8 vR12_32

private theorem pR12_24 :
    Dense.pack ((R.drop 24).take 8) 2116 30 1 2 vR12_32 = vR12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_24 : Dense.pack (R.drop 24) 2116 30 1 2 0 = vR12_24 :=
  Dense.suffix (start := 24) (count := 8) qR12_32 pR12_24

private noncomputable def vR12_16 : Nat :=
  sevenBlock! R 2116 30 1 2 16 8 vR12_24

private theorem pR12_16 :
    Dense.pack ((R.drop 16).take 8) 2116 30 1 2 vR12_24 = vR12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_16 : Dense.pack (R.drop 16) 2116 30 1 2 0 = vR12_16 :=
  Dense.suffix (start := 16) (count := 8) qR12_24 pR12_16

private noncomputable def vR12_8 : Nat :=
  sevenBlock! R 2116 30 1 2 8 8 vR12_16

private theorem pR12_8 :
    Dense.pack ((R.drop 8).take 8) 2116 30 1 2 vR12_16 = vR12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_8 : Dense.pack (R.drop 8) 2116 30 1 2 0 = vR12_8 :=
  Dense.suffix (start := 8) (count := 8) qR12_16 pR12_8

private theorem pR12_0 :
    Dense.pack (R.take 8) 2116 30 1 2 vR12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_0 : Dense.pack R 2116 30 1 2 0 = result12 :=
  Dense.first (count := 8) qR12_8 pR12_0

private theorem check12 : Dense.widePack L 2116 30 1 2 0 = Dense.widePack R 2116 30 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL12_0,qR12_0]

private noncomputable def vL13_120 : Nat :=
  sevenBlock! L 2116 22 1 3 120 6 0

private theorem qL13_120 : Dense.pack (L.drop 120) 2116 22 1 3 0 = vL13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL13_112 : Nat :=
  sevenBlock! L 2116 22 1 3 112 8 vL13_120

private theorem pL13_112 :
    Dense.pack ((L.drop 112).take 8) 2116 22 1 3 vL13_120 = vL13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_112 : Dense.pack (L.drop 112) 2116 22 1 3 0 = vL13_112 :=
  Dense.suffix (start := 112) (count := 8) qL13_120 pL13_112

private noncomputable def vL13_104 : Nat :=
  sevenBlock! L 2116 22 1 3 104 8 vL13_112

private theorem pL13_104 :
    Dense.pack ((L.drop 104).take 8) 2116 22 1 3 vL13_112 = vL13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_104 : Dense.pack (L.drop 104) 2116 22 1 3 0 = vL13_104 :=
  Dense.suffix (start := 104) (count := 8) qL13_112 pL13_104

private noncomputable def vL13_96 : Nat :=
  sevenBlock! L 2116 22 1 3 96 8 vL13_104

private theorem pL13_96 :
    Dense.pack ((L.drop 96).take 8) 2116 22 1 3 vL13_104 = vL13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_96 : Dense.pack (L.drop 96) 2116 22 1 3 0 = vL13_96 :=
  Dense.suffix (start := 96) (count := 8) qL13_104 pL13_96

private noncomputable def vL13_88 : Nat :=
  sevenBlock! L 2116 22 1 3 88 8 vL13_96

private theorem pL13_88 :
    Dense.pack ((L.drop 88).take 8) 2116 22 1 3 vL13_96 = vL13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_88 : Dense.pack (L.drop 88) 2116 22 1 3 0 = vL13_88 :=
  Dense.suffix (start := 88) (count := 8) qL13_96 pL13_88

private noncomputable def vL13_80 : Nat :=
  sevenBlock! L 2116 22 1 3 80 8 vL13_88

private theorem pL13_80 :
    Dense.pack ((L.drop 80).take 8) 2116 22 1 3 vL13_88 = vL13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_80 : Dense.pack (L.drop 80) 2116 22 1 3 0 = vL13_80 :=
  Dense.suffix (start := 80) (count := 8) qL13_88 pL13_80

private noncomputable def vL13_72 : Nat :=
  sevenBlock! L 2116 22 1 3 72 8 vL13_80

private theorem pL13_72 :
    Dense.pack ((L.drop 72).take 8) 2116 22 1 3 vL13_80 = vL13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_72 : Dense.pack (L.drop 72) 2116 22 1 3 0 = vL13_72 :=
  Dense.suffix (start := 72) (count := 8) qL13_80 pL13_72

private noncomputable def vL13_64 : Nat :=
  sevenBlock! L 2116 22 1 3 64 8 vL13_72

private theorem pL13_64 :
    Dense.pack ((L.drop 64).take 8) 2116 22 1 3 vL13_72 = vL13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_64 : Dense.pack (L.drop 64) 2116 22 1 3 0 = vL13_64 :=
  Dense.suffix (start := 64) (count := 8) qL13_72 pL13_64

private noncomputable def vL13_56 : Nat :=
  sevenBlock! L 2116 22 1 3 56 8 vL13_64

private theorem pL13_56 :
    Dense.pack ((L.drop 56).take 8) 2116 22 1 3 vL13_64 = vL13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_56 : Dense.pack (L.drop 56) 2116 22 1 3 0 = vL13_56 :=
  Dense.suffix (start := 56) (count := 8) qL13_64 pL13_56

private noncomputable def vL13_48 : Nat :=
  sevenBlock! L 2116 22 1 3 48 8 vL13_56

private theorem pL13_48 :
    Dense.pack ((L.drop 48).take 8) 2116 22 1 3 vL13_56 = vL13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_48 : Dense.pack (L.drop 48) 2116 22 1 3 0 = vL13_48 :=
  Dense.suffix (start := 48) (count := 8) qL13_56 pL13_48

private noncomputable def vL13_40 : Nat :=
  sevenBlock! L 2116 22 1 3 40 8 vL13_48

private theorem pL13_40 :
    Dense.pack ((L.drop 40).take 8) 2116 22 1 3 vL13_48 = vL13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_40 : Dense.pack (L.drop 40) 2116 22 1 3 0 = vL13_40 :=
  Dense.suffix (start := 40) (count := 8) qL13_48 pL13_40

private noncomputable def vL13_32 : Nat :=
  sevenBlock! L 2116 22 1 3 32 8 vL13_40

private theorem pL13_32 :
    Dense.pack ((L.drop 32).take 8) 2116 22 1 3 vL13_40 = vL13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_32 : Dense.pack (L.drop 32) 2116 22 1 3 0 = vL13_32 :=
  Dense.suffix (start := 32) (count := 8) qL13_40 pL13_32

private noncomputable def vL13_24 : Nat :=
  sevenBlock! L 2116 22 1 3 24 8 vL13_32

private theorem pL13_24 :
    Dense.pack ((L.drop 24).take 8) 2116 22 1 3 vL13_32 = vL13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_24 : Dense.pack (L.drop 24) 2116 22 1 3 0 = vL13_24 :=
  Dense.suffix (start := 24) (count := 8) qL13_32 pL13_24

private noncomputable def vL13_16 : Nat :=
  sevenBlock! L 2116 22 1 3 16 8 vL13_24

private theorem pL13_16 :
    Dense.pack ((L.drop 16).take 8) 2116 22 1 3 vL13_24 = vL13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_16 : Dense.pack (L.drop 16) 2116 22 1 3 0 = vL13_16 :=
  Dense.suffix (start := 16) (count := 8) qL13_24 pL13_16

private noncomputable def vL13_8 : Nat :=
  sevenBlock! L 2116 22 1 3 8 8 vL13_16

private theorem pL13_8 :
    Dense.pack ((L.drop 8).take 8) 2116 22 1 3 vL13_16 = vL13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_8 : Dense.pack (L.drop 8) 2116 22 1 3 0 = vL13_8 :=
  Dense.suffix (start := 8) (count := 8) qL13_16 pL13_8

private noncomputable def result13 : Nat :=
  sevenBlock! L 2116 22 1 3 0 8 vL13_8

private theorem pL13_0 :
    Dense.pack (L.take 8) 2116 22 1 3 vL13_8 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_0 : Dense.pack L 2116 22 1 3 0 = result13 :=
  Dense.first (count := 8) qL13_8 pL13_0

private noncomputable def vR13_120 : Nat :=
  sevenBlock! R 2116 22 1 3 120 6 0

private theorem qR13_120 : Dense.pack (R.drop 120) 2116 22 1 3 0 = vR13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR13_112 : Nat :=
  sevenBlock! R 2116 22 1 3 112 8 vR13_120

private theorem pR13_112 :
    Dense.pack ((R.drop 112).take 8) 2116 22 1 3 vR13_120 = vR13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_112 : Dense.pack (R.drop 112) 2116 22 1 3 0 = vR13_112 :=
  Dense.suffix (start := 112) (count := 8) qR13_120 pR13_112

private noncomputable def vR13_104 : Nat :=
  sevenBlock! R 2116 22 1 3 104 8 vR13_112

private theorem pR13_104 :
    Dense.pack ((R.drop 104).take 8) 2116 22 1 3 vR13_112 = vR13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_104 : Dense.pack (R.drop 104) 2116 22 1 3 0 = vR13_104 :=
  Dense.suffix (start := 104) (count := 8) qR13_112 pR13_104

private noncomputable def vR13_96 : Nat :=
  sevenBlock! R 2116 22 1 3 96 8 vR13_104

private theorem pR13_96 :
    Dense.pack ((R.drop 96).take 8) 2116 22 1 3 vR13_104 = vR13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_96 : Dense.pack (R.drop 96) 2116 22 1 3 0 = vR13_96 :=
  Dense.suffix (start := 96) (count := 8) qR13_104 pR13_96

private noncomputable def vR13_88 : Nat :=
  sevenBlock! R 2116 22 1 3 88 8 vR13_96

private theorem pR13_88 :
    Dense.pack ((R.drop 88).take 8) 2116 22 1 3 vR13_96 = vR13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_88 : Dense.pack (R.drop 88) 2116 22 1 3 0 = vR13_88 :=
  Dense.suffix (start := 88) (count := 8) qR13_96 pR13_88

private noncomputable def vR13_80 : Nat :=
  sevenBlock! R 2116 22 1 3 80 8 vR13_88

private theorem pR13_80 :
    Dense.pack ((R.drop 80).take 8) 2116 22 1 3 vR13_88 = vR13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_80 : Dense.pack (R.drop 80) 2116 22 1 3 0 = vR13_80 :=
  Dense.suffix (start := 80) (count := 8) qR13_88 pR13_80

private noncomputable def vR13_72 : Nat :=
  sevenBlock! R 2116 22 1 3 72 8 vR13_80

private theorem pR13_72 :
    Dense.pack ((R.drop 72).take 8) 2116 22 1 3 vR13_80 = vR13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_72 : Dense.pack (R.drop 72) 2116 22 1 3 0 = vR13_72 :=
  Dense.suffix (start := 72) (count := 8) qR13_80 pR13_72

private noncomputable def vR13_64 : Nat :=
  sevenBlock! R 2116 22 1 3 64 8 vR13_72

private theorem pR13_64 :
    Dense.pack ((R.drop 64).take 8) 2116 22 1 3 vR13_72 = vR13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_64 : Dense.pack (R.drop 64) 2116 22 1 3 0 = vR13_64 :=
  Dense.suffix (start := 64) (count := 8) qR13_72 pR13_64

private noncomputable def vR13_56 : Nat :=
  sevenBlock! R 2116 22 1 3 56 8 vR13_64

private theorem pR13_56 :
    Dense.pack ((R.drop 56).take 8) 2116 22 1 3 vR13_64 = vR13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_56 : Dense.pack (R.drop 56) 2116 22 1 3 0 = vR13_56 :=
  Dense.suffix (start := 56) (count := 8) qR13_64 pR13_56

private noncomputable def vR13_48 : Nat :=
  sevenBlock! R 2116 22 1 3 48 8 vR13_56

private theorem pR13_48 :
    Dense.pack ((R.drop 48).take 8) 2116 22 1 3 vR13_56 = vR13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_48 : Dense.pack (R.drop 48) 2116 22 1 3 0 = vR13_48 :=
  Dense.suffix (start := 48) (count := 8) qR13_56 pR13_48

private noncomputable def vR13_40 : Nat :=
  sevenBlock! R 2116 22 1 3 40 8 vR13_48

private theorem pR13_40 :
    Dense.pack ((R.drop 40).take 8) 2116 22 1 3 vR13_48 = vR13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_40 : Dense.pack (R.drop 40) 2116 22 1 3 0 = vR13_40 :=
  Dense.suffix (start := 40) (count := 8) qR13_48 pR13_40

private noncomputable def vR13_32 : Nat :=
  sevenBlock! R 2116 22 1 3 32 8 vR13_40

private theorem pR13_32 :
    Dense.pack ((R.drop 32).take 8) 2116 22 1 3 vR13_40 = vR13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_32 : Dense.pack (R.drop 32) 2116 22 1 3 0 = vR13_32 :=
  Dense.suffix (start := 32) (count := 8) qR13_40 pR13_32

private noncomputable def vR13_24 : Nat :=
  sevenBlock! R 2116 22 1 3 24 8 vR13_32

private theorem pR13_24 :
    Dense.pack ((R.drop 24).take 8) 2116 22 1 3 vR13_32 = vR13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_24 : Dense.pack (R.drop 24) 2116 22 1 3 0 = vR13_24 :=
  Dense.suffix (start := 24) (count := 8) qR13_32 pR13_24

private noncomputable def vR13_16 : Nat :=
  sevenBlock! R 2116 22 1 3 16 8 vR13_24

private theorem pR13_16 :
    Dense.pack ((R.drop 16).take 8) 2116 22 1 3 vR13_24 = vR13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_16 : Dense.pack (R.drop 16) 2116 22 1 3 0 = vR13_16 :=
  Dense.suffix (start := 16) (count := 8) qR13_24 pR13_16

private noncomputable def vR13_8 : Nat :=
  sevenBlock! R 2116 22 1 3 8 8 vR13_16

private theorem pR13_8 :
    Dense.pack ((R.drop 8).take 8) 2116 22 1 3 vR13_16 = vR13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_8 : Dense.pack (R.drop 8) 2116 22 1 3 0 = vR13_8 :=
  Dense.suffix (start := 8) (count := 8) qR13_16 pR13_8

private theorem pR13_0 :
    Dense.pack (R.take 8) 2116 22 1 3 vR13_8 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_0 : Dense.pack R 2116 22 1 3 0 = result13 :=
  Dense.first (count := 8) qR13_8 pR13_0

private theorem check13 : Dense.widePack L 2116 22 1 3 0 = Dense.widePack R 2116 22 1 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL13_0,qR13_0]

private noncomputable def vL14_120 : Nat :=
  sevenBlock! L 2116 28 1 4 120 6 0

private theorem qL14_120 : Dense.pack (L.drop 120) 2116 28 1 4 0 = vL14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL14_112 : Nat :=
  sevenBlock! L 2116 28 1 4 112 8 vL14_120

private theorem pL14_112 :
    Dense.pack ((L.drop 112).take 8) 2116 28 1 4 vL14_120 = vL14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_112 : Dense.pack (L.drop 112) 2116 28 1 4 0 = vL14_112 :=
  Dense.suffix (start := 112) (count := 8) qL14_120 pL14_112

private noncomputable def vL14_104 : Nat :=
  sevenBlock! L 2116 28 1 4 104 8 vL14_112

private theorem pL14_104 :
    Dense.pack ((L.drop 104).take 8) 2116 28 1 4 vL14_112 = vL14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_104 : Dense.pack (L.drop 104) 2116 28 1 4 0 = vL14_104 :=
  Dense.suffix (start := 104) (count := 8) qL14_112 pL14_104

private noncomputable def vL14_96 : Nat :=
  sevenBlock! L 2116 28 1 4 96 8 vL14_104

private theorem pL14_96 :
    Dense.pack ((L.drop 96).take 8) 2116 28 1 4 vL14_104 = vL14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_96 : Dense.pack (L.drop 96) 2116 28 1 4 0 = vL14_96 :=
  Dense.suffix (start := 96) (count := 8) qL14_104 pL14_96

private noncomputable def vL14_88 : Nat :=
  sevenBlock! L 2116 28 1 4 88 8 vL14_96

private theorem pL14_88 :
    Dense.pack ((L.drop 88).take 8) 2116 28 1 4 vL14_96 = vL14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_88 : Dense.pack (L.drop 88) 2116 28 1 4 0 = vL14_88 :=
  Dense.suffix (start := 88) (count := 8) qL14_96 pL14_88

private noncomputable def vL14_80 : Nat :=
  sevenBlock! L 2116 28 1 4 80 8 vL14_88

private theorem pL14_80 :
    Dense.pack ((L.drop 80).take 8) 2116 28 1 4 vL14_88 = vL14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_80 : Dense.pack (L.drop 80) 2116 28 1 4 0 = vL14_80 :=
  Dense.suffix (start := 80) (count := 8) qL14_88 pL14_80

private noncomputable def vL14_72 : Nat :=
  sevenBlock! L 2116 28 1 4 72 8 vL14_80

private theorem pL14_72 :
    Dense.pack ((L.drop 72).take 8) 2116 28 1 4 vL14_80 = vL14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_72 : Dense.pack (L.drop 72) 2116 28 1 4 0 = vL14_72 :=
  Dense.suffix (start := 72) (count := 8) qL14_80 pL14_72

private noncomputable def vL14_64 : Nat :=
  sevenBlock! L 2116 28 1 4 64 8 vL14_72

private theorem pL14_64 :
    Dense.pack ((L.drop 64).take 8) 2116 28 1 4 vL14_72 = vL14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_64 : Dense.pack (L.drop 64) 2116 28 1 4 0 = vL14_64 :=
  Dense.suffix (start := 64) (count := 8) qL14_72 pL14_64

private noncomputable def vL14_56 : Nat :=
  sevenBlock! L 2116 28 1 4 56 8 vL14_64

private theorem pL14_56 :
    Dense.pack ((L.drop 56).take 8) 2116 28 1 4 vL14_64 = vL14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_56 : Dense.pack (L.drop 56) 2116 28 1 4 0 = vL14_56 :=
  Dense.suffix (start := 56) (count := 8) qL14_64 pL14_56

private noncomputable def vL14_48 : Nat :=
  sevenBlock! L 2116 28 1 4 48 8 vL14_56

private theorem pL14_48 :
    Dense.pack ((L.drop 48).take 8) 2116 28 1 4 vL14_56 = vL14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_48 : Dense.pack (L.drop 48) 2116 28 1 4 0 = vL14_48 :=
  Dense.suffix (start := 48) (count := 8) qL14_56 pL14_48

private noncomputable def vL14_40 : Nat :=
  sevenBlock! L 2116 28 1 4 40 8 vL14_48

private theorem pL14_40 :
    Dense.pack ((L.drop 40).take 8) 2116 28 1 4 vL14_48 = vL14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_40 : Dense.pack (L.drop 40) 2116 28 1 4 0 = vL14_40 :=
  Dense.suffix (start := 40) (count := 8) qL14_48 pL14_40

private noncomputable def vL14_32 : Nat :=
  sevenBlock! L 2116 28 1 4 32 8 vL14_40

private theorem pL14_32 :
    Dense.pack ((L.drop 32).take 8) 2116 28 1 4 vL14_40 = vL14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_32 : Dense.pack (L.drop 32) 2116 28 1 4 0 = vL14_32 :=
  Dense.suffix (start := 32) (count := 8) qL14_40 pL14_32

private noncomputable def vL14_24 : Nat :=
  sevenBlock! L 2116 28 1 4 24 8 vL14_32

private theorem pL14_24 :
    Dense.pack ((L.drop 24).take 8) 2116 28 1 4 vL14_32 = vL14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_24 : Dense.pack (L.drop 24) 2116 28 1 4 0 = vL14_24 :=
  Dense.suffix (start := 24) (count := 8) qL14_32 pL14_24

private noncomputable def vL14_16 : Nat :=
  sevenBlock! L 2116 28 1 4 16 8 vL14_24

private theorem pL14_16 :
    Dense.pack ((L.drop 16).take 8) 2116 28 1 4 vL14_24 = vL14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_16 : Dense.pack (L.drop 16) 2116 28 1 4 0 = vL14_16 :=
  Dense.suffix (start := 16) (count := 8) qL14_24 pL14_16

private noncomputable def vL14_8 : Nat :=
  sevenBlock! L 2116 28 1 4 8 8 vL14_16

private theorem pL14_8 :
    Dense.pack ((L.drop 8).take 8) 2116 28 1 4 vL14_16 = vL14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_8 : Dense.pack (L.drop 8) 2116 28 1 4 0 = vL14_8 :=
  Dense.suffix (start := 8) (count := 8) qL14_16 pL14_8

private noncomputable def result14 : Nat :=
  sevenBlock! L 2116 28 1 4 0 8 vL14_8

private theorem pL14_0 :
    Dense.pack (L.take 8) 2116 28 1 4 vL14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_0 : Dense.pack L 2116 28 1 4 0 = result14 :=
  Dense.first (count := 8) qL14_8 pL14_0

private noncomputable def vR14_120 : Nat :=
  sevenBlock! R 2116 28 1 4 120 6 0

private theorem qR14_120 : Dense.pack (R.drop 120) 2116 28 1 4 0 = vR14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR14_112 : Nat :=
  sevenBlock! R 2116 28 1 4 112 8 vR14_120

private theorem pR14_112 :
    Dense.pack ((R.drop 112).take 8) 2116 28 1 4 vR14_120 = vR14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_112 : Dense.pack (R.drop 112) 2116 28 1 4 0 = vR14_112 :=
  Dense.suffix (start := 112) (count := 8) qR14_120 pR14_112

private noncomputable def vR14_104 : Nat :=
  sevenBlock! R 2116 28 1 4 104 8 vR14_112

private theorem pR14_104 :
    Dense.pack ((R.drop 104).take 8) 2116 28 1 4 vR14_112 = vR14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_104 : Dense.pack (R.drop 104) 2116 28 1 4 0 = vR14_104 :=
  Dense.suffix (start := 104) (count := 8) qR14_112 pR14_104

private noncomputable def vR14_96 : Nat :=
  sevenBlock! R 2116 28 1 4 96 8 vR14_104

private theorem pR14_96 :
    Dense.pack ((R.drop 96).take 8) 2116 28 1 4 vR14_104 = vR14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_96 : Dense.pack (R.drop 96) 2116 28 1 4 0 = vR14_96 :=
  Dense.suffix (start := 96) (count := 8) qR14_104 pR14_96

private noncomputable def vR14_88 : Nat :=
  sevenBlock! R 2116 28 1 4 88 8 vR14_96

private theorem pR14_88 :
    Dense.pack ((R.drop 88).take 8) 2116 28 1 4 vR14_96 = vR14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_88 : Dense.pack (R.drop 88) 2116 28 1 4 0 = vR14_88 :=
  Dense.suffix (start := 88) (count := 8) qR14_96 pR14_88

private noncomputable def vR14_80 : Nat :=
  sevenBlock! R 2116 28 1 4 80 8 vR14_88

private theorem pR14_80 :
    Dense.pack ((R.drop 80).take 8) 2116 28 1 4 vR14_88 = vR14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_80 : Dense.pack (R.drop 80) 2116 28 1 4 0 = vR14_80 :=
  Dense.suffix (start := 80) (count := 8) qR14_88 pR14_80

private noncomputable def vR14_72 : Nat :=
  sevenBlock! R 2116 28 1 4 72 8 vR14_80

private theorem pR14_72 :
    Dense.pack ((R.drop 72).take 8) 2116 28 1 4 vR14_80 = vR14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_72 : Dense.pack (R.drop 72) 2116 28 1 4 0 = vR14_72 :=
  Dense.suffix (start := 72) (count := 8) qR14_80 pR14_72

private noncomputable def vR14_64 : Nat :=
  sevenBlock! R 2116 28 1 4 64 8 vR14_72

private theorem pR14_64 :
    Dense.pack ((R.drop 64).take 8) 2116 28 1 4 vR14_72 = vR14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_64 : Dense.pack (R.drop 64) 2116 28 1 4 0 = vR14_64 :=
  Dense.suffix (start := 64) (count := 8) qR14_72 pR14_64

private noncomputable def vR14_56 : Nat :=
  sevenBlock! R 2116 28 1 4 56 8 vR14_64

private theorem pR14_56 :
    Dense.pack ((R.drop 56).take 8) 2116 28 1 4 vR14_64 = vR14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_56 : Dense.pack (R.drop 56) 2116 28 1 4 0 = vR14_56 :=
  Dense.suffix (start := 56) (count := 8) qR14_64 pR14_56

private noncomputable def vR14_48 : Nat :=
  sevenBlock! R 2116 28 1 4 48 8 vR14_56

private theorem pR14_48 :
    Dense.pack ((R.drop 48).take 8) 2116 28 1 4 vR14_56 = vR14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_48 : Dense.pack (R.drop 48) 2116 28 1 4 0 = vR14_48 :=
  Dense.suffix (start := 48) (count := 8) qR14_56 pR14_48

private noncomputable def vR14_40 : Nat :=
  sevenBlock! R 2116 28 1 4 40 8 vR14_48

private theorem pR14_40 :
    Dense.pack ((R.drop 40).take 8) 2116 28 1 4 vR14_48 = vR14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_40 : Dense.pack (R.drop 40) 2116 28 1 4 0 = vR14_40 :=
  Dense.suffix (start := 40) (count := 8) qR14_48 pR14_40

private noncomputable def vR14_32 : Nat :=
  sevenBlock! R 2116 28 1 4 32 8 vR14_40

private theorem pR14_32 :
    Dense.pack ((R.drop 32).take 8) 2116 28 1 4 vR14_40 = vR14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_32 : Dense.pack (R.drop 32) 2116 28 1 4 0 = vR14_32 :=
  Dense.suffix (start := 32) (count := 8) qR14_40 pR14_32

private noncomputable def vR14_24 : Nat :=
  sevenBlock! R 2116 28 1 4 24 8 vR14_32

private theorem pR14_24 :
    Dense.pack ((R.drop 24).take 8) 2116 28 1 4 vR14_32 = vR14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_24 : Dense.pack (R.drop 24) 2116 28 1 4 0 = vR14_24 :=
  Dense.suffix (start := 24) (count := 8) qR14_32 pR14_24

private noncomputable def vR14_16 : Nat :=
  sevenBlock! R 2116 28 1 4 16 8 vR14_24

private theorem pR14_16 :
    Dense.pack ((R.drop 16).take 8) 2116 28 1 4 vR14_24 = vR14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_16 : Dense.pack (R.drop 16) 2116 28 1 4 0 = vR14_16 :=
  Dense.suffix (start := 16) (count := 8) qR14_24 pR14_16

private noncomputable def vR14_8 : Nat :=
  sevenBlock! R 2116 28 1 4 8 8 vR14_16

private theorem pR14_8 :
    Dense.pack ((R.drop 8).take 8) 2116 28 1 4 vR14_16 = vR14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_8 : Dense.pack (R.drop 8) 2116 28 1 4 0 = vR14_8 :=
  Dense.suffix (start := 8) (count := 8) qR14_16 pR14_8

private theorem pR14_0 :
    Dense.pack (R.take 8) 2116 28 1 4 vR14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_0 : Dense.pack R 2116 28 1 4 0 = result14 :=
  Dense.first (count := 8) qR14_8 pR14_0

private theorem check14 : Dense.widePack L 2116 28 1 4 0 = Dense.widePack R 2116 28 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL14_0,qR14_0]

private noncomputable def vL15_120 : Nat :=
  sevenBlock! L 2116 16 1 5 120 6 0

private theorem qL15_120 : Dense.pack (L.drop 120) 2116 16 1 5 0 = vL15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL15_108 : Nat :=
  sevenBlock! L 2116 16 1 5 108 12 vL15_120

private theorem pL15_108 :
    Dense.pack ((L.drop 108).take 12) 2116 16 1 5 vL15_120 = vL15_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_108 : Dense.pack (L.drop 108) 2116 16 1 5 0 = vL15_108 :=
  Dense.suffix (start := 108) (count := 12) qL15_120 pL15_108

private noncomputable def vL15_96 : Nat :=
  sevenBlock! L 2116 16 1 5 96 12 vL15_108

private theorem pL15_96 :
    Dense.pack ((L.drop 96).take 12) 2116 16 1 5 vL15_108 = vL15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_96 : Dense.pack (L.drop 96) 2116 16 1 5 0 = vL15_96 :=
  Dense.suffix (start := 96) (count := 12) qL15_108 pL15_96

private noncomputable def vL15_84 : Nat :=
  sevenBlock! L 2116 16 1 5 84 12 vL15_96

private theorem pL15_84 :
    Dense.pack ((L.drop 84).take 12) 2116 16 1 5 vL15_96 = vL15_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_84 : Dense.pack (L.drop 84) 2116 16 1 5 0 = vL15_84 :=
  Dense.suffix (start := 84) (count := 12) qL15_96 pL15_84

private noncomputable def vL15_72 : Nat :=
  sevenBlock! L 2116 16 1 5 72 12 vL15_84

private theorem pL15_72 :
    Dense.pack ((L.drop 72).take 12) 2116 16 1 5 vL15_84 = vL15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_72 : Dense.pack (L.drop 72) 2116 16 1 5 0 = vL15_72 :=
  Dense.suffix (start := 72) (count := 12) qL15_84 pL15_72

private noncomputable def vL15_60 : Nat :=
  sevenBlock! L 2116 16 1 5 60 12 vL15_72

private theorem pL15_60 :
    Dense.pack ((L.drop 60).take 12) 2116 16 1 5 vL15_72 = vL15_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_60 : Dense.pack (L.drop 60) 2116 16 1 5 0 = vL15_60 :=
  Dense.suffix (start := 60) (count := 12) qL15_72 pL15_60

private noncomputable def vL15_48 : Nat :=
  sevenBlock! L 2116 16 1 5 48 12 vL15_60

private theorem pL15_48 :
    Dense.pack ((L.drop 48).take 12) 2116 16 1 5 vL15_60 = vL15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_48 : Dense.pack (L.drop 48) 2116 16 1 5 0 = vL15_48 :=
  Dense.suffix (start := 48) (count := 12) qL15_60 pL15_48

private noncomputable def vL15_36 : Nat :=
  sevenBlock! L 2116 16 1 5 36 12 vL15_48

private theorem pL15_36 :
    Dense.pack ((L.drop 36).take 12) 2116 16 1 5 vL15_48 = vL15_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_36 : Dense.pack (L.drop 36) 2116 16 1 5 0 = vL15_36 :=
  Dense.suffix (start := 36) (count := 12) qL15_48 pL15_36

private noncomputable def vL15_24 : Nat :=
  sevenBlock! L 2116 16 1 5 24 12 vL15_36

private theorem pL15_24 :
    Dense.pack ((L.drop 24).take 12) 2116 16 1 5 vL15_36 = vL15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_24 : Dense.pack (L.drop 24) 2116 16 1 5 0 = vL15_24 :=
  Dense.suffix (start := 24) (count := 12) qL15_36 pL15_24

private noncomputable def vL15_12 : Nat :=
  sevenBlock! L 2116 16 1 5 12 12 vL15_24

private theorem pL15_12 :
    Dense.pack ((L.drop 12).take 12) 2116 16 1 5 vL15_24 = vL15_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_12 : Dense.pack (L.drop 12) 2116 16 1 5 0 = vL15_12 :=
  Dense.suffix (start := 12) (count := 12) qL15_24 pL15_12

private noncomputable def result15 : Nat :=
  sevenBlock! L 2116 16 1 5 0 12 vL15_12

private theorem pL15_0 :
    Dense.pack (L.take 12) 2116 16 1 5 vL15_12 = result15 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_0 : Dense.pack L 2116 16 1 5 0 = result15 :=
  Dense.first (count := 12) qL15_12 pL15_0

private noncomputable def vR15_120 : Nat :=
  sevenBlock! R 2116 16 1 5 120 6 0

private theorem qR15_120 : Dense.pack (R.drop 120) 2116 16 1 5 0 = vR15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR15_108 : Nat :=
  sevenBlock! R 2116 16 1 5 108 12 vR15_120

private theorem pR15_108 :
    Dense.pack ((R.drop 108).take 12) 2116 16 1 5 vR15_120 = vR15_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_108 : Dense.pack (R.drop 108) 2116 16 1 5 0 = vR15_108 :=
  Dense.suffix (start := 108) (count := 12) qR15_120 pR15_108

private noncomputable def vR15_96 : Nat :=
  sevenBlock! R 2116 16 1 5 96 12 vR15_108

private theorem pR15_96 :
    Dense.pack ((R.drop 96).take 12) 2116 16 1 5 vR15_108 = vR15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_96 : Dense.pack (R.drop 96) 2116 16 1 5 0 = vR15_96 :=
  Dense.suffix (start := 96) (count := 12) qR15_108 pR15_96

private noncomputable def vR15_84 : Nat :=
  sevenBlock! R 2116 16 1 5 84 12 vR15_96

private theorem pR15_84 :
    Dense.pack ((R.drop 84).take 12) 2116 16 1 5 vR15_96 = vR15_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_84 : Dense.pack (R.drop 84) 2116 16 1 5 0 = vR15_84 :=
  Dense.suffix (start := 84) (count := 12) qR15_96 pR15_84

private noncomputable def vR15_72 : Nat :=
  sevenBlock! R 2116 16 1 5 72 12 vR15_84

private theorem pR15_72 :
    Dense.pack ((R.drop 72).take 12) 2116 16 1 5 vR15_84 = vR15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_72 : Dense.pack (R.drop 72) 2116 16 1 5 0 = vR15_72 :=
  Dense.suffix (start := 72) (count := 12) qR15_84 pR15_72

private noncomputable def vR15_60 : Nat :=
  sevenBlock! R 2116 16 1 5 60 12 vR15_72

private theorem pR15_60 :
    Dense.pack ((R.drop 60).take 12) 2116 16 1 5 vR15_72 = vR15_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_60 : Dense.pack (R.drop 60) 2116 16 1 5 0 = vR15_60 :=
  Dense.suffix (start := 60) (count := 12) qR15_72 pR15_60

private noncomputable def vR15_48 : Nat :=
  sevenBlock! R 2116 16 1 5 48 12 vR15_60

private theorem pR15_48 :
    Dense.pack ((R.drop 48).take 12) 2116 16 1 5 vR15_60 = vR15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_48 : Dense.pack (R.drop 48) 2116 16 1 5 0 = vR15_48 :=
  Dense.suffix (start := 48) (count := 12) qR15_60 pR15_48

private noncomputable def vR15_36 : Nat :=
  sevenBlock! R 2116 16 1 5 36 12 vR15_48

private theorem pR15_36 :
    Dense.pack ((R.drop 36).take 12) 2116 16 1 5 vR15_48 = vR15_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_36 : Dense.pack (R.drop 36) 2116 16 1 5 0 = vR15_36 :=
  Dense.suffix (start := 36) (count := 12) qR15_48 pR15_36

private noncomputable def vR15_24 : Nat :=
  sevenBlock! R 2116 16 1 5 24 12 vR15_36

private theorem pR15_24 :
    Dense.pack ((R.drop 24).take 12) 2116 16 1 5 vR15_36 = vR15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_24 : Dense.pack (R.drop 24) 2116 16 1 5 0 = vR15_24 :=
  Dense.suffix (start := 24) (count := 12) qR15_36 pR15_24

private noncomputable def vR15_12 : Nat :=
  sevenBlock! R 2116 16 1 5 12 12 vR15_24

private theorem pR15_12 :
    Dense.pack ((R.drop 12).take 12) 2116 16 1 5 vR15_24 = vR15_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_12 : Dense.pack (R.drop 12) 2116 16 1 5 0 = vR15_12 :=
  Dense.suffix (start := 12) (count := 12) qR15_24 pR15_12

private theorem pR15_0 :
    Dense.pack (R.take 12) 2116 16 1 5 vR15_12 = result15 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_0 : Dense.pack R 2116 16 1 5 0 = result15 :=
  Dense.first (count := 12) qR15_12 pR15_0

private theorem check15 : Dense.widePack L 2116 16 1 5 0 = Dense.widePack R 2116 16 1 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL15_0,qR15_0]

theorem rowA1 : Signed.testRow L R 2116 m axis 1 = true := by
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
  · exact Or.inl (by decide)

end Erdos699.Peaks.Eight.Seven2071.P125
