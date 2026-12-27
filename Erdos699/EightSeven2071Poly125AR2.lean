module

public import Erdos699.EightSeven2071Poly125AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071.P125
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL20_120 : Nat :=
  sevenBlock! L 2116 15 2 0 120 6 0

private theorem qL20_120 : Dense.pack (L.drop 120) 2116 15 2 0 0 = vL20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL20_108 : Nat :=
  sevenBlock! L 2116 15 2 0 108 12 vL20_120

private theorem pL20_108 :
    Dense.pack ((L.drop 108).take 12) 2116 15 2 0 vL20_120 = vL20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_108 : Dense.pack (L.drop 108) 2116 15 2 0 0 = vL20_108 :=
  Dense.suffix (start := 108) (count := 12) qL20_120 pL20_108

private noncomputable def vL20_96 : Nat :=
  sevenBlock! L 2116 15 2 0 96 12 vL20_108

private theorem pL20_96 :
    Dense.pack ((L.drop 96).take 12) 2116 15 2 0 vL20_108 = vL20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_96 : Dense.pack (L.drop 96) 2116 15 2 0 0 = vL20_96 :=
  Dense.suffix (start := 96) (count := 12) qL20_108 pL20_96

private noncomputable def vL20_84 : Nat :=
  sevenBlock! L 2116 15 2 0 84 12 vL20_96

private theorem pL20_84 :
    Dense.pack ((L.drop 84).take 12) 2116 15 2 0 vL20_96 = vL20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_84 : Dense.pack (L.drop 84) 2116 15 2 0 0 = vL20_84 :=
  Dense.suffix (start := 84) (count := 12) qL20_96 pL20_84

private noncomputable def vL20_72 : Nat :=
  sevenBlock! L 2116 15 2 0 72 12 vL20_84

private theorem pL20_72 :
    Dense.pack ((L.drop 72).take 12) 2116 15 2 0 vL20_84 = vL20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_72 : Dense.pack (L.drop 72) 2116 15 2 0 0 = vL20_72 :=
  Dense.suffix (start := 72) (count := 12) qL20_84 pL20_72

private noncomputable def vL20_60 : Nat :=
  sevenBlock! L 2116 15 2 0 60 12 vL20_72

private theorem pL20_60 :
    Dense.pack ((L.drop 60).take 12) 2116 15 2 0 vL20_72 = vL20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_60 : Dense.pack (L.drop 60) 2116 15 2 0 0 = vL20_60 :=
  Dense.suffix (start := 60) (count := 12) qL20_72 pL20_60

private noncomputable def vL20_48 : Nat :=
  sevenBlock! L 2116 15 2 0 48 12 vL20_60

private theorem pL20_48 :
    Dense.pack ((L.drop 48).take 12) 2116 15 2 0 vL20_60 = vL20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_48 : Dense.pack (L.drop 48) 2116 15 2 0 0 = vL20_48 :=
  Dense.suffix (start := 48) (count := 12) qL20_60 pL20_48

private noncomputable def vL20_36 : Nat :=
  sevenBlock! L 2116 15 2 0 36 12 vL20_48

private theorem pL20_36 :
    Dense.pack ((L.drop 36).take 12) 2116 15 2 0 vL20_48 = vL20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_36 : Dense.pack (L.drop 36) 2116 15 2 0 0 = vL20_36 :=
  Dense.suffix (start := 36) (count := 12) qL20_48 pL20_36

private noncomputable def vL20_24 : Nat :=
  sevenBlock! L 2116 15 2 0 24 12 vL20_36

private theorem pL20_24 :
    Dense.pack ((L.drop 24).take 12) 2116 15 2 0 vL20_36 = vL20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_24 : Dense.pack (L.drop 24) 2116 15 2 0 0 = vL20_24 :=
  Dense.suffix (start := 24) (count := 12) qL20_36 pL20_24

private noncomputable def vL20_12 : Nat :=
  sevenBlock! L 2116 15 2 0 12 12 vL20_24

private theorem pL20_12 :
    Dense.pack ((L.drop 12).take 12) 2116 15 2 0 vL20_24 = vL20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_12 : Dense.pack (L.drop 12) 2116 15 2 0 0 = vL20_12 :=
  Dense.suffix (start := 12) (count := 12) qL20_24 pL20_12

private noncomputable def result20 : Nat :=
  sevenBlock! L 2116 15 2 0 0 12 vL20_12

private theorem pL20_0 :
    Dense.pack (L.take 12) 2116 15 2 0 vL20_12 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_0 : Dense.pack L 2116 15 2 0 0 = result20 :=
  Dense.first (count := 12) qL20_12 pL20_0

private noncomputable def vR20_120 : Nat :=
  sevenBlock! R 2116 15 2 0 120 6 0

private theorem qR20_120 : Dense.pack (R.drop 120) 2116 15 2 0 0 = vR20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR20_108 : Nat :=
  sevenBlock! R 2116 15 2 0 108 12 vR20_120

private theorem pR20_108 :
    Dense.pack ((R.drop 108).take 12) 2116 15 2 0 vR20_120 = vR20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_108 : Dense.pack (R.drop 108) 2116 15 2 0 0 = vR20_108 :=
  Dense.suffix (start := 108) (count := 12) qR20_120 pR20_108

private noncomputable def vR20_96 : Nat :=
  sevenBlock! R 2116 15 2 0 96 12 vR20_108

private theorem pR20_96 :
    Dense.pack ((R.drop 96).take 12) 2116 15 2 0 vR20_108 = vR20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_96 : Dense.pack (R.drop 96) 2116 15 2 0 0 = vR20_96 :=
  Dense.suffix (start := 96) (count := 12) qR20_108 pR20_96

private noncomputable def vR20_84 : Nat :=
  sevenBlock! R 2116 15 2 0 84 12 vR20_96

private theorem pR20_84 :
    Dense.pack ((R.drop 84).take 12) 2116 15 2 0 vR20_96 = vR20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_84 : Dense.pack (R.drop 84) 2116 15 2 0 0 = vR20_84 :=
  Dense.suffix (start := 84) (count := 12) qR20_96 pR20_84

private noncomputable def vR20_72 : Nat :=
  sevenBlock! R 2116 15 2 0 72 12 vR20_84

private theorem pR20_72 :
    Dense.pack ((R.drop 72).take 12) 2116 15 2 0 vR20_84 = vR20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_72 : Dense.pack (R.drop 72) 2116 15 2 0 0 = vR20_72 :=
  Dense.suffix (start := 72) (count := 12) qR20_84 pR20_72

private noncomputable def vR20_60 : Nat :=
  sevenBlock! R 2116 15 2 0 60 12 vR20_72

private theorem pR20_60 :
    Dense.pack ((R.drop 60).take 12) 2116 15 2 0 vR20_72 = vR20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_60 : Dense.pack (R.drop 60) 2116 15 2 0 0 = vR20_60 :=
  Dense.suffix (start := 60) (count := 12) qR20_72 pR20_60

private noncomputable def vR20_48 : Nat :=
  sevenBlock! R 2116 15 2 0 48 12 vR20_60

private theorem pR20_48 :
    Dense.pack ((R.drop 48).take 12) 2116 15 2 0 vR20_60 = vR20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_48 : Dense.pack (R.drop 48) 2116 15 2 0 0 = vR20_48 :=
  Dense.suffix (start := 48) (count := 12) qR20_60 pR20_48

private noncomputable def vR20_36 : Nat :=
  sevenBlock! R 2116 15 2 0 36 12 vR20_48

private theorem pR20_36 :
    Dense.pack ((R.drop 36).take 12) 2116 15 2 0 vR20_48 = vR20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_36 : Dense.pack (R.drop 36) 2116 15 2 0 0 = vR20_36 :=
  Dense.suffix (start := 36) (count := 12) qR20_48 pR20_36

private noncomputable def vR20_24 : Nat :=
  sevenBlock! R 2116 15 2 0 24 12 vR20_36

private theorem pR20_24 :
    Dense.pack ((R.drop 24).take 12) 2116 15 2 0 vR20_36 = vR20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_24 : Dense.pack (R.drop 24) 2116 15 2 0 0 = vR20_24 :=
  Dense.suffix (start := 24) (count := 12) qR20_36 pR20_24

private noncomputable def vR20_12 : Nat :=
  sevenBlock! R 2116 15 2 0 12 12 vR20_24

private theorem pR20_12 :
    Dense.pack ((R.drop 12).take 12) 2116 15 2 0 vR20_24 = vR20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_12 : Dense.pack (R.drop 12) 2116 15 2 0 0 = vR20_12 :=
  Dense.suffix (start := 12) (count := 12) qR20_24 pR20_12

private theorem pR20_0 :
    Dense.pack (R.take 12) 2116 15 2 0 vR20_12 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_0 : Dense.pack R 2116 15 2 0 0 = result20 :=
  Dense.first (count := 12) qR20_12 pR20_0

private theorem check20 : Dense.widePack L 2116 15 2 0 0 = Dense.widePack R 2116 15 2 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL20_0,qR20_0]

private noncomputable def vL21_120 : Nat :=
  sevenBlock! L 2116 30 2 1 120 6 0

private theorem qL21_120 : Dense.pack (L.drop 120) 2116 30 2 1 0 = vL21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL21_112 : Nat :=
  sevenBlock! L 2116 30 2 1 112 8 vL21_120

private theorem pL21_112 :
    Dense.pack ((L.drop 112).take 8) 2116 30 2 1 vL21_120 = vL21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_112 : Dense.pack (L.drop 112) 2116 30 2 1 0 = vL21_112 :=
  Dense.suffix (start := 112) (count := 8) qL21_120 pL21_112

private noncomputable def vL21_104 : Nat :=
  sevenBlock! L 2116 30 2 1 104 8 vL21_112

private theorem pL21_104 :
    Dense.pack ((L.drop 104).take 8) 2116 30 2 1 vL21_112 = vL21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_104 : Dense.pack (L.drop 104) 2116 30 2 1 0 = vL21_104 :=
  Dense.suffix (start := 104) (count := 8) qL21_112 pL21_104

private noncomputable def vL21_96 : Nat :=
  sevenBlock! L 2116 30 2 1 96 8 vL21_104

private theorem pL21_96 :
    Dense.pack ((L.drop 96).take 8) 2116 30 2 1 vL21_104 = vL21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_96 : Dense.pack (L.drop 96) 2116 30 2 1 0 = vL21_96 :=
  Dense.suffix (start := 96) (count := 8) qL21_104 pL21_96

private noncomputable def vL21_88 : Nat :=
  sevenBlock! L 2116 30 2 1 88 8 vL21_96

private theorem pL21_88 :
    Dense.pack ((L.drop 88).take 8) 2116 30 2 1 vL21_96 = vL21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_88 : Dense.pack (L.drop 88) 2116 30 2 1 0 = vL21_88 :=
  Dense.suffix (start := 88) (count := 8) qL21_96 pL21_88

private noncomputable def vL21_80 : Nat :=
  sevenBlock! L 2116 30 2 1 80 8 vL21_88

private theorem pL21_80 :
    Dense.pack ((L.drop 80).take 8) 2116 30 2 1 vL21_88 = vL21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_80 : Dense.pack (L.drop 80) 2116 30 2 1 0 = vL21_80 :=
  Dense.suffix (start := 80) (count := 8) qL21_88 pL21_80

private noncomputable def vL21_72 : Nat :=
  sevenBlock! L 2116 30 2 1 72 8 vL21_80

private theorem pL21_72 :
    Dense.pack ((L.drop 72).take 8) 2116 30 2 1 vL21_80 = vL21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_72 : Dense.pack (L.drop 72) 2116 30 2 1 0 = vL21_72 :=
  Dense.suffix (start := 72) (count := 8) qL21_80 pL21_72

private noncomputable def vL21_64 : Nat :=
  sevenBlock! L 2116 30 2 1 64 8 vL21_72

private theorem pL21_64 :
    Dense.pack ((L.drop 64).take 8) 2116 30 2 1 vL21_72 = vL21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_64 : Dense.pack (L.drop 64) 2116 30 2 1 0 = vL21_64 :=
  Dense.suffix (start := 64) (count := 8) qL21_72 pL21_64

private noncomputable def vL21_56 : Nat :=
  sevenBlock! L 2116 30 2 1 56 8 vL21_64

private theorem pL21_56 :
    Dense.pack ((L.drop 56).take 8) 2116 30 2 1 vL21_64 = vL21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_56 : Dense.pack (L.drop 56) 2116 30 2 1 0 = vL21_56 :=
  Dense.suffix (start := 56) (count := 8) qL21_64 pL21_56

private noncomputable def vL21_48 : Nat :=
  sevenBlock! L 2116 30 2 1 48 8 vL21_56

private theorem pL21_48 :
    Dense.pack ((L.drop 48).take 8) 2116 30 2 1 vL21_56 = vL21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_48 : Dense.pack (L.drop 48) 2116 30 2 1 0 = vL21_48 :=
  Dense.suffix (start := 48) (count := 8) qL21_56 pL21_48

private noncomputable def vL21_40 : Nat :=
  sevenBlock! L 2116 30 2 1 40 8 vL21_48

private theorem pL21_40 :
    Dense.pack ((L.drop 40).take 8) 2116 30 2 1 vL21_48 = vL21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_40 : Dense.pack (L.drop 40) 2116 30 2 1 0 = vL21_40 :=
  Dense.suffix (start := 40) (count := 8) qL21_48 pL21_40

private noncomputable def vL21_32 : Nat :=
  sevenBlock! L 2116 30 2 1 32 8 vL21_40

private theorem pL21_32 :
    Dense.pack ((L.drop 32).take 8) 2116 30 2 1 vL21_40 = vL21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_32 : Dense.pack (L.drop 32) 2116 30 2 1 0 = vL21_32 :=
  Dense.suffix (start := 32) (count := 8) qL21_40 pL21_32

private noncomputable def vL21_24 : Nat :=
  sevenBlock! L 2116 30 2 1 24 8 vL21_32

private theorem pL21_24 :
    Dense.pack ((L.drop 24).take 8) 2116 30 2 1 vL21_32 = vL21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_24 : Dense.pack (L.drop 24) 2116 30 2 1 0 = vL21_24 :=
  Dense.suffix (start := 24) (count := 8) qL21_32 pL21_24

private noncomputable def vL21_16 : Nat :=
  sevenBlock! L 2116 30 2 1 16 8 vL21_24

private theorem pL21_16 :
    Dense.pack ((L.drop 16).take 8) 2116 30 2 1 vL21_24 = vL21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_16 : Dense.pack (L.drop 16) 2116 30 2 1 0 = vL21_16 :=
  Dense.suffix (start := 16) (count := 8) qL21_24 pL21_16

private noncomputable def vL21_8 : Nat :=
  sevenBlock! L 2116 30 2 1 8 8 vL21_16

private theorem pL21_8 :
    Dense.pack ((L.drop 8).take 8) 2116 30 2 1 vL21_16 = vL21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_8 : Dense.pack (L.drop 8) 2116 30 2 1 0 = vL21_8 :=
  Dense.suffix (start := 8) (count := 8) qL21_16 pL21_8

private noncomputable def result21 : Nat :=
  sevenBlock! L 2116 30 2 1 0 8 vL21_8

private theorem pL21_0 :
    Dense.pack (L.take 8) 2116 30 2 1 vL21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_0 : Dense.pack L 2116 30 2 1 0 = result21 :=
  Dense.first (count := 8) qL21_8 pL21_0

private noncomputable def vR21_120 : Nat :=
  sevenBlock! R 2116 30 2 1 120 6 0

private theorem qR21_120 : Dense.pack (R.drop 120) 2116 30 2 1 0 = vR21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR21_112 : Nat :=
  sevenBlock! R 2116 30 2 1 112 8 vR21_120

private theorem pR21_112 :
    Dense.pack ((R.drop 112).take 8) 2116 30 2 1 vR21_120 = vR21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_112 : Dense.pack (R.drop 112) 2116 30 2 1 0 = vR21_112 :=
  Dense.suffix (start := 112) (count := 8) qR21_120 pR21_112

private noncomputable def vR21_104 : Nat :=
  sevenBlock! R 2116 30 2 1 104 8 vR21_112

private theorem pR21_104 :
    Dense.pack ((R.drop 104).take 8) 2116 30 2 1 vR21_112 = vR21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_104 : Dense.pack (R.drop 104) 2116 30 2 1 0 = vR21_104 :=
  Dense.suffix (start := 104) (count := 8) qR21_112 pR21_104

private noncomputable def vR21_96 : Nat :=
  sevenBlock! R 2116 30 2 1 96 8 vR21_104

private theorem pR21_96 :
    Dense.pack ((R.drop 96).take 8) 2116 30 2 1 vR21_104 = vR21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_96 : Dense.pack (R.drop 96) 2116 30 2 1 0 = vR21_96 :=
  Dense.suffix (start := 96) (count := 8) qR21_104 pR21_96

private noncomputable def vR21_88 : Nat :=
  sevenBlock! R 2116 30 2 1 88 8 vR21_96

private theorem pR21_88 :
    Dense.pack ((R.drop 88).take 8) 2116 30 2 1 vR21_96 = vR21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_88 : Dense.pack (R.drop 88) 2116 30 2 1 0 = vR21_88 :=
  Dense.suffix (start := 88) (count := 8) qR21_96 pR21_88

private noncomputable def vR21_80 : Nat :=
  sevenBlock! R 2116 30 2 1 80 8 vR21_88

private theorem pR21_80 :
    Dense.pack ((R.drop 80).take 8) 2116 30 2 1 vR21_88 = vR21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_80 : Dense.pack (R.drop 80) 2116 30 2 1 0 = vR21_80 :=
  Dense.suffix (start := 80) (count := 8) qR21_88 pR21_80

private noncomputable def vR21_72 : Nat :=
  sevenBlock! R 2116 30 2 1 72 8 vR21_80

private theorem pR21_72 :
    Dense.pack ((R.drop 72).take 8) 2116 30 2 1 vR21_80 = vR21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_72 : Dense.pack (R.drop 72) 2116 30 2 1 0 = vR21_72 :=
  Dense.suffix (start := 72) (count := 8) qR21_80 pR21_72

private noncomputable def vR21_64 : Nat :=
  sevenBlock! R 2116 30 2 1 64 8 vR21_72

private theorem pR21_64 :
    Dense.pack ((R.drop 64).take 8) 2116 30 2 1 vR21_72 = vR21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_64 : Dense.pack (R.drop 64) 2116 30 2 1 0 = vR21_64 :=
  Dense.suffix (start := 64) (count := 8) qR21_72 pR21_64

private noncomputable def vR21_56 : Nat :=
  sevenBlock! R 2116 30 2 1 56 8 vR21_64

private theorem pR21_56 :
    Dense.pack ((R.drop 56).take 8) 2116 30 2 1 vR21_64 = vR21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_56 : Dense.pack (R.drop 56) 2116 30 2 1 0 = vR21_56 :=
  Dense.suffix (start := 56) (count := 8) qR21_64 pR21_56

private noncomputable def vR21_48 : Nat :=
  sevenBlock! R 2116 30 2 1 48 8 vR21_56

private theorem pR21_48 :
    Dense.pack ((R.drop 48).take 8) 2116 30 2 1 vR21_56 = vR21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_48 : Dense.pack (R.drop 48) 2116 30 2 1 0 = vR21_48 :=
  Dense.suffix (start := 48) (count := 8) qR21_56 pR21_48

private noncomputable def vR21_40 : Nat :=
  sevenBlock! R 2116 30 2 1 40 8 vR21_48

private theorem pR21_40 :
    Dense.pack ((R.drop 40).take 8) 2116 30 2 1 vR21_48 = vR21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_40 : Dense.pack (R.drop 40) 2116 30 2 1 0 = vR21_40 :=
  Dense.suffix (start := 40) (count := 8) qR21_48 pR21_40

private noncomputable def vR21_32 : Nat :=
  sevenBlock! R 2116 30 2 1 32 8 vR21_40

private theorem pR21_32 :
    Dense.pack ((R.drop 32).take 8) 2116 30 2 1 vR21_40 = vR21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_32 : Dense.pack (R.drop 32) 2116 30 2 1 0 = vR21_32 :=
  Dense.suffix (start := 32) (count := 8) qR21_40 pR21_32

private noncomputable def vR21_24 : Nat :=
  sevenBlock! R 2116 30 2 1 24 8 vR21_32

private theorem pR21_24 :
    Dense.pack ((R.drop 24).take 8) 2116 30 2 1 vR21_32 = vR21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_24 : Dense.pack (R.drop 24) 2116 30 2 1 0 = vR21_24 :=
  Dense.suffix (start := 24) (count := 8) qR21_32 pR21_24

private noncomputable def vR21_16 : Nat :=
  sevenBlock! R 2116 30 2 1 16 8 vR21_24

private theorem pR21_16 :
    Dense.pack ((R.drop 16).take 8) 2116 30 2 1 vR21_24 = vR21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_16 : Dense.pack (R.drop 16) 2116 30 2 1 0 = vR21_16 :=
  Dense.suffix (start := 16) (count := 8) qR21_24 pR21_16

private noncomputable def vR21_8 : Nat :=
  sevenBlock! R 2116 30 2 1 8 8 vR21_16

private theorem pR21_8 :
    Dense.pack ((R.drop 8).take 8) 2116 30 2 1 vR21_16 = vR21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_8 : Dense.pack (R.drop 8) 2116 30 2 1 0 = vR21_8 :=
  Dense.suffix (start := 8) (count := 8) qR21_16 pR21_8

private theorem pR21_0 :
    Dense.pack (R.take 8) 2116 30 2 1 vR21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_0 : Dense.pack R 2116 30 2 1 0 = result21 :=
  Dense.first (count := 8) qR21_8 pR21_0

private theorem check21 : Dense.widePack L 2116 30 2 1 0 = Dense.widePack R 2116 30 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL21_0,qR21_0]

private noncomputable def vL22_120 : Nat :=
  sevenBlock! L 2116 20 2 2 120 6 0

private theorem qL22_120 : Dense.pack (L.drop 120) 2116 20 2 2 0 = vL22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL22_108 : Nat :=
  sevenBlock! L 2116 20 2 2 108 12 vL22_120

private theorem pL22_108 :
    Dense.pack ((L.drop 108).take 12) 2116 20 2 2 vL22_120 = vL22_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_108 : Dense.pack (L.drop 108) 2116 20 2 2 0 = vL22_108 :=
  Dense.suffix (start := 108) (count := 12) qL22_120 pL22_108

private noncomputable def vL22_96 : Nat :=
  sevenBlock! L 2116 20 2 2 96 12 vL22_108

private theorem pL22_96 :
    Dense.pack ((L.drop 96).take 12) 2116 20 2 2 vL22_108 = vL22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_96 : Dense.pack (L.drop 96) 2116 20 2 2 0 = vL22_96 :=
  Dense.suffix (start := 96) (count := 12) qL22_108 pL22_96

private noncomputable def vL22_84 : Nat :=
  sevenBlock! L 2116 20 2 2 84 12 vL22_96

private theorem pL22_84 :
    Dense.pack ((L.drop 84).take 12) 2116 20 2 2 vL22_96 = vL22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_84 : Dense.pack (L.drop 84) 2116 20 2 2 0 = vL22_84 :=
  Dense.suffix (start := 84) (count := 12) qL22_96 pL22_84

private noncomputable def vL22_72 : Nat :=
  sevenBlock! L 2116 20 2 2 72 12 vL22_84

private theorem pL22_72 :
    Dense.pack ((L.drop 72).take 12) 2116 20 2 2 vL22_84 = vL22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_72 : Dense.pack (L.drop 72) 2116 20 2 2 0 = vL22_72 :=
  Dense.suffix (start := 72) (count := 12) qL22_84 pL22_72

private noncomputable def vL22_60 : Nat :=
  sevenBlock! L 2116 20 2 2 60 12 vL22_72

private theorem pL22_60 :
    Dense.pack ((L.drop 60).take 12) 2116 20 2 2 vL22_72 = vL22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_60 : Dense.pack (L.drop 60) 2116 20 2 2 0 = vL22_60 :=
  Dense.suffix (start := 60) (count := 12) qL22_72 pL22_60

private noncomputable def vL22_48 : Nat :=
  sevenBlock! L 2116 20 2 2 48 12 vL22_60

private theorem pL22_48 :
    Dense.pack ((L.drop 48).take 12) 2116 20 2 2 vL22_60 = vL22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_48 : Dense.pack (L.drop 48) 2116 20 2 2 0 = vL22_48 :=
  Dense.suffix (start := 48) (count := 12) qL22_60 pL22_48

private noncomputable def vL22_36 : Nat :=
  sevenBlock! L 2116 20 2 2 36 12 vL22_48

private theorem pL22_36 :
    Dense.pack ((L.drop 36).take 12) 2116 20 2 2 vL22_48 = vL22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_36 : Dense.pack (L.drop 36) 2116 20 2 2 0 = vL22_36 :=
  Dense.suffix (start := 36) (count := 12) qL22_48 pL22_36

private noncomputable def vL22_24 : Nat :=
  sevenBlock! L 2116 20 2 2 24 12 vL22_36

private theorem pL22_24 :
    Dense.pack ((L.drop 24).take 12) 2116 20 2 2 vL22_36 = vL22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_24 : Dense.pack (L.drop 24) 2116 20 2 2 0 = vL22_24 :=
  Dense.suffix (start := 24) (count := 12) qL22_36 pL22_24

private noncomputable def vL22_12 : Nat :=
  sevenBlock! L 2116 20 2 2 12 12 vL22_24

private theorem pL22_12 :
    Dense.pack ((L.drop 12).take 12) 2116 20 2 2 vL22_24 = vL22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_12 : Dense.pack (L.drop 12) 2116 20 2 2 0 = vL22_12 :=
  Dense.suffix (start := 12) (count := 12) qL22_24 pL22_12

private noncomputable def result22 : Nat :=
  sevenBlock! L 2116 20 2 2 0 12 vL22_12

private theorem pL22_0 :
    Dense.pack (L.take 12) 2116 20 2 2 vL22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_0 : Dense.pack L 2116 20 2 2 0 = result22 :=
  Dense.first (count := 12) qL22_12 pL22_0

private noncomputable def vR22_120 : Nat :=
  sevenBlock! R 2116 20 2 2 120 6 0

private theorem qR22_120 : Dense.pack (R.drop 120) 2116 20 2 2 0 = vR22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR22_108 : Nat :=
  sevenBlock! R 2116 20 2 2 108 12 vR22_120

private theorem pR22_108 :
    Dense.pack ((R.drop 108).take 12) 2116 20 2 2 vR22_120 = vR22_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_108 : Dense.pack (R.drop 108) 2116 20 2 2 0 = vR22_108 :=
  Dense.suffix (start := 108) (count := 12) qR22_120 pR22_108

private noncomputable def vR22_96 : Nat :=
  sevenBlock! R 2116 20 2 2 96 12 vR22_108

private theorem pR22_96 :
    Dense.pack ((R.drop 96).take 12) 2116 20 2 2 vR22_108 = vR22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_96 : Dense.pack (R.drop 96) 2116 20 2 2 0 = vR22_96 :=
  Dense.suffix (start := 96) (count := 12) qR22_108 pR22_96

private noncomputable def vR22_84 : Nat :=
  sevenBlock! R 2116 20 2 2 84 12 vR22_96

private theorem pR22_84 :
    Dense.pack ((R.drop 84).take 12) 2116 20 2 2 vR22_96 = vR22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_84 : Dense.pack (R.drop 84) 2116 20 2 2 0 = vR22_84 :=
  Dense.suffix (start := 84) (count := 12) qR22_96 pR22_84

private noncomputable def vR22_72 : Nat :=
  sevenBlock! R 2116 20 2 2 72 12 vR22_84

private theorem pR22_72 :
    Dense.pack ((R.drop 72).take 12) 2116 20 2 2 vR22_84 = vR22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_72 : Dense.pack (R.drop 72) 2116 20 2 2 0 = vR22_72 :=
  Dense.suffix (start := 72) (count := 12) qR22_84 pR22_72

private noncomputable def vR22_60 : Nat :=
  sevenBlock! R 2116 20 2 2 60 12 vR22_72

private theorem pR22_60 :
    Dense.pack ((R.drop 60).take 12) 2116 20 2 2 vR22_72 = vR22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_60 : Dense.pack (R.drop 60) 2116 20 2 2 0 = vR22_60 :=
  Dense.suffix (start := 60) (count := 12) qR22_72 pR22_60

private noncomputable def vR22_48 : Nat :=
  sevenBlock! R 2116 20 2 2 48 12 vR22_60

private theorem pR22_48 :
    Dense.pack ((R.drop 48).take 12) 2116 20 2 2 vR22_60 = vR22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_48 : Dense.pack (R.drop 48) 2116 20 2 2 0 = vR22_48 :=
  Dense.suffix (start := 48) (count := 12) qR22_60 pR22_48

private noncomputable def vR22_36 : Nat :=
  sevenBlock! R 2116 20 2 2 36 12 vR22_48

private theorem pR22_36 :
    Dense.pack ((R.drop 36).take 12) 2116 20 2 2 vR22_48 = vR22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_36 : Dense.pack (R.drop 36) 2116 20 2 2 0 = vR22_36 :=
  Dense.suffix (start := 36) (count := 12) qR22_48 pR22_36

private noncomputable def vR22_24 : Nat :=
  sevenBlock! R 2116 20 2 2 24 12 vR22_36

private theorem pR22_24 :
    Dense.pack ((R.drop 24).take 12) 2116 20 2 2 vR22_36 = vR22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_24 : Dense.pack (R.drop 24) 2116 20 2 2 0 = vR22_24 :=
  Dense.suffix (start := 24) (count := 12) qR22_36 pR22_24

private noncomputable def vR22_12 : Nat :=
  sevenBlock! R 2116 20 2 2 12 12 vR22_24

private theorem pR22_12 :
    Dense.pack ((R.drop 12).take 12) 2116 20 2 2 vR22_24 = vR22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_12 : Dense.pack (R.drop 12) 2116 20 2 2 0 = vR22_12 :=
  Dense.suffix (start := 12) (count := 12) qR22_24 pR22_12

private theorem pR22_0 :
    Dense.pack (R.take 12) 2116 20 2 2 vR22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_0 : Dense.pack R 2116 20 2 2 0 = result22 :=
  Dense.first (count := 12) qR22_12 pR22_0

private theorem check22 : Dense.widePack L 2116 20 2 2 0 = Dense.widePack R 2116 20 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL22_0,qR22_0]

private noncomputable def vL23_120 : Nat :=
  sevenBlock! L 2116 20 2 3 120 6 0

private theorem qL23_120 : Dense.pack (L.drop 120) 2116 20 2 3 0 = vL23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL23_108 : Nat :=
  sevenBlock! L 2116 20 2 3 108 12 vL23_120

private theorem pL23_108 :
    Dense.pack ((L.drop 108).take 12) 2116 20 2 3 vL23_120 = vL23_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_108 : Dense.pack (L.drop 108) 2116 20 2 3 0 = vL23_108 :=
  Dense.suffix (start := 108) (count := 12) qL23_120 pL23_108

private noncomputable def vL23_96 : Nat :=
  sevenBlock! L 2116 20 2 3 96 12 vL23_108

private theorem pL23_96 :
    Dense.pack ((L.drop 96).take 12) 2116 20 2 3 vL23_108 = vL23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_96 : Dense.pack (L.drop 96) 2116 20 2 3 0 = vL23_96 :=
  Dense.suffix (start := 96) (count := 12) qL23_108 pL23_96

private noncomputable def vL23_84 : Nat :=
  sevenBlock! L 2116 20 2 3 84 12 vL23_96

private theorem pL23_84 :
    Dense.pack ((L.drop 84).take 12) 2116 20 2 3 vL23_96 = vL23_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_84 : Dense.pack (L.drop 84) 2116 20 2 3 0 = vL23_84 :=
  Dense.suffix (start := 84) (count := 12) qL23_96 pL23_84

private noncomputable def vL23_72 : Nat :=
  sevenBlock! L 2116 20 2 3 72 12 vL23_84

private theorem pL23_72 :
    Dense.pack ((L.drop 72).take 12) 2116 20 2 3 vL23_84 = vL23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_72 : Dense.pack (L.drop 72) 2116 20 2 3 0 = vL23_72 :=
  Dense.suffix (start := 72) (count := 12) qL23_84 pL23_72

private noncomputable def vL23_60 : Nat :=
  sevenBlock! L 2116 20 2 3 60 12 vL23_72

private theorem pL23_60 :
    Dense.pack ((L.drop 60).take 12) 2116 20 2 3 vL23_72 = vL23_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_60 : Dense.pack (L.drop 60) 2116 20 2 3 0 = vL23_60 :=
  Dense.suffix (start := 60) (count := 12) qL23_72 pL23_60

private noncomputable def vL23_48 : Nat :=
  sevenBlock! L 2116 20 2 3 48 12 vL23_60

private theorem pL23_48 :
    Dense.pack ((L.drop 48).take 12) 2116 20 2 3 vL23_60 = vL23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_48 : Dense.pack (L.drop 48) 2116 20 2 3 0 = vL23_48 :=
  Dense.suffix (start := 48) (count := 12) qL23_60 pL23_48

private noncomputable def vL23_36 : Nat :=
  sevenBlock! L 2116 20 2 3 36 12 vL23_48

private theorem pL23_36 :
    Dense.pack ((L.drop 36).take 12) 2116 20 2 3 vL23_48 = vL23_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_36 : Dense.pack (L.drop 36) 2116 20 2 3 0 = vL23_36 :=
  Dense.suffix (start := 36) (count := 12) qL23_48 pL23_36

private noncomputable def vL23_24 : Nat :=
  sevenBlock! L 2116 20 2 3 24 12 vL23_36

private theorem pL23_24 :
    Dense.pack ((L.drop 24).take 12) 2116 20 2 3 vL23_36 = vL23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_24 : Dense.pack (L.drop 24) 2116 20 2 3 0 = vL23_24 :=
  Dense.suffix (start := 24) (count := 12) qL23_36 pL23_24

private noncomputable def vL23_12 : Nat :=
  sevenBlock! L 2116 20 2 3 12 12 vL23_24

private theorem pL23_12 :
    Dense.pack ((L.drop 12).take 12) 2116 20 2 3 vL23_24 = vL23_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_12 : Dense.pack (L.drop 12) 2116 20 2 3 0 = vL23_12 :=
  Dense.suffix (start := 12) (count := 12) qL23_24 pL23_12

private noncomputable def result23 : Nat :=
  sevenBlock! L 2116 20 2 3 0 12 vL23_12

private theorem pL23_0 :
    Dense.pack (L.take 12) 2116 20 2 3 vL23_12 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_0 : Dense.pack L 2116 20 2 3 0 = result23 :=
  Dense.first (count := 12) qL23_12 pL23_0

private noncomputable def vR23_120 : Nat :=
  sevenBlock! R 2116 20 2 3 120 6 0

private theorem qR23_120 : Dense.pack (R.drop 120) 2116 20 2 3 0 = vR23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR23_108 : Nat :=
  sevenBlock! R 2116 20 2 3 108 12 vR23_120

private theorem pR23_108 :
    Dense.pack ((R.drop 108).take 12) 2116 20 2 3 vR23_120 = vR23_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_108 : Dense.pack (R.drop 108) 2116 20 2 3 0 = vR23_108 :=
  Dense.suffix (start := 108) (count := 12) qR23_120 pR23_108

private noncomputable def vR23_96 : Nat :=
  sevenBlock! R 2116 20 2 3 96 12 vR23_108

private theorem pR23_96 :
    Dense.pack ((R.drop 96).take 12) 2116 20 2 3 vR23_108 = vR23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_96 : Dense.pack (R.drop 96) 2116 20 2 3 0 = vR23_96 :=
  Dense.suffix (start := 96) (count := 12) qR23_108 pR23_96

private noncomputable def vR23_84 : Nat :=
  sevenBlock! R 2116 20 2 3 84 12 vR23_96

private theorem pR23_84 :
    Dense.pack ((R.drop 84).take 12) 2116 20 2 3 vR23_96 = vR23_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_84 : Dense.pack (R.drop 84) 2116 20 2 3 0 = vR23_84 :=
  Dense.suffix (start := 84) (count := 12) qR23_96 pR23_84

private noncomputable def vR23_72 : Nat :=
  sevenBlock! R 2116 20 2 3 72 12 vR23_84

private theorem pR23_72 :
    Dense.pack ((R.drop 72).take 12) 2116 20 2 3 vR23_84 = vR23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_72 : Dense.pack (R.drop 72) 2116 20 2 3 0 = vR23_72 :=
  Dense.suffix (start := 72) (count := 12) qR23_84 pR23_72

private noncomputable def vR23_60 : Nat :=
  sevenBlock! R 2116 20 2 3 60 12 vR23_72

private theorem pR23_60 :
    Dense.pack ((R.drop 60).take 12) 2116 20 2 3 vR23_72 = vR23_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_60 : Dense.pack (R.drop 60) 2116 20 2 3 0 = vR23_60 :=
  Dense.suffix (start := 60) (count := 12) qR23_72 pR23_60

private noncomputable def vR23_48 : Nat :=
  sevenBlock! R 2116 20 2 3 48 12 vR23_60

private theorem pR23_48 :
    Dense.pack ((R.drop 48).take 12) 2116 20 2 3 vR23_60 = vR23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_48 : Dense.pack (R.drop 48) 2116 20 2 3 0 = vR23_48 :=
  Dense.suffix (start := 48) (count := 12) qR23_60 pR23_48

private noncomputable def vR23_36 : Nat :=
  sevenBlock! R 2116 20 2 3 36 12 vR23_48

private theorem pR23_36 :
    Dense.pack ((R.drop 36).take 12) 2116 20 2 3 vR23_48 = vR23_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_36 : Dense.pack (R.drop 36) 2116 20 2 3 0 = vR23_36 :=
  Dense.suffix (start := 36) (count := 12) qR23_48 pR23_36

private noncomputable def vR23_24 : Nat :=
  sevenBlock! R 2116 20 2 3 24 12 vR23_36

private theorem pR23_24 :
    Dense.pack ((R.drop 24).take 12) 2116 20 2 3 vR23_36 = vR23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_24 : Dense.pack (R.drop 24) 2116 20 2 3 0 = vR23_24 :=
  Dense.suffix (start := 24) (count := 12) qR23_36 pR23_24

private noncomputable def vR23_12 : Nat :=
  sevenBlock! R 2116 20 2 3 12 12 vR23_24

private theorem pR23_12 :
    Dense.pack ((R.drop 12).take 12) 2116 20 2 3 vR23_24 = vR23_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_12 : Dense.pack (R.drop 12) 2116 20 2 3 0 = vR23_12 :=
  Dense.suffix (start := 12) (count := 12) qR23_24 pR23_12

private theorem pR23_0 :
    Dense.pack (R.take 12) 2116 20 2 3 vR23_12 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_0 : Dense.pack R 2116 20 2 3 0 = result23 :=
  Dense.first (count := 12) qR23_12 pR23_0

private theorem check23 : Dense.widePack L 2116 20 2 3 0 = Dense.widePack R 2116 20 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL23_0,qR23_0]

private noncomputable def vL24_120 : Nat :=
  sevenBlock! L 2116 31 2 4 120 6 0

private theorem qL24_120 : Dense.pack (L.drop 120) 2116 31 2 4 0 = vL24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL24_112 : Nat :=
  sevenBlock! L 2116 31 2 4 112 8 vL24_120

private theorem pL24_112 :
    Dense.pack ((L.drop 112).take 8) 2116 31 2 4 vL24_120 = vL24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_112 : Dense.pack (L.drop 112) 2116 31 2 4 0 = vL24_112 :=
  Dense.suffix (start := 112) (count := 8) qL24_120 pL24_112

private noncomputable def vL24_104 : Nat :=
  sevenBlock! L 2116 31 2 4 104 8 vL24_112

private theorem pL24_104 :
    Dense.pack ((L.drop 104).take 8) 2116 31 2 4 vL24_112 = vL24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_104 : Dense.pack (L.drop 104) 2116 31 2 4 0 = vL24_104 :=
  Dense.suffix (start := 104) (count := 8) qL24_112 pL24_104

private noncomputable def vL24_96 : Nat :=
  sevenBlock! L 2116 31 2 4 96 8 vL24_104

private theorem pL24_96 :
    Dense.pack ((L.drop 96).take 8) 2116 31 2 4 vL24_104 = vL24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_96 : Dense.pack (L.drop 96) 2116 31 2 4 0 = vL24_96 :=
  Dense.suffix (start := 96) (count := 8) qL24_104 pL24_96

private noncomputable def vL24_88 : Nat :=
  sevenBlock! L 2116 31 2 4 88 8 vL24_96

private theorem pL24_88 :
    Dense.pack ((L.drop 88).take 8) 2116 31 2 4 vL24_96 = vL24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_88 : Dense.pack (L.drop 88) 2116 31 2 4 0 = vL24_88 :=
  Dense.suffix (start := 88) (count := 8) qL24_96 pL24_88

private noncomputable def vL24_80 : Nat :=
  sevenBlock! L 2116 31 2 4 80 8 vL24_88

private theorem pL24_80 :
    Dense.pack ((L.drop 80).take 8) 2116 31 2 4 vL24_88 = vL24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_80 : Dense.pack (L.drop 80) 2116 31 2 4 0 = vL24_80 :=
  Dense.suffix (start := 80) (count := 8) qL24_88 pL24_80

private noncomputable def vL24_72 : Nat :=
  sevenBlock! L 2116 31 2 4 72 8 vL24_80

private theorem pL24_72 :
    Dense.pack ((L.drop 72).take 8) 2116 31 2 4 vL24_80 = vL24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_72 : Dense.pack (L.drop 72) 2116 31 2 4 0 = vL24_72 :=
  Dense.suffix (start := 72) (count := 8) qL24_80 pL24_72

private noncomputable def vL24_64 : Nat :=
  sevenBlock! L 2116 31 2 4 64 8 vL24_72

private theorem pL24_64 :
    Dense.pack ((L.drop 64).take 8) 2116 31 2 4 vL24_72 = vL24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_64 : Dense.pack (L.drop 64) 2116 31 2 4 0 = vL24_64 :=
  Dense.suffix (start := 64) (count := 8) qL24_72 pL24_64

private noncomputable def vL24_56 : Nat :=
  sevenBlock! L 2116 31 2 4 56 8 vL24_64

private theorem pL24_56 :
    Dense.pack ((L.drop 56).take 8) 2116 31 2 4 vL24_64 = vL24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_56 : Dense.pack (L.drop 56) 2116 31 2 4 0 = vL24_56 :=
  Dense.suffix (start := 56) (count := 8) qL24_64 pL24_56

private noncomputable def vL24_48 : Nat :=
  sevenBlock! L 2116 31 2 4 48 8 vL24_56

private theorem pL24_48 :
    Dense.pack ((L.drop 48).take 8) 2116 31 2 4 vL24_56 = vL24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_48 : Dense.pack (L.drop 48) 2116 31 2 4 0 = vL24_48 :=
  Dense.suffix (start := 48) (count := 8) qL24_56 pL24_48

private noncomputable def vL24_40 : Nat :=
  sevenBlock! L 2116 31 2 4 40 8 vL24_48

private theorem pL24_40 :
    Dense.pack ((L.drop 40).take 8) 2116 31 2 4 vL24_48 = vL24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_40 : Dense.pack (L.drop 40) 2116 31 2 4 0 = vL24_40 :=
  Dense.suffix (start := 40) (count := 8) qL24_48 pL24_40

private noncomputable def vL24_32 : Nat :=
  sevenBlock! L 2116 31 2 4 32 8 vL24_40

private theorem pL24_32 :
    Dense.pack ((L.drop 32).take 8) 2116 31 2 4 vL24_40 = vL24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_32 : Dense.pack (L.drop 32) 2116 31 2 4 0 = vL24_32 :=
  Dense.suffix (start := 32) (count := 8) qL24_40 pL24_32

private noncomputable def vL24_24 : Nat :=
  sevenBlock! L 2116 31 2 4 24 8 vL24_32

private theorem pL24_24 :
    Dense.pack ((L.drop 24).take 8) 2116 31 2 4 vL24_32 = vL24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_24 : Dense.pack (L.drop 24) 2116 31 2 4 0 = vL24_24 :=
  Dense.suffix (start := 24) (count := 8) qL24_32 pL24_24

private noncomputable def vL24_16 : Nat :=
  sevenBlock! L 2116 31 2 4 16 8 vL24_24

private theorem pL24_16 :
    Dense.pack ((L.drop 16).take 8) 2116 31 2 4 vL24_24 = vL24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_16 : Dense.pack (L.drop 16) 2116 31 2 4 0 = vL24_16 :=
  Dense.suffix (start := 16) (count := 8) qL24_24 pL24_16

private noncomputable def vL24_8 : Nat :=
  sevenBlock! L 2116 31 2 4 8 8 vL24_16

private theorem pL24_8 :
    Dense.pack ((L.drop 8).take 8) 2116 31 2 4 vL24_16 = vL24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_8 : Dense.pack (L.drop 8) 2116 31 2 4 0 = vL24_8 :=
  Dense.suffix (start := 8) (count := 8) qL24_16 pL24_8

private noncomputable def result24 : Nat :=
  sevenBlock! L 2116 31 2 4 0 8 vL24_8

private theorem pL24_0 :
    Dense.pack (L.take 8) 2116 31 2 4 vL24_8 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_0 : Dense.pack L 2116 31 2 4 0 = result24 :=
  Dense.first (count := 8) qL24_8 pL24_0

private noncomputable def vR24_120 : Nat :=
  sevenBlock! R 2116 31 2 4 120 6 0

private theorem qR24_120 : Dense.pack (R.drop 120) 2116 31 2 4 0 = vR24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR24_112 : Nat :=
  sevenBlock! R 2116 31 2 4 112 8 vR24_120

private theorem pR24_112 :
    Dense.pack ((R.drop 112).take 8) 2116 31 2 4 vR24_120 = vR24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_112 : Dense.pack (R.drop 112) 2116 31 2 4 0 = vR24_112 :=
  Dense.suffix (start := 112) (count := 8) qR24_120 pR24_112

private noncomputable def vR24_104 : Nat :=
  sevenBlock! R 2116 31 2 4 104 8 vR24_112

private theorem pR24_104 :
    Dense.pack ((R.drop 104).take 8) 2116 31 2 4 vR24_112 = vR24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_104 : Dense.pack (R.drop 104) 2116 31 2 4 0 = vR24_104 :=
  Dense.suffix (start := 104) (count := 8) qR24_112 pR24_104

private noncomputable def vR24_96 : Nat :=
  sevenBlock! R 2116 31 2 4 96 8 vR24_104

private theorem pR24_96 :
    Dense.pack ((R.drop 96).take 8) 2116 31 2 4 vR24_104 = vR24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_96 : Dense.pack (R.drop 96) 2116 31 2 4 0 = vR24_96 :=
  Dense.suffix (start := 96) (count := 8) qR24_104 pR24_96

private noncomputable def vR24_88 : Nat :=
  sevenBlock! R 2116 31 2 4 88 8 vR24_96

private theorem pR24_88 :
    Dense.pack ((R.drop 88).take 8) 2116 31 2 4 vR24_96 = vR24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_88 : Dense.pack (R.drop 88) 2116 31 2 4 0 = vR24_88 :=
  Dense.suffix (start := 88) (count := 8) qR24_96 pR24_88

private noncomputable def vR24_80 : Nat :=
  sevenBlock! R 2116 31 2 4 80 8 vR24_88

private theorem pR24_80 :
    Dense.pack ((R.drop 80).take 8) 2116 31 2 4 vR24_88 = vR24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_80 : Dense.pack (R.drop 80) 2116 31 2 4 0 = vR24_80 :=
  Dense.suffix (start := 80) (count := 8) qR24_88 pR24_80

private noncomputable def vR24_72 : Nat :=
  sevenBlock! R 2116 31 2 4 72 8 vR24_80

private theorem pR24_72 :
    Dense.pack ((R.drop 72).take 8) 2116 31 2 4 vR24_80 = vR24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_72 : Dense.pack (R.drop 72) 2116 31 2 4 0 = vR24_72 :=
  Dense.suffix (start := 72) (count := 8) qR24_80 pR24_72

private noncomputable def vR24_64 : Nat :=
  sevenBlock! R 2116 31 2 4 64 8 vR24_72

private theorem pR24_64 :
    Dense.pack ((R.drop 64).take 8) 2116 31 2 4 vR24_72 = vR24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_64 : Dense.pack (R.drop 64) 2116 31 2 4 0 = vR24_64 :=
  Dense.suffix (start := 64) (count := 8) qR24_72 pR24_64

private noncomputable def vR24_56 : Nat :=
  sevenBlock! R 2116 31 2 4 56 8 vR24_64

private theorem pR24_56 :
    Dense.pack ((R.drop 56).take 8) 2116 31 2 4 vR24_64 = vR24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_56 : Dense.pack (R.drop 56) 2116 31 2 4 0 = vR24_56 :=
  Dense.suffix (start := 56) (count := 8) qR24_64 pR24_56

private noncomputable def vR24_48 : Nat :=
  sevenBlock! R 2116 31 2 4 48 8 vR24_56

private theorem pR24_48 :
    Dense.pack ((R.drop 48).take 8) 2116 31 2 4 vR24_56 = vR24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_48 : Dense.pack (R.drop 48) 2116 31 2 4 0 = vR24_48 :=
  Dense.suffix (start := 48) (count := 8) qR24_56 pR24_48

private noncomputable def vR24_40 : Nat :=
  sevenBlock! R 2116 31 2 4 40 8 vR24_48

private theorem pR24_40 :
    Dense.pack ((R.drop 40).take 8) 2116 31 2 4 vR24_48 = vR24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_40 : Dense.pack (R.drop 40) 2116 31 2 4 0 = vR24_40 :=
  Dense.suffix (start := 40) (count := 8) qR24_48 pR24_40

private noncomputable def vR24_32 : Nat :=
  sevenBlock! R 2116 31 2 4 32 8 vR24_40

private theorem pR24_32 :
    Dense.pack ((R.drop 32).take 8) 2116 31 2 4 vR24_40 = vR24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_32 : Dense.pack (R.drop 32) 2116 31 2 4 0 = vR24_32 :=
  Dense.suffix (start := 32) (count := 8) qR24_40 pR24_32

private noncomputable def vR24_24 : Nat :=
  sevenBlock! R 2116 31 2 4 24 8 vR24_32

private theorem pR24_24 :
    Dense.pack ((R.drop 24).take 8) 2116 31 2 4 vR24_32 = vR24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_24 : Dense.pack (R.drop 24) 2116 31 2 4 0 = vR24_24 :=
  Dense.suffix (start := 24) (count := 8) qR24_32 pR24_24

private noncomputable def vR24_16 : Nat :=
  sevenBlock! R 2116 31 2 4 16 8 vR24_24

private theorem pR24_16 :
    Dense.pack ((R.drop 16).take 8) 2116 31 2 4 vR24_24 = vR24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_16 : Dense.pack (R.drop 16) 2116 31 2 4 0 = vR24_16 :=
  Dense.suffix (start := 16) (count := 8) qR24_24 pR24_16

private noncomputable def vR24_8 : Nat :=
  sevenBlock! R 2116 31 2 4 8 8 vR24_16

private theorem pR24_8 :
    Dense.pack ((R.drop 8).take 8) 2116 31 2 4 vR24_16 = vR24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_8 : Dense.pack (R.drop 8) 2116 31 2 4 0 = vR24_8 :=
  Dense.suffix (start := 8) (count := 8) qR24_16 pR24_8

private theorem pR24_0 :
    Dense.pack (R.take 8) 2116 31 2 4 vR24_8 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_0 : Dense.pack R 2116 31 2 4 0 = result24 :=
  Dense.first (count := 8) qR24_8 pR24_0

private theorem check24 : Dense.widePack L 2116 31 2 4 0 = Dense.widePack R 2116 31 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL24_0,qR24_0]

private theorem check25 : Dense.widePack L 2116 8 2 5 0 = Dense.widePack R 2116 8 2 5 0 := by
  decide +kernel

theorem rowA2 : Signed.testRow L R 2116 m axis 2 = true := by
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

end Erdos699.Peaks.Eight.Seven2071.P125
