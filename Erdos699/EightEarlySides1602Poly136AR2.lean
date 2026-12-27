module

public import Erdos699.EightEarlySides1602Poly136AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1602.P136
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL20_132 : Nat :=
  sevenBlock! L 6395 13 2 0 132 5 0

private theorem qL20_132 : Dense.pack (L.drop 132) 6395 13 2 0 0 = vL20_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL20_120 : Nat :=
  sevenBlock! L 6395 13 2 0 120 12 vL20_132

private theorem pL20_120 :
    Dense.pack ((L.drop 120).take 12) 6395 13 2 0 vL20_132 = vL20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_120 : Dense.pack (L.drop 120) 6395 13 2 0 0 = vL20_120 :=
  Dense.suffix (start := 120) (count := 12) qL20_132 pL20_120

private noncomputable def vL20_108 : Nat :=
  sevenBlock! L 6395 13 2 0 108 12 vL20_120

private theorem pL20_108 :
    Dense.pack ((L.drop 108).take 12) 6395 13 2 0 vL20_120 = vL20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_108 : Dense.pack (L.drop 108) 6395 13 2 0 0 = vL20_108 :=
  Dense.suffix (start := 108) (count := 12) qL20_120 pL20_108

private noncomputable def vL20_96 : Nat :=
  sevenBlock! L 6395 13 2 0 96 12 vL20_108

private theorem pL20_96 :
    Dense.pack ((L.drop 96).take 12) 6395 13 2 0 vL20_108 = vL20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_96 : Dense.pack (L.drop 96) 6395 13 2 0 0 = vL20_96 :=
  Dense.suffix (start := 96) (count := 12) qL20_108 pL20_96

private noncomputable def vL20_84 : Nat :=
  sevenBlock! L 6395 13 2 0 84 12 vL20_96

private theorem pL20_84 :
    Dense.pack ((L.drop 84).take 12) 6395 13 2 0 vL20_96 = vL20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_84 : Dense.pack (L.drop 84) 6395 13 2 0 0 = vL20_84 :=
  Dense.suffix (start := 84) (count := 12) qL20_96 pL20_84

private noncomputable def vL20_72 : Nat :=
  sevenBlock! L 6395 13 2 0 72 12 vL20_84

private theorem pL20_72 :
    Dense.pack ((L.drop 72).take 12) 6395 13 2 0 vL20_84 = vL20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_72 : Dense.pack (L.drop 72) 6395 13 2 0 0 = vL20_72 :=
  Dense.suffix (start := 72) (count := 12) qL20_84 pL20_72

private noncomputable def vL20_60 : Nat :=
  sevenBlock! L 6395 13 2 0 60 12 vL20_72

private theorem pL20_60 :
    Dense.pack ((L.drop 60).take 12) 6395 13 2 0 vL20_72 = vL20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_60 : Dense.pack (L.drop 60) 6395 13 2 0 0 = vL20_60 :=
  Dense.suffix (start := 60) (count := 12) qL20_72 pL20_60

private noncomputable def vL20_48 : Nat :=
  sevenBlock! L 6395 13 2 0 48 12 vL20_60

private theorem pL20_48 :
    Dense.pack ((L.drop 48).take 12) 6395 13 2 0 vL20_60 = vL20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_48 : Dense.pack (L.drop 48) 6395 13 2 0 0 = vL20_48 :=
  Dense.suffix (start := 48) (count := 12) qL20_60 pL20_48

private noncomputable def vL20_36 : Nat :=
  sevenBlock! L 6395 13 2 0 36 12 vL20_48

private theorem pL20_36 :
    Dense.pack ((L.drop 36).take 12) 6395 13 2 0 vL20_48 = vL20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_36 : Dense.pack (L.drop 36) 6395 13 2 0 0 = vL20_36 :=
  Dense.suffix (start := 36) (count := 12) qL20_48 pL20_36

private noncomputable def vL20_24 : Nat :=
  sevenBlock! L 6395 13 2 0 24 12 vL20_36

private theorem pL20_24 :
    Dense.pack ((L.drop 24).take 12) 6395 13 2 0 vL20_36 = vL20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_24 : Dense.pack (L.drop 24) 6395 13 2 0 0 = vL20_24 :=
  Dense.suffix (start := 24) (count := 12) qL20_36 pL20_24

private noncomputable def vL20_12 : Nat :=
  sevenBlock! L 6395 13 2 0 12 12 vL20_24

private theorem pL20_12 :
    Dense.pack ((L.drop 12).take 12) 6395 13 2 0 vL20_24 = vL20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_12 : Dense.pack (L.drop 12) 6395 13 2 0 0 = vL20_12 :=
  Dense.suffix (start := 12) (count := 12) qL20_24 pL20_12

private noncomputable def result20 : Nat :=
  sevenBlock! L 6395 13 2 0 0 12 vL20_12

private theorem pL20_0 :
    Dense.pack (L.take 12) 6395 13 2 0 vL20_12 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_0 : Dense.pack L 6395 13 2 0 0 = result20 :=
  Dense.first (count := 12) qL20_12 pL20_0

private noncomputable def vR20_132 : Nat :=
  sevenBlock! R 6395 13 2 0 132 5 0

private theorem qR20_132 : Dense.pack (R.drop 132) 6395 13 2 0 0 = vR20_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR20_120 : Nat :=
  sevenBlock! R 6395 13 2 0 120 12 vR20_132

private theorem pR20_120 :
    Dense.pack ((R.drop 120).take 12) 6395 13 2 0 vR20_132 = vR20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_120 : Dense.pack (R.drop 120) 6395 13 2 0 0 = vR20_120 :=
  Dense.suffix (start := 120) (count := 12) qR20_132 pR20_120

private noncomputable def vR20_108 : Nat :=
  sevenBlock! R 6395 13 2 0 108 12 vR20_120

private theorem pR20_108 :
    Dense.pack ((R.drop 108).take 12) 6395 13 2 0 vR20_120 = vR20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_108 : Dense.pack (R.drop 108) 6395 13 2 0 0 = vR20_108 :=
  Dense.suffix (start := 108) (count := 12) qR20_120 pR20_108

private noncomputable def vR20_96 : Nat :=
  sevenBlock! R 6395 13 2 0 96 12 vR20_108

private theorem pR20_96 :
    Dense.pack ((R.drop 96).take 12) 6395 13 2 0 vR20_108 = vR20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_96 : Dense.pack (R.drop 96) 6395 13 2 0 0 = vR20_96 :=
  Dense.suffix (start := 96) (count := 12) qR20_108 pR20_96

private noncomputable def vR20_84 : Nat :=
  sevenBlock! R 6395 13 2 0 84 12 vR20_96

private theorem pR20_84 :
    Dense.pack ((R.drop 84).take 12) 6395 13 2 0 vR20_96 = vR20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_84 : Dense.pack (R.drop 84) 6395 13 2 0 0 = vR20_84 :=
  Dense.suffix (start := 84) (count := 12) qR20_96 pR20_84

private noncomputable def vR20_72 : Nat :=
  sevenBlock! R 6395 13 2 0 72 12 vR20_84

private theorem pR20_72 :
    Dense.pack ((R.drop 72).take 12) 6395 13 2 0 vR20_84 = vR20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_72 : Dense.pack (R.drop 72) 6395 13 2 0 0 = vR20_72 :=
  Dense.suffix (start := 72) (count := 12) qR20_84 pR20_72

private noncomputable def vR20_60 : Nat :=
  sevenBlock! R 6395 13 2 0 60 12 vR20_72

private theorem pR20_60 :
    Dense.pack ((R.drop 60).take 12) 6395 13 2 0 vR20_72 = vR20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_60 : Dense.pack (R.drop 60) 6395 13 2 0 0 = vR20_60 :=
  Dense.suffix (start := 60) (count := 12) qR20_72 pR20_60

private noncomputable def vR20_48 : Nat :=
  sevenBlock! R 6395 13 2 0 48 12 vR20_60

private theorem pR20_48 :
    Dense.pack ((R.drop 48).take 12) 6395 13 2 0 vR20_60 = vR20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_48 : Dense.pack (R.drop 48) 6395 13 2 0 0 = vR20_48 :=
  Dense.suffix (start := 48) (count := 12) qR20_60 pR20_48

private noncomputable def vR20_36 : Nat :=
  sevenBlock! R 6395 13 2 0 36 12 vR20_48

private theorem pR20_36 :
    Dense.pack ((R.drop 36).take 12) 6395 13 2 0 vR20_48 = vR20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_36 : Dense.pack (R.drop 36) 6395 13 2 0 0 = vR20_36 :=
  Dense.suffix (start := 36) (count := 12) qR20_48 pR20_36

private noncomputable def vR20_24 : Nat :=
  sevenBlock! R 6395 13 2 0 24 12 vR20_36

private theorem pR20_24 :
    Dense.pack ((R.drop 24).take 12) 6395 13 2 0 vR20_36 = vR20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_24 : Dense.pack (R.drop 24) 6395 13 2 0 0 = vR20_24 :=
  Dense.suffix (start := 24) (count := 12) qR20_36 pR20_24

private noncomputable def vR20_12 : Nat :=
  sevenBlock! R 6395 13 2 0 12 12 vR20_24

private theorem pR20_12 :
    Dense.pack ((R.drop 12).take 12) 6395 13 2 0 vR20_24 = vR20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_12 : Dense.pack (R.drop 12) 6395 13 2 0 0 = vR20_12 :=
  Dense.suffix (start := 12) (count := 12) qR20_24 pR20_12

private theorem pR20_0 :
    Dense.pack (R.take 12) 6395 13 2 0 vR20_12 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_0 : Dense.pack R 6395 13 2 0 0 = result20 :=
  Dense.first (count := 12) qR20_12 pR20_0

private theorem check20 : Dense.widePack L 6395 13 2 0 0 = Dense.widePack R 6395 13 2 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL20_0,qR20_0]

private noncomputable def vL21_136 : Nat :=
  sevenBlock! L 6395 35 2 1 136 1 0

private theorem qL21_136 : Dense.pack (L.drop 136) 6395 35 2 1 0 = vL21_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL21_128 : Nat :=
  sevenBlock! L 6395 35 2 1 128 8 vL21_136

private theorem pL21_128 :
    Dense.pack ((L.drop 128).take 8) 6395 35 2 1 vL21_136 = vL21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_128 : Dense.pack (L.drop 128) 6395 35 2 1 0 = vL21_128 :=
  Dense.suffix (start := 128) (count := 8) qL21_136 pL21_128

private noncomputable def vL21_120 : Nat :=
  sevenBlock! L 6395 35 2 1 120 8 vL21_128

private theorem pL21_120 :
    Dense.pack ((L.drop 120).take 8) 6395 35 2 1 vL21_128 = vL21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_120 : Dense.pack (L.drop 120) 6395 35 2 1 0 = vL21_120 :=
  Dense.suffix (start := 120) (count := 8) qL21_128 pL21_120

private noncomputable def vL21_112 : Nat :=
  sevenBlock! L 6395 35 2 1 112 8 vL21_120

private theorem pL21_112 :
    Dense.pack ((L.drop 112).take 8) 6395 35 2 1 vL21_120 = vL21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_112 : Dense.pack (L.drop 112) 6395 35 2 1 0 = vL21_112 :=
  Dense.suffix (start := 112) (count := 8) qL21_120 pL21_112

private noncomputable def vL21_104 : Nat :=
  sevenBlock! L 6395 35 2 1 104 8 vL21_112

private theorem pL21_104 :
    Dense.pack ((L.drop 104).take 8) 6395 35 2 1 vL21_112 = vL21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_104 : Dense.pack (L.drop 104) 6395 35 2 1 0 = vL21_104 :=
  Dense.suffix (start := 104) (count := 8) qL21_112 pL21_104

private noncomputable def vL21_96 : Nat :=
  sevenBlock! L 6395 35 2 1 96 8 vL21_104

private theorem pL21_96 :
    Dense.pack ((L.drop 96).take 8) 6395 35 2 1 vL21_104 = vL21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_96 : Dense.pack (L.drop 96) 6395 35 2 1 0 = vL21_96 :=
  Dense.suffix (start := 96) (count := 8) qL21_104 pL21_96

private noncomputable def vL21_88 : Nat :=
  sevenBlock! L 6395 35 2 1 88 8 vL21_96

private theorem pL21_88 :
    Dense.pack ((L.drop 88).take 8) 6395 35 2 1 vL21_96 = vL21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_88 : Dense.pack (L.drop 88) 6395 35 2 1 0 = vL21_88 :=
  Dense.suffix (start := 88) (count := 8) qL21_96 pL21_88

private noncomputable def vL21_80 : Nat :=
  sevenBlock! L 6395 35 2 1 80 8 vL21_88

private theorem pL21_80 :
    Dense.pack ((L.drop 80).take 8) 6395 35 2 1 vL21_88 = vL21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_80 : Dense.pack (L.drop 80) 6395 35 2 1 0 = vL21_80 :=
  Dense.suffix (start := 80) (count := 8) qL21_88 pL21_80

private noncomputable def vL21_72 : Nat :=
  sevenBlock! L 6395 35 2 1 72 8 vL21_80

private theorem pL21_72 :
    Dense.pack ((L.drop 72).take 8) 6395 35 2 1 vL21_80 = vL21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_72 : Dense.pack (L.drop 72) 6395 35 2 1 0 = vL21_72 :=
  Dense.suffix (start := 72) (count := 8) qL21_80 pL21_72

private noncomputable def vL21_64 : Nat :=
  sevenBlock! L 6395 35 2 1 64 8 vL21_72

private theorem pL21_64 :
    Dense.pack ((L.drop 64).take 8) 6395 35 2 1 vL21_72 = vL21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_64 : Dense.pack (L.drop 64) 6395 35 2 1 0 = vL21_64 :=
  Dense.suffix (start := 64) (count := 8) qL21_72 pL21_64

private noncomputable def vL21_56 : Nat :=
  sevenBlock! L 6395 35 2 1 56 8 vL21_64

private theorem pL21_56 :
    Dense.pack ((L.drop 56).take 8) 6395 35 2 1 vL21_64 = vL21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_56 : Dense.pack (L.drop 56) 6395 35 2 1 0 = vL21_56 :=
  Dense.suffix (start := 56) (count := 8) qL21_64 pL21_56

private noncomputable def vL21_48 : Nat :=
  sevenBlock! L 6395 35 2 1 48 8 vL21_56

private theorem pL21_48 :
    Dense.pack ((L.drop 48).take 8) 6395 35 2 1 vL21_56 = vL21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_48 : Dense.pack (L.drop 48) 6395 35 2 1 0 = vL21_48 :=
  Dense.suffix (start := 48) (count := 8) qL21_56 pL21_48

private noncomputable def vL21_40 : Nat :=
  sevenBlock! L 6395 35 2 1 40 8 vL21_48

private theorem pL21_40 :
    Dense.pack ((L.drop 40).take 8) 6395 35 2 1 vL21_48 = vL21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_40 : Dense.pack (L.drop 40) 6395 35 2 1 0 = vL21_40 :=
  Dense.suffix (start := 40) (count := 8) qL21_48 pL21_40

private noncomputable def vL21_32 : Nat :=
  sevenBlock! L 6395 35 2 1 32 8 vL21_40

private theorem pL21_32 :
    Dense.pack ((L.drop 32).take 8) 6395 35 2 1 vL21_40 = vL21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_32 : Dense.pack (L.drop 32) 6395 35 2 1 0 = vL21_32 :=
  Dense.suffix (start := 32) (count := 8) qL21_40 pL21_32

private noncomputable def vL21_24 : Nat :=
  sevenBlock! L 6395 35 2 1 24 8 vL21_32

private theorem pL21_24 :
    Dense.pack ((L.drop 24).take 8) 6395 35 2 1 vL21_32 = vL21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_24 : Dense.pack (L.drop 24) 6395 35 2 1 0 = vL21_24 :=
  Dense.suffix (start := 24) (count := 8) qL21_32 pL21_24

private noncomputable def vL21_16 : Nat :=
  sevenBlock! L 6395 35 2 1 16 8 vL21_24

private theorem pL21_16 :
    Dense.pack ((L.drop 16).take 8) 6395 35 2 1 vL21_24 = vL21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_16 : Dense.pack (L.drop 16) 6395 35 2 1 0 = vL21_16 :=
  Dense.suffix (start := 16) (count := 8) qL21_24 pL21_16

private noncomputable def vL21_8 : Nat :=
  sevenBlock! L 6395 35 2 1 8 8 vL21_16

private theorem pL21_8 :
    Dense.pack ((L.drop 8).take 8) 6395 35 2 1 vL21_16 = vL21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_8 : Dense.pack (L.drop 8) 6395 35 2 1 0 = vL21_8 :=
  Dense.suffix (start := 8) (count := 8) qL21_16 pL21_8

private noncomputable def result21 : Nat :=
  sevenBlock! L 6395 35 2 1 0 8 vL21_8

private theorem pL21_0 :
    Dense.pack (L.take 8) 6395 35 2 1 vL21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_0 : Dense.pack L 6395 35 2 1 0 = result21 :=
  Dense.first (count := 8) qL21_8 pL21_0

private noncomputable def vR21_136 : Nat :=
  sevenBlock! R 6395 35 2 1 136 1 0

private theorem qR21_136 : Dense.pack (R.drop 136) 6395 35 2 1 0 = vR21_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR21_128 : Nat :=
  sevenBlock! R 6395 35 2 1 128 8 vR21_136

private theorem pR21_128 :
    Dense.pack ((R.drop 128).take 8) 6395 35 2 1 vR21_136 = vR21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_128 : Dense.pack (R.drop 128) 6395 35 2 1 0 = vR21_128 :=
  Dense.suffix (start := 128) (count := 8) qR21_136 pR21_128

private noncomputable def vR21_120 : Nat :=
  sevenBlock! R 6395 35 2 1 120 8 vR21_128

private theorem pR21_120 :
    Dense.pack ((R.drop 120).take 8) 6395 35 2 1 vR21_128 = vR21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_120 : Dense.pack (R.drop 120) 6395 35 2 1 0 = vR21_120 :=
  Dense.suffix (start := 120) (count := 8) qR21_128 pR21_120

private noncomputable def vR21_112 : Nat :=
  sevenBlock! R 6395 35 2 1 112 8 vR21_120

private theorem pR21_112 :
    Dense.pack ((R.drop 112).take 8) 6395 35 2 1 vR21_120 = vR21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_112 : Dense.pack (R.drop 112) 6395 35 2 1 0 = vR21_112 :=
  Dense.suffix (start := 112) (count := 8) qR21_120 pR21_112

private noncomputable def vR21_104 : Nat :=
  sevenBlock! R 6395 35 2 1 104 8 vR21_112

private theorem pR21_104 :
    Dense.pack ((R.drop 104).take 8) 6395 35 2 1 vR21_112 = vR21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_104 : Dense.pack (R.drop 104) 6395 35 2 1 0 = vR21_104 :=
  Dense.suffix (start := 104) (count := 8) qR21_112 pR21_104

private noncomputable def vR21_96 : Nat :=
  sevenBlock! R 6395 35 2 1 96 8 vR21_104

private theorem pR21_96 :
    Dense.pack ((R.drop 96).take 8) 6395 35 2 1 vR21_104 = vR21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_96 : Dense.pack (R.drop 96) 6395 35 2 1 0 = vR21_96 :=
  Dense.suffix (start := 96) (count := 8) qR21_104 pR21_96

private noncomputable def vR21_88 : Nat :=
  sevenBlock! R 6395 35 2 1 88 8 vR21_96

private theorem pR21_88 :
    Dense.pack ((R.drop 88).take 8) 6395 35 2 1 vR21_96 = vR21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_88 : Dense.pack (R.drop 88) 6395 35 2 1 0 = vR21_88 :=
  Dense.suffix (start := 88) (count := 8) qR21_96 pR21_88

private noncomputable def vR21_80 : Nat :=
  sevenBlock! R 6395 35 2 1 80 8 vR21_88

private theorem pR21_80 :
    Dense.pack ((R.drop 80).take 8) 6395 35 2 1 vR21_88 = vR21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_80 : Dense.pack (R.drop 80) 6395 35 2 1 0 = vR21_80 :=
  Dense.suffix (start := 80) (count := 8) qR21_88 pR21_80

private noncomputable def vR21_72 : Nat :=
  sevenBlock! R 6395 35 2 1 72 8 vR21_80

private theorem pR21_72 :
    Dense.pack ((R.drop 72).take 8) 6395 35 2 1 vR21_80 = vR21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_72 : Dense.pack (R.drop 72) 6395 35 2 1 0 = vR21_72 :=
  Dense.suffix (start := 72) (count := 8) qR21_80 pR21_72

private noncomputable def vR21_64 : Nat :=
  sevenBlock! R 6395 35 2 1 64 8 vR21_72

private theorem pR21_64 :
    Dense.pack ((R.drop 64).take 8) 6395 35 2 1 vR21_72 = vR21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_64 : Dense.pack (R.drop 64) 6395 35 2 1 0 = vR21_64 :=
  Dense.suffix (start := 64) (count := 8) qR21_72 pR21_64

private noncomputable def vR21_56 : Nat :=
  sevenBlock! R 6395 35 2 1 56 8 vR21_64

private theorem pR21_56 :
    Dense.pack ((R.drop 56).take 8) 6395 35 2 1 vR21_64 = vR21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_56 : Dense.pack (R.drop 56) 6395 35 2 1 0 = vR21_56 :=
  Dense.suffix (start := 56) (count := 8) qR21_64 pR21_56

private noncomputable def vR21_48 : Nat :=
  sevenBlock! R 6395 35 2 1 48 8 vR21_56

private theorem pR21_48 :
    Dense.pack ((R.drop 48).take 8) 6395 35 2 1 vR21_56 = vR21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_48 : Dense.pack (R.drop 48) 6395 35 2 1 0 = vR21_48 :=
  Dense.suffix (start := 48) (count := 8) qR21_56 pR21_48

private noncomputable def vR21_40 : Nat :=
  sevenBlock! R 6395 35 2 1 40 8 vR21_48

private theorem pR21_40 :
    Dense.pack ((R.drop 40).take 8) 6395 35 2 1 vR21_48 = vR21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_40 : Dense.pack (R.drop 40) 6395 35 2 1 0 = vR21_40 :=
  Dense.suffix (start := 40) (count := 8) qR21_48 pR21_40

private noncomputable def vR21_32 : Nat :=
  sevenBlock! R 6395 35 2 1 32 8 vR21_40

private theorem pR21_32 :
    Dense.pack ((R.drop 32).take 8) 6395 35 2 1 vR21_40 = vR21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_32 : Dense.pack (R.drop 32) 6395 35 2 1 0 = vR21_32 :=
  Dense.suffix (start := 32) (count := 8) qR21_40 pR21_32

private noncomputable def vR21_24 : Nat :=
  sevenBlock! R 6395 35 2 1 24 8 vR21_32

private theorem pR21_24 :
    Dense.pack ((R.drop 24).take 8) 6395 35 2 1 vR21_32 = vR21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_24 : Dense.pack (R.drop 24) 6395 35 2 1 0 = vR21_24 :=
  Dense.suffix (start := 24) (count := 8) qR21_32 pR21_24

private noncomputable def vR21_16 : Nat :=
  sevenBlock! R 6395 35 2 1 16 8 vR21_24

private theorem pR21_16 :
    Dense.pack ((R.drop 16).take 8) 6395 35 2 1 vR21_24 = vR21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_16 : Dense.pack (R.drop 16) 6395 35 2 1 0 = vR21_16 :=
  Dense.suffix (start := 16) (count := 8) qR21_24 pR21_16

private noncomputable def vR21_8 : Nat :=
  sevenBlock! R 6395 35 2 1 8 8 vR21_16

private theorem pR21_8 :
    Dense.pack ((R.drop 8).take 8) 6395 35 2 1 vR21_16 = vR21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_8 : Dense.pack (R.drop 8) 6395 35 2 1 0 = vR21_8 :=
  Dense.suffix (start := 8) (count := 8) qR21_16 pR21_8

private theorem pR21_0 :
    Dense.pack (R.take 8) 6395 35 2 1 vR21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_0 : Dense.pack R 6395 35 2 1 0 = result21 :=
  Dense.first (count := 8) qR21_8 pR21_0

private theorem check21 : Dense.widePack L 6395 35 2 1 0 = Dense.widePack R 6395 35 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL21_0,qR21_0]

private noncomputable def vL22_136 : Nat :=
  sevenBlock! L 6395 26 2 2 136 1 0

private theorem qL22_136 : Dense.pack (L.drop 136) 6395 26 2 2 0 = vL22_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL22_128 : Nat :=
  sevenBlock! L 6395 26 2 2 128 8 vL22_136

private theorem pL22_128 :
    Dense.pack ((L.drop 128).take 8) 6395 26 2 2 vL22_136 = vL22_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_128 : Dense.pack (L.drop 128) 6395 26 2 2 0 = vL22_128 :=
  Dense.suffix (start := 128) (count := 8) qL22_136 pL22_128

private noncomputable def vL22_120 : Nat :=
  sevenBlock! L 6395 26 2 2 120 8 vL22_128

private theorem pL22_120 :
    Dense.pack ((L.drop 120).take 8) 6395 26 2 2 vL22_128 = vL22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_120 : Dense.pack (L.drop 120) 6395 26 2 2 0 = vL22_120 :=
  Dense.suffix (start := 120) (count := 8) qL22_128 pL22_120

private noncomputable def vL22_112 : Nat :=
  sevenBlock! L 6395 26 2 2 112 8 vL22_120

private theorem pL22_112 :
    Dense.pack ((L.drop 112).take 8) 6395 26 2 2 vL22_120 = vL22_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_112 : Dense.pack (L.drop 112) 6395 26 2 2 0 = vL22_112 :=
  Dense.suffix (start := 112) (count := 8) qL22_120 pL22_112

private noncomputable def vL22_104 : Nat :=
  sevenBlock! L 6395 26 2 2 104 8 vL22_112

private theorem pL22_104 :
    Dense.pack ((L.drop 104).take 8) 6395 26 2 2 vL22_112 = vL22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_104 : Dense.pack (L.drop 104) 6395 26 2 2 0 = vL22_104 :=
  Dense.suffix (start := 104) (count := 8) qL22_112 pL22_104

private noncomputable def vL22_96 : Nat :=
  sevenBlock! L 6395 26 2 2 96 8 vL22_104

private theorem pL22_96 :
    Dense.pack ((L.drop 96).take 8) 6395 26 2 2 vL22_104 = vL22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_96 : Dense.pack (L.drop 96) 6395 26 2 2 0 = vL22_96 :=
  Dense.suffix (start := 96) (count := 8) qL22_104 pL22_96

private noncomputable def vL22_88 : Nat :=
  sevenBlock! L 6395 26 2 2 88 8 vL22_96

private theorem pL22_88 :
    Dense.pack ((L.drop 88).take 8) 6395 26 2 2 vL22_96 = vL22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_88 : Dense.pack (L.drop 88) 6395 26 2 2 0 = vL22_88 :=
  Dense.suffix (start := 88) (count := 8) qL22_96 pL22_88

private noncomputable def vL22_80 : Nat :=
  sevenBlock! L 6395 26 2 2 80 8 vL22_88

private theorem pL22_80 :
    Dense.pack ((L.drop 80).take 8) 6395 26 2 2 vL22_88 = vL22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_80 : Dense.pack (L.drop 80) 6395 26 2 2 0 = vL22_80 :=
  Dense.suffix (start := 80) (count := 8) qL22_88 pL22_80

private noncomputable def vL22_72 : Nat :=
  sevenBlock! L 6395 26 2 2 72 8 vL22_80

private theorem pL22_72 :
    Dense.pack ((L.drop 72).take 8) 6395 26 2 2 vL22_80 = vL22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_72 : Dense.pack (L.drop 72) 6395 26 2 2 0 = vL22_72 :=
  Dense.suffix (start := 72) (count := 8) qL22_80 pL22_72

private noncomputable def vL22_64 : Nat :=
  sevenBlock! L 6395 26 2 2 64 8 vL22_72

private theorem pL22_64 :
    Dense.pack ((L.drop 64).take 8) 6395 26 2 2 vL22_72 = vL22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_64 : Dense.pack (L.drop 64) 6395 26 2 2 0 = vL22_64 :=
  Dense.suffix (start := 64) (count := 8) qL22_72 pL22_64

private noncomputable def vL22_56 : Nat :=
  sevenBlock! L 6395 26 2 2 56 8 vL22_64

private theorem pL22_56 :
    Dense.pack ((L.drop 56).take 8) 6395 26 2 2 vL22_64 = vL22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_56 : Dense.pack (L.drop 56) 6395 26 2 2 0 = vL22_56 :=
  Dense.suffix (start := 56) (count := 8) qL22_64 pL22_56

private noncomputable def vL22_48 : Nat :=
  sevenBlock! L 6395 26 2 2 48 8 vL22_56

private theorem pL22_48 :
    Dense.pack ((L.drop 48).take 8) 6395 26 2 2 vL22_56 = vL22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_48 : Dense.pack (L.drop 48) 6395 26 2 2 0 = vL22_48 :=
  Dense.suffix (start := 48) (count := 8) qL22_56 pL22_48

private noncomputable def vL22_40 : Nat :=
  sevenBlock! L 6395 26 2 2 40 8 vL22_48

private theorem pL22_40 :
    Dense.pack ((L.drop 40).take 8) 6395 26 2 2 vL22_48 = vL22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_40 : Dense.pack (L.drop 40) 6395 26 2 2 0 = vL22_40 :=
  Dense.suffix (start := 40) (count := 8) qL22_48 pL22_40

private noncomputable def vL22_32 : Nat :=
  sevenBlock! L 6395 26 2 2 32 8 vL22_40

private theorem pL22_32 :
    Dense.pack ((L.drop 32).take 8) 6395 26 2 2 vL22_40 = vL22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_32 : Dense.pack (L.drop 32) 6395 26 2 2 0 = vL22_32 :=
  Dense.suffix (start := 32) (count := 8) qL22_40 pL22_32

private noncomputable def vL22_24 : Nat :=
  sevenBlock! L 6395 26 2 2 24 8 vL22_32

private theorem pL22_24 :
    Dense.pack ((L.drop 24).take 8) 6395 26 2 2 vL22_32 = vL22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_24 : Dense.pack (L.drop 24) 6395 26 2 2 0 = vL22_24 :=
  Dense.suffix (start := 24) (count := 8) qL22_32 pL22_24

private noncomputable def vL22_16 : Nat :=
  sevenBlock! L 6395 26 2 2 16 8 vL22_24

private theorem pL22_16 :
    Dense.pack ((L.drop 16).take 8) 6395 26 2 2 vL22_24 = vL22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_16 : Dense.pack (L.drop 16) 6395 26 2 2 0 = vL22_16 :=
  Dense.suffix (start := 16) (count := 8) qL22_24 pL22_16

private noncomputable def vL22_8 : Nat :=
  sevenBlock! L 6395 26 2 2 8 8 vL22_16

private theorem pL22_8 :
    Dense.pack ((L.drop 8).take 8) 6395 26 2 2 vL22_16 = vL22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_8 : Dense.pack (L.drop 8) 6395 26 2 2 0 = vL22_8 :=
  Dense.suffix (start := 8) (count := 8) qL22_16 pL22_8

private noncomputable def result22 : Nat :=
  sevenBlock! L 6395 26 2 2 0 8 vL22_8

private theorem pL22_0 :
    Dense.pack (L.take 8) 6395 26 2 2 vL22_8 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_0 : Dense.pack L 6395 26 2 2 0 = result22 :=
  Dense.first (count := 8) qL22_8 pL22_0

private noncomputable def vR22_136 : Nat :=
  sevenBlock! R 6395 26 2 2 136 1 0

private theorem qR22_136 : Dense.pack (R.drop 136) 6395 26 2 2 0 = vR22_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR22_128 : Nat :=
  sevenBlock! R 6395 26 2 2 128 8 vR22_136

private theorem pR22_128 :
    Dense.pack ((R.drop 128).take 8) 6395 26 2 2 vR22_136 = vR22_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_128 : Dense.pack (R.drop 128) 6395 26 2 2 0 = vR22_128 :=
  Dense.suffix (start := 128) (count := 8) qR22_136 pR22_128

private noncomputable def vR22_120 : Nat :=
  sevenBlock! R 6395 26 2 2 120 8 vR22_128

private theorem pR22_120 :
    Dense.pack ((R.drop 120).take 8) 6395 26 2 2 vR22_128 = vR22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_120 : Dense.pack (R.drop 120) 6395 26 2 2 0 = vR22_120 :=
  Dense.suffix (start := 120) (count := 8) qR22_128 pR22_120

private noncomputable def vR22_112 : Nat :=
  sevenBlock! R 6395 26 2 2 112 8 vR22_120

private theorem pR22_112 :
    Dense.pack ((R.drop 112).take 8) 6395 26 2 2 vR22_120 = vR22_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_112 : Dense.pack (R.drop 112) 6395 26 2 2 0 = vR22_112 :=
  Dense.suffix (start := 112) (count := 8) qR22_120 pR22_112

private noncomputable def vR22_104 : Nat :=
  sevenBlock! R 6395 26 2 2 104 8 vR22_112

private theorem pR22_104 :
    Dense.pack ((R.drop 104).take 8) 6395 26 2 2 vR22_112 = vR22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_104 : Dense.pack (R.drop 104) 6395 26 2 2 0 = vR22_104 :=
  Dense.suffix (start := 104) (count := 8) qR22_112 pR22_104

private noncomputable def vR22_96 : Nat :=
  sevenBlock! R 6395 26 2 2 96 8 vR22_104

private theorem pR22_96 :
    Dense.pack ((R.drop 96).take 8) 6395 26 2 2 vR22_104 = vR22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_96 : Dense.pack (R.drop 96) 6395 26 2 2 0 = vR22_96 :=
  Dense.suffix (start := 96) (count := 8) qR22_104 pR22_96

private noncomputable def vR22_88 : Nat :=
  sevenBlock! R 6395 26 2 2 88 8 vR22_96

private theorem pR22_88 :
    Dense.pack ((R.drop 88).take 8) 6395 26 2 2 vR22_96 = vR22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_88 : Dense.pack (R.drop 88) 6395 26 2 2 0 = vR22_88 :=
  Dense.suffix (start := 88) (count := 8) qR22_96 pR22_88

private noncomputable def vR22_80 : Nat :=
  sevenBlock! R 6395 26 2 2 80 8 vR22_88

private theorem pR22_80 :
    Dense.pack ((R.drop 80).take 8) 6395 26 2 2 vR22_88 = vR22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_80 : Dense.pack (R.drop 80) 6395 26 2 2 0 = vR22_80 :=
  Dense.suffix (start := 80) (count := 8) qR22_88 pR22_80

private noncomputable def vR22_72 : Nat :=
  sevenBlock! R 6395 26 2 2 72 8 vR22_80

private theorem pR22_72 :
    Dense.pack ((R.drop 72).take 8) 6395 26 2 2 vR22_80 = vR22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_72 : Dense.pack (R.drop 72) 6395 26 2 2 0 = vR22_72 :=
  Dense.suffix (start := 72) (count := 8) qR22_80 pR22_72

private noncomputable def vR22_64 : Nat :=
  sevenBlock! R 6395 26 2 2 64 8 vR22_72

private theorem pR22_64 :
    Dense.pack ((R.drop 64).take 8) 6395 26 2 2 vR22_72 = vR22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_64 : Dense.pack (R.drop 64) 6395 26 2 2 0 = vR22_64 :=
  Dense.suffix (start := 64) (count := 8) qR22_72 pR22_64

private noncomputable def vR22_56 : Nat :=
  sevenBlock! R 6395 26 2 2 56 8 vR22_64

private theorem pR22_56 :
    Dense.pack ((R.drop 56).take 8) 6395 26 2 2 vR22_64 = vR22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_56 : Dense.pack (R.drop 56) 6395 26 2 2 0 = vR22_56 :=
  Dense.suffix (start := 56) (count := 8) qR22_64 pR22_56

private noncomputable def vR22_48 : Nat :=
  sevenBlock! R 6395 26 2 2 48 8 vR22_56

private theorem pR22_48 :
    Dense.pack ((R.drop 48).take 8) 6395 26 2 2 vR22_56 = vR22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_48 : Dense.pack (R.drop 48) 6395 26 2 2 0 = vR22_48 :=
  Dense.suffix (start := 48) (count := 8) qR22_56 pR22_48

private noncomputable def vR22_40 : Nat :=
  sevenBlock! R 6395 26 2 2 40 8 vR22_48

private theorem pR22_40 :
    Dense.pack ((R.drop 40).take 8) 6395 26 2 2 vR22_48 = vR22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_40 : Dense.pack (R.drop 40) 6395 26 2 2 0 = vR22_40 :=
  Dense.suffix (start := 40) (count := 8) qR22_48 pR22_40

private noncomputable def vR22_32 : Nat :=
  sevenBlock! R 6395 26 2 2 32 8 vR22_40

private theorem pR22_32 :
    Dense.pack ((R.drop 32).take 8) 6395 26 2 2 vR22_40 = vR22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_32 : Dense.pack (R.drop 32) 6395 26 2 2 0 = vR22_32 :=
  Dense.suffix (start := 32) (count := 8) qR22_40 pR22_32

private noncomputable def vR22_24 : Nat :=
  sevenBlock! R 6395 26 2 2 24 8 vR22_32

private theorem pR22_24 :
    Dense.pack ((R.drop 24).take 8) 6395 26 2 2 vR22_32 = vR22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_24 : Dense.pack (R.drop 24) 6395 26 2 2 0 = vR22_24 :=
  Dense.suffix (start := 24) (count := 8) qR22_32 pR22_24

private noncomputable def vR22_16 : Nat :=
  sevenBlock! R 6395 26 2 2 16 8 vR22_24

private theorem pR22_16 :
    Dense.pack ((R.drop 16).take 8) 6395 26 2 2 vR22_24 = vR22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_16 : Dense.pack (R.drop 16) 6395 26 2 2 0 = vR22_16 :=
  Dense.suffix (start := 16) (count := 8) qR22_24 pR22_16

private noncomputable def vR22_8 : Nat :=
  sevenBlock! R 6395 26 2 2 8 8 vR22_16

private theorem pR22_8 :
    Dense.pack ((R.drop 8).take 8) 6395 26 2 2 vR22_16 = vR22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_8 : Dense.pack (R.drop 8) 6395 26 2 2 0 = vR22_8 :=
  Dense.suffix (start := 8) (count := 8) qR22_16 pR22_8

private theorem pR22_0 :
    Dense.pack (R.take 8) 6395 26 2 2 vR22_8 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_0 : Dense.pack R 6395 26 2 2 0 = result22 :=
  Dense.first (count := 8) qR22_8 pR22_0

private theorem check22 : Dense.widePack L 6395 26 2 2 0 = Dense.widePack R 6395 26 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL22_0,qR22_0]

private noncomputable def vL23_136 : Nat :=
  sevenBlock! L 6395 26 2 3 136 1 0

private theorem qL23_136 : Dense.pack (L.drop 136) 6395 26 2 3 0 = vL23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL23_128 : Nat :=
  sevenBlock! L 6395 26 2 3 128 8 vL23_136

private theorem pL23_128 :
    Dense.pack ((L.drop 128).take 8) 6395 26 2 3 vL23_136 = vL23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_128 : Dense.pack (L.drop 128) 6395 26 2 3 0 = vL23_128 :=
  Dense.suffix (start := 128) (count := 8) qL23_136 pL23_128

private noncomputable def vL23_120 : Nat :=
  sevenBlock! L 6395 26 2 3 120 8 vL23_128

private theorem pL23_120 :
    Dense.pack ((L.drop 120).take 8) 6395 26 2 3 vL23_128 = vL23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_120 : Dense.pack (L.drop 120) 6395 26 2 3 0 = vL23_120 :=
  Dense.suffix (start := 120) (count := 8) qL23_128 pL23_120

private noncomputable def vL23_112 : Nat :=
  sevenBlock! L 6395 26 2 3 112 8 vL23_120

private theorem pL23_112 :
    Dense.pack ((L.drop 112).take 8) 6395 26 2 3 vL23_120 = vL23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_112 : Dense.pack (L.drop 112) 6395 26 2 3 0 = vL23_112 :=
  Dense.suffix (start := 112) (count := 8) qL23_120 pL23_112

private noncomputable def vL23_104 : Nat :=
  sevenBlock! L 6395 26 2 3 104 8 vL23_112

private theorem pL23_104 :
    Dense.pack ((L.drop 104).take 8) 6395 26 2 3 vL23_112 = vL23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_104 : Dense.pack (L.drop 104) 6395 26 2 3 0 = vL23_104 :=
  Dense.suffix (start := 104) (count := 8) qL23_112 pL23_104

private noncomputable def vL23_96 : Nat :=
  sevenBlock! L 6395 26 2 3 96 8 vL23_104

private theorem pL23_96 :
    Dense.pack ((L.drop 96).take 8) 6395 26 2 3 vL23_104 = vL23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_96 : Dense.pack (L.drop 96) 6395 26 2 3 0 = vL23_96 :=
  Dense.suffix (start := 96) (count := 8) qL23_104 pL23_96

private noncomputable def vL23_88 : Nat :=
  sevenBlock! L 6395 26 2 3 88 8 vL23_96

private theorem pL23_88 :
    Dense.pack ((L.drop 88).take 8) 6395 26 2 3 vL23_96 = vL23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_88 : Dense.pack (L.drop 88) 6395 26 2 3 0 = vL23_88 :=
  Dense.suffix (start := 88) (count := 8) qL23_96 pL23_88

private noncomputable def vL23_80 : Nat :=
  sevenBlock! L 6395 26 2 3 80 8 vL23_88

private theorem pL23_80 :
    Dense.pack ((L.drop 80).take 8) 6395 26 2 3 vL23_88 = vL23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_80 : Dense.pack (L.drop 80) 6395 26 2 3 0 = vL23_80 :=
  Dense.suffix (start := 80) (count := 8) qL23_88 pL23_80

private noncomputable def vL23_72 : Nat :=
  sevenBlock! L 6395 26 2 3 72 8 vL23_80

private theorem pL23_72 :
    Dense.pack ((L.drop 72).take 8) 6395 26 2 3 vL23_80 = vL23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_72 : Dense.pack (L.drop 72) 6395 26 2 3 0 = vL23_72 :=
  Dense.suffix (start := 72) (count := 8) qL23_80 pL23_72

private noncomputable def vL23_64 : Nat :=
  sevenBlock! L 6395 26 2 3 64 8 vL23_72

private theorem pL23_64 :
    Dense.pack ((L.drop 64).take 8) 6395 26 2 3 vL23_72 = vL23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_64 : Dense.pack (L.drop 64) 6395 26 2 3 0 = vL23_64 :=
  Dense.suffix (start := 64) (count := 8) qL23_72 pL23_64

private noncomputable def vL23_56 : Nat :=
  sevenBlock! L 6395 26 2 3 56 8 vL23_64

private theorem pL23_56 :
    Dense.pack ((L.drop 56).take 8) 6395 26 2 3 vL23_64 = vL23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_56 : Dense.pack (L.drop 56) 6395 26 2 3 0 = vL23_56 :=
  Dense.suffix (start := 56) (count := 8) qL23_64 pL23_56

private noncomputable def vL23_48 : Nat :=
  sevenBlock! L 6395 26 2 3 48 8 vL23_56

private theorem pL23_48 :
    Dense.pack ((L.drop 48).take 8) 6395 26 2 3 vL23_56 = vL23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_48 : Dense.pack (L.drop 48) 6395 26 2 3 0 = vL23_48 :=
  Dense.suffix (start := 48) (count := 8) qL23_56 pL23_48

private noncomputable def vL23_40 : Nat :=
  sevenBlock! L 6395 26 2 3 40 8 vL23_48

private theorem pL23_40 :
    Dense.pack ((L.drop 40).take 8) 6395 26 2 3 vL23_48 = vL23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_40 : Dense.pack (L.drop 40) 6395 26 2 3 0 = vL23_40 :=
  Dense.suffix (start := 40) (count := 8) qL23_48 pL23_40

private noncomputable def vL23_32 : Nat :=
  sevenBlock! L 6395 26 2 3 32 8 vL23_40

private theorem pL23_32 :
    Dense.pack ((L.drop 32).take 8) 6395 26 2 3 vL23_40 = vL23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_32 : Dense.pack (L.drop 32) 6395 26 2 3 0 = vL23_32 :=
  Dense.suffix (start := 32) (count := 8) qL23_40 pL23_32

private noncomputable def vL23_24 : Nat :=
  sevenBlock! L 6395 26 2 3 24 8 vL23_32

private theorem pL23_24 :
    Dense.pack ((L.drop 24).take 8) 6395 26 2 3 vL23_32 = vL23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_24 : Dense.pack (L.drop 24) 6395 26 2 3 0 = vL23_24 :=
  Dense.suffix (start := 24) (count := 8) qL23_32 pL23_24

private noncomputable def vL23_16 : Nat :=
  sevenBlock! L 6395 26 2 3 16 8 vL23_24

private theorem pL23_16 :
    Dense.pack ((L.drop 16).take 8) 6395 26 2 3 vL23_24 = vL23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_16 : Dense.pack (L.drop 16) 6395 26 2 3 0 = vL23_16 :=
  Dense.suffix (start := 16) (count := 8) qL23_24 pL23_16

private noncomputable def vL23_8 : Nat :=
  sevenBlock! L 6395 26 2 3 8 8 vL23_16

private theorem pL23_8 :
    Dense.pack ((L.drop 8).take 8) 6395 26 2 3 vL23_16 = vL23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_8 : Dense.pack (L.drop 8) 6395 26 2 3 0 = vL23_8 :=
  Dense.suffix (start := 8) (count := 8) qL23_16 pL23_8

private noncomputable def result23 : Nat :=
  sevenBlock! L 6395 26 2 3 0 8 vL23_8

private theorem pL23_0 :
    Dense.pack (L.take 8) 6395 26 2 3 vL23_8 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_0 : Dense.pack L 6395 26 2 3 0 = result23 :=
  Dense.first (count := 8) qL23_8 pL23_0

private noncomputable def vR23_136 : Nat :=
  sevenBlock! R 6395 26 2 3 136 1 0

private theorem qR23_136 : Dense.pack (R.drop 136) 6395 26 2 3 0 = vR23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR23_128 : Nat :=
  sevenBlock! R 6395 26 2 3 128 8 vR23_136

private theorem pR23_128 :
    Dense.pack ((R.drop 128).take 8) 6395 26 2 3 vR23_136 = vR23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_128 : Dense.pack (R.drop 128) 6395 26 2 3 0 = vR23_128 :=
  Dense.suffix (start := 128) (count := 8) qR23_136 pR23_128

private noncomputable def vR23_120 : Nat :=
  sevenBlock! R 6395 26 2 3 120 8 vR23_128

private theorem pR23_120 :
    Dense.pack ((R.drop 120).take 8) 6395 26 2 3 vR23_128 = vR23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_120 : Dense.pack (R.drop 120) 6395 26 2 3 0 = vR23_120 :=
  Dense.suffix (start := 120) (count := 8) qR23_128 pR23_120

private noncomputable def vR23_112 : Nat :=
  sevenBlock! R 6395 26 2 3 112 8 vR23_120

private theorem pR23_112 :
    Dense.pack ((R.drop 112).take 8) 6395 26 2 3 vR23_120 = vR23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_112 : Dense.pack (R.drop 112) 6395 26 2 3 0 = vR23_112 :=
  Dense.suffix (start := 112) (count := 8) qR23_120 pR23_112

private noncomputable def vR23_104 : Nat :=
  sevenBlock! R 6395 26 2 3 104 8 vR23_112

private theorem pR23_104 :
    Dense.pack ((R.drop 104).take 8) 6395 26 2 3 vR23_112 = vR23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_104 : Dense.pack (R.drop 104) 6395 26 2 3 0 = vR23_104 :=
  Dense.suffix (start := 104) (count := 8) qR23_112 pR23_104

private noncomputable def vR23_96 : Nat :=
  sevenBlock! R 6395 26 2 3 96 8 vR23_104

private theorem pR23_96 :
    Dense.pack ((R.drop 96).take 8) 6395 26 2 3 vR23_104 = vR23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_96 : Dense.pack (R.drop 96) 6395 26 2 3 0 = vR23_96 :=
  Dense.suffix (start := 96) (count := 8) qR23_104 pR23_96

private noncomputable def vR23_88 : Nat :=
  sevenBlock! R 6395 26 2 3 88 8 vR23_96

private theorem pR23_88 :
    Dense.pack ((R.drop 88).take 8) 6395 26 2 3 vR23_96 = vR23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_88 : Dense.pack (R.drop 88) 6395 26 2 3 0 = vR23_88 :=
  Dense.suffix (start := 88) (count := 8) qR23_96 pR23_88

private noncomputable def vR23_80 : Nat :=
  sevenBlock! R 6395 26 2 3 80 8 vR23_88

private theorem pR23_80 :
    Dense.pack ((R.drop 80).take 8) 6395 26 2 3 vR23_88 = vR23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_80 : Dense.pack (R.drop 80) 6395 26 2 3 0 = vR23_80 :=
  Dense.suffix (start := 80) (count := 8) qR23_88 pR23_80

private noncomputable def vR23_72 : Nat :=
  sevenBlock! R 6395 26 2 3 72 8 vR23_80

private theorem pR23_72 :
    Dense.pack ((R.drop 72).take 8) 6395 26 2 3 vR23_80 = vR23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_72 : Dense.pack (R.drop 72) 6395 26 2 3 0 = vR23_72 :=
  Dense.suffix (start := 72) (count := 8) qR23_80 pR23_72

private noncomputable def vR23_64 : Nat :=
  sevenBlock! R 6395 26 2 3 64 8 vR23_72

private theorem pR23_64 :
    Dense.pack ((R.drop 64).take 8) 6395 26 2 3 vR23_72 = vR23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_64 : Dense.pack (R.drop 64) 6395 26 2 3 0 = vR23_64 :=
  Dense.suffix (start := 64) (count := 8) qR23_72 pR23_64

private noncomputable def vR23_56 : Nat :=
  sevenBlock! R 6395 26 2 3 56 8 vR23_64

private theorem pR23_56 :
    Dense.pack ((R.drop 56).take 8) 6395 26 2 3 vR23_64 = vR23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_56 : Dense.pack (R.drop 56) 6395 26 2 3 0 = vR23_56 :=
  Dense.suffix (start := 56) (count := 8) qR23_64 pR23_56

private noncomputable def vR23_48 : Nat :=
  sevenBlock! R 6395 26 2 3 48 8 vR23_56

private theorem pR23_48 :
    Dense.pack ((R.drop 48).take 8) 6395 26 2 3 vR23_56 = vR23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_48 : Dense.pack (R.drop 48) 6395 26 2 3 0 = vR23_48 :=
  Dense.suffix (start := 48) (count := 8) qR23_56 pR23_48

private noncomputable def vR23_40 : Nat :=
  sevenBlock! R 6395 26 2 3 40 8 vR23_48

private theorem pR23_40 :
    Dense.pack ((R.drop 40).take 8) 6395 26 2 3 vR23_48 = vR23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_40 : Dense.pack (R.drop 40) 6395 26 2 3 0 = vR23_40 :=
  Dense.suffix (start := 40) (count := 8) qR23_48 pR23_40

private noncomputable def vR23_32 : Nat :=
  sevenBlock! R 6395 26 2 3 32 8 vR23_40

private theorem pR23_32 :
    Dense.pack ((R.drop 32).take 8) 6395 26 2 3 vR23_40 = vR23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_32 : Dense.pack (R.drop 32) 6395 26 2 3 0 = vR23_32 :=
  Dense.suffix (start := 32) (count := 8) qR23_40 pR23_32

private noncomputable def vR23_24 : Nat :=
  sevenBlock! R 6395 26 2 3 24 8 vR23_32

private theorem pR23_24 :
    Dense.pack ((R.drop 24).take 8) 6395 26 2 3 vR23_32 = vR23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_24 : Dense.pack (R.drop 24) 6395 26 2 3 0 = vR23_24 :=
  Dense.suffix (start := 24) (count := 8) qR23_32 pR23_24

private noncomputable def vR23_16 : Nat :=
  sevenBlock! R 6395 26 2 3 16 8 vR23_24

private theorem pR23_16 :
    Dense.pack ((R.drop 16).take 8) 6395 26 2 3 vR23_24 = vR23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_16 : Dense.pack (R.drop 16) 6395 26 2 3 0 = vR23_16 :=
  Dense.suffix (start := 16) (count := 8) qR23_24 pR23_16

private noncomputable def vR23_8 : Nat :=
  sevenBlock! R 6395 26 2 3 8 8 vR23_16

private theorem pR23_8 :
    Dense.pack ((R.drop 8).take 8) 6395 26 2 3 vR23_16 = vR23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_8 : Dense.pack (R.drop 8) 6395 26 2 3 0 = vR23_8 :=
  Dense.suffix (start := 8) (count := 8) qR23_16 pR23_8

private theorem pR23_0 :
    Dense.pack (R.take 8) 6395 26 2 3 vR23_8 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_0 : Dense.pack R 6395 26 2 3 0 = result23 :=
  Dense.first (count := 8) qR23_8 pR23_0

private theorem check23 : Dense.widePack L 6395 26 2 3 0 = Dense.widePack R 6395 26 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL23_0,qR23_0]

private noncomputable def vL24_132 : Nat :=
  sevenBlock! L 6395 13 2 4 132 5 0

private theorem qL24_132 : Dense.pack (L.drop 132) 6395 13 2 4 0 = vL24_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL24_120 : Nat :=
  sevenBlock! L 6395 13 2 4 120 12 vL24_132

private theorem pL24_120 :
    Dense.pack ((L.drop 120).take 12) 6395 13 2 4 vL24_132 = vL24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_120 : Dense.pack (L.drop 120) 6395 13 2 4 0 = vL24_120 :=
  Dense.suffix (start := 120) (count := 12) qL24_132 pL24_120

private noncomputable def vL24_108 : Nat :=
  sevenBlock! L 6395 13 2 4 108 12 vL24_120

private theorem pL24_108 :
    Dense.pack ((L.drop 108).take 12) 6395 13 2 4 vL24_120 = vL24_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_108 : Dense.pack (L.drop 108) 6395 13 2 4 0 = vL24_108 :=
  Dense.suffix (start := 108) (count := 12) qL24_120 pL24_108

private noncomputable def vL24_96 : Nat :=
  sevenBlock! L 6395 13 2 4 96 12 vL24_108

private theorem pL24_96 :
    Dense.pack ((L.drop 96).take 12) 6395 13 2 4 vL24_108 = vL24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_96 : Dense.pack (L.drop 96) 6395 13 2 4 0 = vL24_96 :=
  Dense.suffix (start := 96) (count := 12) qL24_108 pL24_96

private noncomputable def vL24_84 : Nat :=
  sevenBlock! L 6395 13 2 4 84 12 vL24_96

private theorem pL24_84 :
    Dense.pack ((L.drop 84).take 12) 6395 13 2 4 vL24_96 = vL24_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_84 : Dense.pack (L.drop 84) 6395 13 2 4 0 = vL24_84 :=
  Dense.suffix (start := 84) (count := 12) qL24_96 pL24_84

private noncomputable def vL24_72 : Nat :=
  sevenBlock! L 6395 13 2 4 72 12 vL24_84

private theorem pL24_72 :
    Dense.pack ((L.drop 72).take 12) 6395 13 2 4 vL24_84 = vL24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_72 : Dense.pack (L.drop 72) 6395 13 2 4 0 = vL24_72 :=
  Dense.suffix (start := 72) (count := 12) qL24_84 pL24_72

private noncomputable def vL24_60 : Nat :=
  sevenBlock! L 6395 13 2 4 60 12 vL24_72

private theorem pL24_60 :
    Dense.pack ((L.drop 60).take 12) 6395 13 2 4 vL24_72 = vL24_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_60 : Dense.pack (L.drop 60) 6395 13 2 4 0 = vL24_60 :=
  Dense.suffix (start := 60) (count := 12) qL24_72 pL24_60

private noncomputable def vL24_48 : Nat :=
  sevenBlock! L 6395 13 2 4 48 12 vL24_60

private theorem pL24_48 :
    Dense.pack ((L.drop 48).take 12) 6395 13 2 4 vL24_60 = vL24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_48 : Dense.pack (L.drop 48) 6395 13 2 4 0 = vL24_48 :=
  Dense.suffix (start := 48) (count := 12) qL24_60 pL24_48

private noncomputable def vL24_36 : Nat :=
  sevenBlock! L 6395 13 2 4 36 12 vL24_48

private theorem pL24_36 :
    Dense.pack ((L.drop 36).take 12) 6395 13 2 4 vL24_48 = vL24_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_36 : Dense.pack (L.drop 36) 6395 13 2 4 0 = vL24_36 :=
  Dense.suffix (start := 36) (count := 12) qL24_48 pL24_36

private noncomputable def vL24_24 : Nat :=
  sevenBlock! L 6395 13 2 4 24 12 vL24_36

private theorem pL24_24 :
    Dense.pack ((L.drop 24).take 12) 6395 13 2 4 vL24_36 = vL24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_24 : Dense.pack (L.drop 24) 6395 13 2 4 0 = vL24_24 :=
  Dense.suffix (start := 24) (count := 12) qL24_36 pL24_24

private noncomputable def vL24_12 : Nat :=
  sevenBlock! L 6395 13 2 4 12 12 vL24_24

private theorem pL24_12 :
    Dense.pack ((L.drop 12).take 12) 6395 13 2 4 vL24_24 = vL24_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_12 : Dense.pack (L.drop 12) 6395 13 2 4 0 = vL24_12 :=
  Dense.suffix (start := 12) (count := 12) qL24_24 pL24_12

private noncomputable def result24 : Nat :=
  sevenBlock! L 6395 13 2 4 0 12 vL24_12

private theorem pL24_0 :
    Dense.pack (L.take 12) 6395 13 2 4 vL24_12 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_0 : Dense.pack L 6395 13 2 4 0 = result24 :=
  Dense.first (count := 12) qL24_12 pL24_0

private noncomputable def vR24_132 : Nat :=
  sevenBlock! R 6395 13 2 4 132 5 0

private theorem qR24_132 : Dense.pack (R.drop 132) 6395 13 2 4 0 = vR24_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR24_120 : Nat :=
  sevenBlock! R 6395 13 2 4 120 12 vR24_132

private theorem pR24_120 :
    Dense.pack ((R.drop 120).take 12) 6395 13 2 4 vR24_132 = vR24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_120 : Dense.pack (R.drop 120) 6395 13 2 4 0 = vR24_120 :=
  Dense.suffix (start := 120) (count := 12) qR24_132 pR24_120

private noncomputable def vR24_108 : Nat :=
  sevenBlock! R 6395 13 2 4 108 12 vR24_120

private theorem pR24_108 :
    Dense.pack ((R.drop 108).take 12) 6395 13 2 4 vR24_120 = vR24_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_108 : Dense.pack (R.drop 108) 6395 13 2 4 0 = vR24_108 :=
  Dense.suffix (start := 108) (count := 12) qR24_120 pR24_108

private noncomputable def vR24_96 : Nat :=
  sevenBlock! R 6395 13 2 4 96 12 vR24_108

private theorem pR24_96 :
    Dense.pack ((R.drop 96).take 12) 6395 13 2 4 vR24_108 = vR24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_96 : Dense.pack (R.drop 96) 6395 13 2 4 0 = vR24_96 :=
  Dense.suffix (start := 96) (count := 12) qR24_108 pR24_96

private noncomputable def vR24_84 : Nat :=
  sevenBlock! R 6395 13 2 4 84 12 vR24_96

private theorem pR24_84 :
    Dense.pack ((R.drop 84).take 12) 6395 13 2 4 vR24_96 = vR24_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_84 : Dense.pack (R.drop 84) 6395 13 2 4 0 = vR24_84 :=
  Dense.suffix (start := 84) (count := 12) qR24_96 pR24_84

private noncomputable def vR24_72 : Nat :=
  sevenBlock! R 6395 13 2 4 72 12 vR24_84

private theorem pR24_72 :
    Dense.pack ((R.drop 72).take 12) 6395 13 2 4 vR24_84 = vR24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_72 : Dense.pack (R.drop 72) 6395 13 2 4 0 = vR24_72 :=
  Dense.suffix (start := 72) (count := 12) qR24_84 pR24_72

private noncomputable def vR24_60 : Nat :=
  sevenBlock! R 6395 13 2 4 60 12 vR24_72

private theorem pR24_60 :
    Dense.pack ((R.drop 60).take 12) 6395 13 2 4 vR24_72 = vR24_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_60 : Dense.pack (R.drop 60) 6395 13 2 4 0 = vR24_60 :=
  Dense.suffix (start := 60) (count := 12) qR24_72 pR24_60

private noncomputable def vR24_48 : Nat :=
  sevenBlock! R 6395 13 2 4 48 12 vR24_60

private theorem pR24_48 :
    Dense.pack ((R.drop 48).take 12) 6395 13 2 4 vR24_60 = vR24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_48 : Dense.pack (R.drop 48) 6395 13 2 4 0 = vR24_48 :=
  Dense.suffix (start := 48) (count := 12) qR24_60 pR24_48

private noncomputable def vR24_36 : Nat :=
  sevenBlock! R 6395 13 2 4 36 12 vR24_48

private theorem pR24_36 :
    Dense.pack ((R.drop 36).take 12) 6395 13 2 4 vR24_48 = vR24_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_36 : Dense.pack (R.drop 36) 6395 13 2 4 0 = vR24_36 :=
  Dense.suffix (start := 36) (count := 12) qR24_48 pR24_36

private noncomputable def vR24_24 : Nat :=
  sevenBlock! R 6395 13 2 4 24 12 vR24_36

private theorem pR24_24 :
    Dense.pack ((R.drop 24).take 12) 6395 13 2 4 vR24_36 = vR24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_24 : Dense.pack (R.drop 24) 6395 13 2 4 0 = vR24_24 :=
  Dense.suffix (start := 24) (count := 12) qR24_36 pR24_24

private noncomputable def vR24_12 : Nat :=
  sevenBlock! R 6395 13 2 4 12 12 vR24_24

private theorem pR24_12 :
    Dense.pack ((R.drop 12).take 12) 6395 13 2 4 vR24_24 = vR24_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_12 : Dense.pack (R.drop 12) 6395 13 2 4 0 = vR24_12 :=
  Dense.suffix (start := 12) (count := 12) qR24_24 pR24_12

private theorem pR24_0 :
    Dense.pack (R.take 12) 6395 13 2 4 vR24_12 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_0 : Dense.pack R 6395 13 2 4 0 = result24 :=
  Dense.first (count := 12) qR24_12 pR24_0

private theorem check24 : Dense.widePack L 6395 13 2 4 0 = Dense.widePack R 6395 13 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL24_0,qR24_0]

private noncomputable def vL25_132 : Nat :=
  sevenBlock! L 6395 21 2 5 132 5 0

private theorem qL25_132 : Dense.pack (L.drop 132) 6395 21 2 5 0 = vL25_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL25_120 : Nat :=
  sevenBlock! L 6395 21 2 5 120 12 vL25_132

private theorem pL25_120 :
    Dense.pack ((L.drop 120).take 12) 6395 21 2 5 vL25_132 = vL25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_120 : Dense.pack (L.drop 120) 6395 21 2 5 0 = vL25_120 :=
  Dense.suffix (start := 120) (count := 12) qL25_132 pL25_120

private noncomputable def vL25_108 : Nat :=
  sevenBlock! L 6395 21 2 5 108 12 vL25_120

private theorem pL25_108 :
    Dense.pack ((L.drop 108).take 12) 6395 21 2 5 vL25_120 = vL25_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_108 : Dense.pack (L.drop 108) 6395 21 2 5 0 = vL25_108 :=
  Dense.suffix (start := 108) (count := 12) qL25_120 pL25_108

private noncomputable def vL25_96 : Nat :=
  sevenBlock! L 6395 21 2 5 96 12 vL25_108

private theorem pL25_96 :
    Dense.pack ((L.drop 96).take 12) 6395 21 2 5 vL25_108 = vL25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_96 : Dense.pack (L.drop 96) 6395 21 2 5 0 = vL25_96 :=
  Dense.suffix (start := 96) (count := 12) qL25_108 pL25_96

private noncomputable def vL25_84 : Nat :=
  sevenBlock! L 6395 21 2 5 84 12 vL25_96

private theorem pL25_84 :
    Dense.pack ((L.drop 84).take 12) 6395 21 2 5 vL25_96 = vL25_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_84 : Dense.pack (L.drop 84) 6395 21 2 5 0 = vL25_84 :=
  Dense.suffix (start := 84) (count := 12) qL25_96 pL25_84

private noncomputable def vL25_72 : Nat :=
  sevenBlock! L 6395 21 2 5 72 12 vL25_84

private theorem pL25_72 :
    Dense.pack ((L.drop 72).take 12) 6395 21 2 5 vL25_84 = vL25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_72 : Dense.pack (L.drop 72) 6395 21 2 5 0 = vL25_72 :=
  Dense.suffix (start := 72) (count := 12) qL25_84 pL25_72

private noncomputable def vL25_60 : Nat :=
  sevenBlock! L 6395 21 2 5 60 12 vL25_72

private theorem pL25_60 :
    Dense.pack ((L.drop 60).take 12) 6395 21 2 5 vL25_72 = vL25_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_60 : Dense.pack (L.drop 60) 6395 21 2 5 0 = vL25_60 :=
  Dense.suffix (start := 60) (count := 12) qL25_72 pL25_60

private noncomputable def vL25_48 : Nat :=
  sevenBlock! L 6395 21 2 5 48 12 vL25_60

private theorem pL25_48 :
    Dense.pack ((L.drop 48).take 12) 6395 21 2 5 vL25_60 = vL25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_48 : Dense.pack (L.drop 48) 6395 21 2 5 0 = vL25_48 :=
  Dense.suffix (start := 48) (count := 12) qL25_60 pL25_48

private noncomputable def vL25_36 : Nat :=
  sevenBlock! L 6395 21 2 5 36 12 vL25_48

private theorem pL25_36 :
    Dense.pack ((L.drop 36).take 12) 6395 21 2 5 vL25_48 = vL25_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_36 : Dense.pack (L.drop 36) 6395 21 2 5 0 = vL25_36 :=
  Dense.suffix (start := 36) (count := 12) qL25_48 pL25_36

private noncomputable def vL25_24 : Nat :=
  sevenBlock! L 6395 21 2 5 24 12 vL25_36

private theorem pL25_24 :
    Dense.pack ((L.drop 24).take 12) 6395 21 2 5 vL25_36 = vL25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_24 : Dense.pack (L.drop 24) 6395 21 2 5 0 = vL25_24 :=
  Dense.suffix (start := 24) (count := 12) qL25_36 pL25_24

private noncomputable def vL25_12 : Nat :=
  sevenBlock! L 6395 21 2 5 12 12 vL25_24

private theorem pL25_12 :
    Dense.pack ((L.drop 12).take 12) 6395 21 2 5 vL25_24 = vL25_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_12 : Dense.pack (L.drop 12) 6395 21 2 5 0 = vL25_12 :=
  Dense.suffix (start := 12) (count := 12) qL25_24 pL25_12

private noncomputable def result25 : Nat :=
  sevenBlock! L 6395 21 2 5 0 12 vL25_12

private theorem pL25_0 :
    Dense.pack (L.take 12) 6395 21 2 5 vL25_12 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_0 : Dense.pack L 6395 21 2 5 0 = result25 :=
  Dense.first (count := 12) qL25_12 pL25_0

private noncomputable def vR25_132 : Nat :=
  sevenBlock! R 6395 21 2 5 132 5 0

private theorem qR25_132 : Dense.pack (R.drop 132) 6395 21 2 5 0 = vR25_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR25_120 : Nat :=
  sevenBlock! R 6395 21 2 5 120 12 vR25_132

private theorem pR25_120 :
    Dense.pack ((R.drop 120).take 12) 6395 21 2 5 vR25_132 = vR25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_120 : Dense.pack (R.drop 120) 6395 21 2 5 0 = vR25_120 :=
  Dense.suffix (start := 120) (count := 12) qR25_132 pR25_120

private noncomputable def vR25_108 : Nat :=
  sevenBlock! R 6395 21 2 5 108 12 vR25_120

private theorem pR25_108 :
    Dense.pack ((R.drop 108).take 12) 6395 21 2 5 vR25_120 = vR25_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_108 : Dense.pack (R.drop 108) 6395 21 2 5 0 = vR25_108 :=
  Dense.suffix (start := 108) (count := 12) qR25_120 pR25_108

private noncomputable def vR25_96 : Nat :=
  sevenBlock! R 6395 21 2 5 96 12 vR25_108

private theorem pR25_96 :
    Dense.pack ((R.drop 96).take 12) 6395 21 2 5 vR25_108 = vR25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_96 : Dense.pack (R.drop 96) 6395 21 2 5 0 = vR25_96 :=
  Dense.suffix (start := 96) (count := 12) qR25_108 pR25_96

private noncomputable def vR25_84 : Nat :=
  sevenBlock! R 6395 21 2 5 84 12 vR25_96

private theorem pR25_84 :
    Dense.pack ((R.drop 84).take 12) 6395 21 2 5 vR25_96 = vR25_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_84 : Dense.pack (R.drop 84) 6395 21 2 5 0 = vR25_84 :=
  Dense.suffix (start := 84) (count := 12) qR25_96 pR25_84

private noncomputable def vR25_72 : Nat :=
  sevenBlock! R 6395 21 2 5 72 12 vR25_84

private theorem pR25_72 :
    Dense.pack ((R.drop 72).take 12) 6395 21 2 5 vR25_84 = vR25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_72 : Dense.pack (R.drop 72) 6395 21 2 5 0 = vR25_72 :=
  Dense.suffix (start := 72) (count := 12) qR25_84 pR25_72

private noncomputable def vR25_60 : Nat :=
  sevenBlock! R 6395 21 2 5 60 12 vR25_72

private theorem pR25_60 :
    Dense.pack ((R.drop 60).take 12) 6395 21 2 5 vR25_72 = vR25_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_60 : Dense.pack (R.drop 60) 6395 21 2 5 0 = vR25_60 :=
  Dense.suffix (start := 60) (count := 12) qR25_72 pR25_60

private noncomputable def vR25_48 : Nat :=
  sevenBlock! R 6395 21 2 5 48 12 vR25_60

private theorem pR25_48 :
    Dense.pack ((R.drop 48).take 12) 6395 21 2 5 vR25_60 = vR25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_48 : Dense.pack (R.drop 48) 6395 21 2 5 0 = vR25_48 :=
  Dense.suffix (start := 48) (count := 12) qR25_60 pR25_48

private noncomputable def vR25_36 : Nat :=
  sevenBlock! R 6395 21 2 5 36 12 vR25_48

private theorem pR25_36 :
    Dense.pack ((R.drop 36).take 12) 6395 21 2 5 vR25_48 = vR25_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_36 : Dense.pack (R.drop 36) 6395 21 2 5 0 = vR25_36 :=
  Dense.suffix (start := 36) (count := 12) qR25_48 pR25_36

private noncomputable def vR25_24 : Nat :=
  sevenBlock! R 6395 21 2 5 24 12 vR25_36

private theorem pR25_24 :
    Dense.pack ((R.drop 24).take 12) 6395 21 2 5 vR25_36 = vR25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_24 : Dense.pack (R.drop 24) 6395 21 2 5 0 = vR25_24 :=
  Dense.suffix (start := 24) (count := 12) qR25_36 pR25_24

private noncomputable def vR25_12 : Nat :=
  sevenBlock! R 6395 21 2 5 12 12 vR25_24

private theorem pR25_12 :
    Dense.pack ((R.drop 12).take 12) 6395 21 2 5 vR25_24 = vR25_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_12 : Dense.pack (R.drop 12) 6395 21 2 5 0 = vR25_12 :=
  Dense.suffix (start := 12) (count := 12) qR25_24 pR25_12

private theorem pR25_0 :
    Dense.pack (R.take 12) 6395 21 2 5 vR25_12 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_0 : Dense.pack R 6395 21 2 5 0 = result25 :=
  Dense.first (count := 12) qR25_12 pR25_0

private theorem check25 : Dense.widePack L 6395 21 2 5 0 = Dense.widePack R 6395 21 2 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL25_0,qR25_0]

theorem rowA2 : Signed.testRow L R 6395 m axis 2 = true := by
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

end Erdos699.Peaks.Eight.Sides1602.P136
