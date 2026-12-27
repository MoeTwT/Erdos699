module

public import Erdos699.EightEarlySides1602Poly136AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1602.P136
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL40_136 : Nat :=
  sevenBlock! L 6395 27 4 0 136 1 0

private theorem qL40_136 : Dense.pack (L.drop 136) 6395 27 4 0 0 = vL40_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL40_128 : Nat :=
  sevenBlock! L 6395 27 4 0 128 8 vL40_136

private theorem pL40_128 :
    Dense.pack ((L.drop 128).take 8) 6395 27 4 0 vL40_136 = vL40_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_128 : Dense.pack (L.drop 128) 6395 27 4 0 0 = vL40_128 :=
  Dense.suffix (start := 128) (count := 8) qL40_136 pL40_128

private noncomputable def vL40_120 : Nat :=
  sevenBlock! L 6395 27 4 0 120 8 vL40_128

private theorem pL40_120 :
    Dense.pack ((L.drop 120).take 8) 6395 27 4 0 vL40_128 = vL40_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_120 : Dense.pack (L.drop 120) 6395 27 4 0 0 = vL40_120 :=
  Dense.suffix (start := 120) (count := 8) qL40_128 pL40_120

private noncomputable def vL40_112 : Nat :=
  sevenBlock! L 6395 27 4 0 112 8 vL40_120

private theorem pL40_112 :
    Dense.pack ((L.drop 112).take 8) 6395 27 4 0 vL40_120 = vL40_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_112 : Dense.pack (L.drop 112) 6395 27 4 0 0 = vL40_112 :=
  Dense.suffix (start := 112) (count := 8) qL40_120 pL40_112

private noncomputable def vL40_104 : Nat :=
  sevenBlock! L 6395 27 4 0 104 8 vL40_112

private theorem pL40_104 :
    Dense.pack ((L.drop 104).take 8) 6395 27 4 0 vL40_112 = vL40_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_104 : Dense.pack (L.drop 104) 6395 27 4 0 0 = vL40_104 :=
  Dense.suffix (start := 104) (count := 8) qL40_112 pL40_104

private noncomputable def vL40_96 : Nat :=
  sevenBlock! L 6395 27 4 0 96 8 vL40_104

private theorem pL40_96 :
    Dense.pack ((L.drop 96).take 8) 6395 27 4 0 vL40_104 = vL40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_96 : Dense.pack (L.drop 96) 6395 27 4 0 0 = vL40_96 :=
  Dense.suffix (start := 96) (count := 8) qL40_104 pL40_96

private noncomputable def vL40_88 : Nat :=
  sevenBlock! L 6395 27 4 0 88 8 vL40_96

private theorem pL40_88 :
    Dense.pack ((L.drop 88).take 8) 6395 27 4 0 vL40_96 = vL40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_88 : Dense.pack (L.drop 88) 6395 27 4 0 0 = vL40_88 :=
  Dense.suffix (start := 88) (count := 8) qL40_96 pL40_88

private noncomputable def vL40_80 : Nat :=
  sevenBlock! L 6395 27 4 0 80 8 vL40_88

private theorem pL40_80 :
    Dense.pack ((L.drop 80).take 8) 6395 27 4 0 vL40_88 = vL40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_80 : Dense.pack (L.drop 80) 6395 27 4 0 0 = vL40_80 :=
  Dense.suffix (start := 80) (count := 8) qL40_88 pL40_80

private noncomputable def vL40_72 : Nat :=
  sevenBlock! L 6395 27 4 0 72 8 vL40_80

private theorem pL40_72 :
    Dense.pack ((L.drop 72).take 8) 6395 27 4 0 vL40_80 = vL40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_72 : Dense.pack (L.drop 72) 6395 27 4 0 0 = vL40_72 :=
  Dense.suffix (start := 72) (count := 8) qL40_80 pL40_72

private noncomputable def vL40_64 : Nat :=
  sevenBlock! L 6395 27 4 0 64 8 vL40_72

private theorem pL40_64 :
    Dense.pack ((L.drop 64).take 8) 6395 27 4 0 vL40_72 = vL40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_64 : Dense.pack (L.drop 64) 6395 27 4 0 0 = vL40_64 :=
  Dense.suffix (start := 64) (count := 8) qL40_72 pL40_64

private noncomputable def vL40_56 : Nat :=
  sevenBlock! L 6395 27 4 0 56 8 vL40_64

private theorem pL40_56 :
    Dense.pack ((L.drop 56).take 8) 6395 27 4 0 vL40_64 = vL40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_56 : Dense.pack (L.drop 56) 6395 27 4 0 0 = vL40_56 :=
  Dense.suffix (start := 56) (count := 8) qL40_64 pL40_56

private noncomputable def vL40_48 : Nat :=
  sevenBlock! L 6395 27 4 0 48 8 vL40_56

private theorem pL40_48 :
    Dense.pack ((L.drop 48).take 8) 6395 27 4 0 vL40_56 = vL40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_48 : Dense.pack (L.drop 48) 6395 27 4 0 0 = vL40_48 :=
  Dense.suffix (start := 48) (count := 8) qL40_56 pL40_48

private noncomputable def vL40_40 : Nat :=
  sevenBlock! L 6395 27 4 0 40 8 vL40_48

private theorem pL40_40 :
    Dense.pack ((L.drop 40).take 8) 6395 27 4 0 vL40_48 = vL40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_40 : Dense.pack (L.drop 40) 6395 27 4 0 0 = vL40_40 :=
  Dense.suffix (start := 40) (count := 8) qL40_48 pL40_40

private noncomputable def vL40_32 : Nat :=
  sevenBlock! L 6395 27 4 0 32 8 vL40_40

private theorem pL40_32 :
    Dense.pack ((L.drop 32).take 8) 6395 27 4 0 vL40_40 = vL40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_32 : Dense.pack (L.drop 32) 6395 27 4 0 0 = vL40_32 :=
  Dense.suffix (start := 32) (count := 8) qL40_40 pL40_32

private noncomputable def vL40_24 : Nat :=
  sevenBlock! L 6395 27 4 0 24 8 vL40_32

private theorem pL40_24 :
    Dense.pack ((L.drop 24).take 8) 6395 27 4 0 vL40_32 = vL40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_24 : Dense.pack (L.drop 24) 6395 27 4 0 0 = vL40_24 :=
  Dense.suffix (start := 24) (count := 8) qL40_32 pL40_24

private noncomputable def vL40_16 : Nat :=
  sevenBlock! L 6395 27 4 0 16 8 vL40_24

private theorem pL40_16 :
    Dense.pack ((L.drop 16).take 8) 6395 27 4 0 vL40_24 = vL40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_16 : Dense.pack (L.drop 16) 6395 27 4 0 0 = vL40_16 :=
  Dense.suffix (start := 16) (count := 8) qL40_24 pL40_16

private noncomputable def vL40_8 : Nat :=
  sevenBlock! L 6395 27 4 0 8 8 vL40_16

private theorem pL40_8 :
    Dense.pack ((L.drop 8).take 8) 6395 27 4 0 vL40_16 = vL40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_8 : Dense.pack (L.drop 8) 6395 27 4 0 0 = vL40_8 :=
  Dense.suffix (start := 8) (count := 8) qL40_16 pL40_8

private noncomputable def result40 : Nat :=
  sevenBlock! L 6395 27 4 0 0 8 vL40_8

private theorem pL40_0 :
    Dense.pack (L.take 8) 6395 27 4 0 vL40_8 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_0 : Dense.pack L 6395 27 4 0 0 = result40 :=
  Dense.first (count := 8) qL40_8 pL40_0

private noncomputable def vR40_136 : Nat :=
  sevenBlock! R 6395 27 4 0 136 1 0

private theorem qR40_136 : Dense.pack (R.drop 136) 6395 27 4 0 0 = vR40_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR40_128 : Nat :=
  sevenBlock! R 6395 27 4 0 128 8 vR40_136

private theorem pR40_128 :
    Dense.pack ((R.drop 128).take 8) 6395 27 4 0 vR40_136 = vR40_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_128 : Dense.pack (R.drop 128) 6395 27 4 0 0 = vR40_128 :=
  Dense.suffix (start := 128) (count := 8) qR40_136 pR40_128

private noncomputable def vR40_120 : Nat :=
  sevenBlock! R 6395 27 4 0 120 8 vR40_128

private theorem pR40_120 :
    Dense.pack ((R.drop 120).take 8) 6395 27 4 0 vR40_128 = vR40_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_120 : Dense.pack (R.drop 120) 6395 27 4 0 0 = vR40_120 :=
  Dense.suffix (start := 120) (count := 8) qR40_128 pR40_120

private noncomputable def vR40_112 : Nat :=
  sevenBlock! R 6395 27 4 0 112 8 vR40_120

private theorem pR40_112 :
    Dense.pack ((R.drop 112).take 8) 6395 27 4 0 vR40_120 = vR40_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_112 : Dense.pack (R.drop 112) 6395 27 4 0 0 = vR40_112 :=
  Dense.suffix (start := 112) (count := 8) qR40_120 pR40_112

private noncomputable def vR40_104 : Nat :=
  sevenBlock! R 6395 27 4 0 104 8 vR40_112

private theorem pR40_104 :
    Dense.pack ((R.drop 104).take 8) 6395 27 4 0 vR40_112 = vR40_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_104 : Dense.pack (R.drop 104) 6395 27 4 0 0 = vR40_104 :=
  Dense.suffix (start := 104) (count := 8) qR40_112 pR40_104

private noncomputable def vR40_96 : Nat :=
  sevenBlock! R 6395 27 4 0 96 8 vR40_104

private theorem pR40_96 :
    Dense.pack ((R.drop 96).take 8) 6395 27 4 0 vR40_104 = vR40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_96 : Dense.pack (R.drop 96) 6395 27 4 0 0 = vR40_96 :=
  Dense.suffix (start := 96) (count := 8) qR40_104 pR40_96

private noncomputable def vR40_88 : Nat :=
  sevenBlock! R 6395 27 4 0 88 8 vR40_96

private theorem pR40_88 :
    Dense.pack ((R.drop 88).take 8) 6395 27 4 0 vR40_96 = vR40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_88 : Dense.pack (R.drop 88) 6395 27 4 0 0 = vR40_88 :=
  Dense.suffix (start := 88) (count := 8) qR40_96 pR40_88

private noncomputable def vR40_80 : Nat :=
  sevenBlock! R 6395 27 4 0 80 8 vR40_88

private theorem pR40_80 :
    Dense.pack ((R.drop 80).take 8) 6395 27 4 0 vR40_88 = vR40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_80 : Dense.pack (R.drop 80) 6395 27 4 0 0 = vR40_80 :=
  Dense.suffix (start := 80) (count := 8) qR40_88 pR40_80

private noncomputable def vR40_72 : Nat :=
  sevenBlock! R 6395 27 4 0 72 8 vR40_80

private theorem pR40_72 :
    Dense.pack ((R.drop 72).take 8) 6395 27 4 0 vR40_80 = vR40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_72 : Dense.pack (R.drop 72) 6395 27 4 0 0 = vR40_72 :=
  Dense.suffix (start := 72) (count := 8) qR40_80 pR40_72

private noncomputable def vR40_64 : Nat :=
  sevenBlock! R 6395 27 4 0 64 8 vR40_72

private theorem pR40_64 :
    Dense.pack ((R.drop 64).take 8) 6395 27 4 0 vR40_72 = vR40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_64 : Dense.pack (R.drop 64) 6395 27 4 0 0 = vR40_64 :=
  Dense.suffix (start := 64) (count := 8) qR40_72 pR40_64

private noncomputable def vR40_56 : Nat :=
  sevenBlock! R 6395 27 4 0 56 8 vR40_64

private theorem pR40_56 :
    Dense.pack ((R.drop 56).take 8) 6395 27 4 0 vR40_64 = vR40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_56 : Dense.pack (R.drop 56) 6395 27 4 0 0 = vR40_56 :=
  Dense.suffix (start := 56) (count := 8) qR40_64 pR40_56

private noncomputable def vR40_48 : Nat :=
  sevenBlock! R 6395 27 4 0 48 8 vR40_56

private theorem pR40_48 :
    Dense.pack ((R.drop 48).take 8) 6395 27 4 0 vR40_56 = vR40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_48 : Dense.pack (R.drop 48) 6395 27 4 0 0 = vR40_48 :=
  Dense.suffix (start := 48) (count := 8) qR40_56 pR40_48

private noncomputable def vR40_40 : Nat :=
  sevenBlock! R 6395 27 4 0 40 8 vR40_48

private theorem pR40_40 :
    Dense.pack ((R.drop 40).take 8) 6395 27 4 0 vR40_48 = vR40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_40 : Dense.pack (R.drop 40) 6395 27 4 0 0 = vR40_40 :=
  Dense.suffix (start := 40) (count := 8) qR40_48 pR40_40

private noncomputable def vR40_32 : Nat :=
  sevenBlock! R 6395 27 4 0 32 8 vR40_40

private theorem pR40_32 :
    Dense.pack ((R.drop 32).take 8) 6395 27 4 0 vR40_40 = vR40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_32 : Dense.pack (R.drop 32) 6395 27 4 0 0 = vR40_32 :=
  Dense.suffix (start := 32) (count := 8) qR40_40 pR40_32

private noncomputable def vR40_24 : Nat :=
  sevenBlock! R 6395 27 4 0 24 8 vR40_32

private theorem pR40_24 :
    Dense.pack ((R.drop 24).take 8) 6395 27 4 0 vR40_32 = vR40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_24 : Dense.pack (R.drop 24) 6395 27 4 0 0 = vR40_24 :=
  Dense.suffix (start := 24) (count := 8) qR40_32 pR40_24

private noncomputable def vR40_16 : Nat :=
  sevenBlock! R 6395 27 4 0 16 8 vR40_24

private theorem pR40_16 :
    Dense.pack ((R.drop 16).take 8) 6395 27 4 0 vR40_24 = vR40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_16 : Dense.pack (R.drop 16) 6395 27 4 0 0 = vR40_16 :=
  Dense.suffix (start := 16) (count := 8) qR40_24 pR40_16

private noncomputable def vR40_8 : Nat :=
  sevenBlock! R 6395 27 4 0 8 8 vR40_16

private theorem pR40_8 :
    Dense.pack ((R.drop 8).take 8) 6395 27 4 0 vR40_16 = vR40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_8 : Dense.pack (R.drop 8) 6395 27 4 0 0 = vR40_8 :=
  Dense.suffix (start := 8) (count := 8) qR40_16 pR40_8

private theorem pR40_0 :
    Dense.pack (R.take 8) 6395 27 4 0 vR40_8 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_0 : Dense.pack R 6395 27 4 0 0 = result40 :=
  Dense.first (count := 8) qR40_8 pR40_0

private theorem check40 : Dense.widePack L 6395 27 4 0 0 = Dense.widePack R 6395 27 4 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL40_0,qR40_0]

private noncomputable def vL41_136 : Nat :=
  sevenBlock! L 6395 30 4 1 136 1 0

private theorem qL41_136 : Dense.pack (L.drop 136) 6395 30 4 1 0 = vL41_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL41_128 : Nat :=
  sevenBlock! L 6395 30 4 1 128 8 vL41_136

private theorem pL41_128 :
    Dense.pack ((L.drop 128).take 8) 6395 30 4 1 vL41_136 = vL41_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_128 : Dense.pack (L.drop 128) 6395 30 4 1 0 = vL41_128 :=
  Dense.suffix (start := 128) (count := 8) qL41_136 pL41_128

private noncomputable def vL41_120 : Nat :=
  sevenBlock! L 6395 30 4 1 120 8 vL41_128

private theorem pL41_120 :
    Dense.pack ((L.drop 120).take 8) 6395 30 4 1 vL41_128 = vL41_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_120 : Dense.pack (L.drop 120) 6395 30 4 1 0 = vL41_120 :=
  Dense.suffix (start := 120) (count := 8) qL41_128 pL41_120

private noncomputable def vL41_112 : Nat :=
  sevenBlock! L 6395 30 4 1 112 8 vL41_120

private theorem pL41_112 :
    Dense.pack ((L.drop 112).take 8) 6395 30 4 1 vL41_120 = vL41_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_112 : Dense.pack (L.drop 112) 6395 30 4 1 0 = vL41_112 :=
  Dense.suffix (start := 112) (count := 8) qL41_120 pL41_112

private noncomputable def vL41_104 : Nat :=
  sevenBlock! L 6395 30 4 1 104 8 vL41_112

private theorem pL41_104 :
    Dense.pack ((L.drop 104).take 8) 6395 30 4 1 vL41_112 = vL41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_104 : Dense.pack (L.drop 104) 6395 30 4 1 0 = vL41_104 :=
  Dense.suffix (start := 104) (count := 8) qL41_112 pL41_104

private noncomputable def vL41_96 : Nat :=
  sevenBlock! L 6395 30 4 1 96 8 vL41_104

private theorem pL41_96 :
    Dense.pack ((L.drop 96).take 8) 6395 30 4 1 vL41_104 = vL41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_96 : Dense.pack (L.drop 96) 6395 30 4 1 0 = vL41_96 :=
  Dense.suffix (start := 96) (count := 8) qL41_104 pL41_96

private noncomputable def vL41_88 : Nat :=
  sevenBlock! L 6395 30 4 1 88 8 vL41_96

private theorem pL41_88 :
    Dense.pack ((L.drop 88).take 8) 6395 30 4 1 vL41_96 = vL41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_88 : Dense.pack (L.drop 88) 6395 30 4 1 0 = vL41_88 :=
  Dense.suffix (start := 88) (count := 8) qL41_96 pL41_88

private noncomputable def vL41_80 : Nat :=
  sevenBlock! L 6395 30 4 1 80 8 vL41_88

private theorem pL41_80 :
    Dense.pack ((L.drop 80).take 8) 6395 30 4 1 vL41_88 = vL41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_80 : Dense.pack (L.drop 80) 6395 30 4 1 0 = vL41_80 :=
  Dense.suffix (start := 80) (count := 8) qL41_88 pL41_80

private noncomputable def vL41_72 : Nat :=
  sevenBlock! L 6395 30 4 1 72 8 vL41_80

private theorem pL41_72 :
    Dense.pack ((L.drop 72).take 8) 6395 30 4 1 vL41_80 = vL41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_72 : Dense.pack (L.drop 72) 6395 30 4 1 0 = vL41_72 :=
  Dense.suffix (start := 72) (count := 8) qL41_80 pL41_72

private noncomputable def vL41_64 : Nat :=
  sevenBlock! L 6395 30 4 1 64 8 vL41_72

private theorem pL41_64 :
    Dense.pack ((L.drop 64).take 8) 6395 30 4 1 vL41_72 = vL41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_64 : Dense.pack (L.drop 64) 6395 30 4 1 0 = vL41_64 :=
  Dense.suffix (start := 64) (count := 8) qL41_72 pL41_64

private noncomputable def vL41_56 : Nat :=
  sevenBlock! L 6395 30 4 1 56 8 vL41_64

private theorem pL41_56 :
    Dense.pack ((L.drop 56).take 8) 6395 30 4 1 vL41_64 = vL41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_56 : Dense.pack (L.drop 56) 6395 30 4 1 0 = vL41_56 :=
  Dense.suffix (start := 56) (count := 8) qL41_64 pL41_56

private noncomputable def vL41_48 : Nat :=
  sevenBlock! L 6395 30 4 1 48 8 vL41_56

private theorem pL41_48 :
    Dense.pack ((L.drop 48).take 8) 6395 30 4 1 vL41_56 = vL41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_48 : Dense.pack (L.drop 48) 6395 30 4 1 0 = vL41_48 :=
  Dense.suffix (start := 48) (count := 8) qL41_56 pL41_48

private noncomputable def vL41_40 : Nat :=
  sevenBlock! L 6395 30 4 1 40 8 vL41_48

private theorem pL41_40 :
    Dense.pack ((L.drop 40).take 8) 6395 30 4 1 vL41_48 = vL41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_40 : Dense.pack (L.drop 40) 6395 30 4 1 0 = vL41_40 :=
  Dense.suffix (start := 40) (count := 8) qL41_48 pL41_40

private noncomputable def vL41_32 : Nat :=
  sevenBlock! L 6395 30 4 1 32 8 vL41_40

private theorem pL41_32 :
    Dense.pack ((L.drop 32).take 8) 6395 30 4 1 vL41_40 = vL41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_32 : Dense.pack (L.drop 32) 6395 30 4 1 0 = vL41_32 :=
  Dense.suffix (start := 32) (count := 8) qL41_40 pL41_32

private noncomputable def vL41_24 : Nat :=
  sevenBlock! L 6395 30 4 1 24 8 vL41_32

private theorem pL41_24 :
    Dense.pack ((L.drop 24).take 8) 6395 30 4 1 vL41_32 = vL41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_24 : Dense.pack (L.drop 24) 6395 30 4 1 0 = vL41_24 :=
  Dense.suffix (start := 24) (count := 8) qL41_32 pL41_24

private noncomputable def vL41_16 : Nat :=
  sevenBlock! L 6395 30 4 1 16 8 vL41_24

private theorem pL41_16 :
    Dense.pack ((L.drop 16).take 8) 6395 30 4 1 vL41_24 = vL41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_16 : Dense.pack (L.drop 16) 6395 30 4 1 0 = vL41_16 :=
  Dense.suffix (start := 16) (count := 8) qL41_24 pL41_16

private noncomputable def vL41_8 : Nat :=
  sevenBlock! L 6395 30 4 1 8 8 vL41_16

private theorem pL41_8 :
    Dense.pack ((L.drop 8).take 8) 6395 30 4 1 vL41_16 = vL41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_8 : Dense.pack (L.drop 8) 6395 30 4 1 0 = vL41_8 :=
  Dense.suffix (start := 8) (count := 8) qL41_16 pL41_8

private noncomputable def result41 : Nat :=
  sevenBlock! L 6395 30 4 1 0 8 vL41_8

private theorem pL41_0 :
    Dense.pack (L.take 8) 6395 30 4 1 vL41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_0 : Dense.pack L 6395 30 4 1 0 = result41 :=
  Dense.first (count := 8) qL41_8 pL41_0

private noncomputable def vR41_136 : Nat :=
  sevenBlock! R 6395 30 4 1 136 1 0

private theorem qR41_136 : Dense.pack (R.drop 136) 6395 30 4 1 0 = vR41_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR41_128 : Nat :=
  sevenBlock! R 6395 30 4 1 128 8 vR41_136

private theorem pR41_128 :
    Dense.pack ((R.drop 128).take 8) 6395 30 4 1 vR41_136 = vR41_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_128 : Dense.pack (R.drop 128) 6395 30 4 1 0 = vR41_128 :=
  Dense.suffix (start := 128) (count := 8) qR41_136 pR41_128

private noncomputable def vR41_120 : Nat :=
  sevenBlock! R 6395 30 4 1 120 8 vR41_128

private theorem pR41_120 :
    Dense.pack ((R.drop 120).take 8) 6395 30 4 1 vR41_128 = vR41_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_120 : Dense.pack (R.drop 120) 6395 30 4 1 0 = vR41_120 :=
  Dense.suffix (start := 120) (count := 8) qR41_128 pR41_120

private noncomputable def vR41_112 : Nat :=
  sevenBlock! R 6395 30 4 1 112 8 vR41_120

private theorem pR41_112 :
    Dense.pack ((R.drop 112).take 8) 6395 30 4 1 vR41_120 = vR41_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_112 : Dense.pack (R.drop 112) 6395 30 4 1 0 = vR41_112 :=
  Dense.suffix (start := 112) (count := 8) qR41_120 pR41_112

private noncomputable def vR41_104 : Nat :=
  sevenBlock! R 6395 30 4 1 104 8 vR41_112

private theorem pR41_104 :
    Dense.pack ((R.drop 104).take 8) 6395 30 4 1 vR41_112 = vR41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_104 : Dense.pack (R.drop 104) 6395 30 4 1 0 = vR41_104 :=
  Dense.suffix (start := 104) (count := 8) qR41_112 pR41_104

private noncomputable def vR41_96 : Nat :=
  sevenBlock! R 6395 30 4 1 96 8 vR41_104

private theorem pR41_96 :
    Dense.pack ((R.drop 96).take 8) 6395 30 4 1 vR41_104 = vR41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_96 : Dense.pack (R.drop 96) 6395 30 4 1 0 = vR41_96 :=
  Dense.suffix (start := 96) (count := 8) qR41_104 pR41_96

private noncomputable def vR41_88 : Nat :=
  sevenBlock! R 6395 30 4 1 88 8 vR41_96

private theorem pR41_88 :
    Dense.pack ((R.drop 88).take 8) 6395 30 4 1 vR41_96 = vR41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_88 : Dense.pack (R.drop 88) 6395 30 4 1 0 = vR41_88 :=
  Dense.suffix (start := 88) (count := 8) qR41_96 pR41_88

private noncomputable def vR41_80 : Nat :=
  sevenBlock! R 6395 30 4 1 80 8 vR41_88

private theorem pR41_80 :
    Dense.pack ((R.drop 80).take 8) 6395 30 4 1 vR41_88 = vR41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_80 : Dense.pack (R.drop 80) 6395 30 4 1 0 = vR41_80 :=
  Dense.suffix (start := 80) (count := 8) qR41_88 pR41_80

private noncomputable def vR41_72 : Nat :=
  sevenBlock! R 6395 30 4 1 72 8 vR41_80

private theorem pR41_72 :
    Dense.pack ((R.drop 72).take 8) 6395 30 4 1 vR41_80 = vR41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_72 : Dense.pack (R.drop 72) 6395 30 4 1 0 = vR41_72 :=
  Dense.suffix (start := 72) (count := 8) qR41_80 pR41_72

private noncomputable def vR41_64 : Nat :=
  sevenBlock! R 6395 30 4 1 64 8 vR41_72

private theorem pR41_64 :
    Dense.pack ((R.drop 64).take 8) 6395 30 4 1 vR41_72 = vR41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_64 : Dense.pack (R.drop 64) 6395 30 4 1 0 = vR41_64 :=
  Dense.suffix (start := 64) (count := 8) qR41_72 pR41_64

private noncomputable def vR41_56 : Nat :=
  sevenBlock! R 6395 30 4 1 56 8 vR41_64

private theorem pR41_56 :
    Dense.pack ((R.drop 56).take 8) 6395 30 4 1 vR41_64 = vR41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_56 : Dense.pack (R.drop 56) 6395 30 4 1 0 = vR41_56 :=
  Dense.suffix (start := 56) (count := 8) qR41_64 pR41_56

private noncomputable def vR41_48 : Nat :=
  sevenBlock! R 6395 30 4 1 48 8 vR41_56

private theorem pR41_48 :
    Dense.pack ((R.drop 48).take 8) 6395 30 4 1 vR41_56 = vR41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_48 : Dense.pack (R.drop 48) 6395 30 4 1 0 = vR41_48 :=
  Dense.suffix (start := 48) (count := 8) qR41_56 pR41_48

private noncomputable def vR41_40 : Nat :=
  sevenBlock! R 6395 30 4 1 40 8 vR41_48

private theorem pR41_40 :
    Dense.pack ((R.drop 40).take 8) 6395 30 4 1 vR41_48 = vR41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_40 : Dense.pack (R.drop 40) 6395 30 4 1 0 = vR41_40 :=
  Dense.suffix (start := 40) (count := 8) qR41_48 pR41_40

private noncomputable def vR41_32 : Nat :=
  sevenBlock! R 6395 30 4 1 32 8 vR41_40

private theorem pR41_32 :
    Dense.pack ((R.drop 32).take 8) 6395 30 4 1 vR41_40 = vR41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_32 : Dense.pack (R.drop 32) 6395 30 4 1 0 = vR41_32 :=
  Dense.suffix (start := 32) (count := 8) qR41_40 pR41_32

private noncomputable def vR41_24 : Nat :=
  sevenBlock! R 6395 30 4 1 24 8 vR41_32

private theorem pR41_24 :
    Dense.pack ((R.drop 24).take 8) 6395 30 4 1 vR41_32 = vR41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_24 : Dense.pack (R.drop 24) 6395 30 4 1 0 = vR41_24 :=
  Dense.suffix (start := 24) (count := 8) qR41_32 pR41_24

private noncomputable def vR41_16 : Nat :=
  sevenBlock! R 6395 30 4 1 16 8 vR41_24

private theorem pR41_16 :
    Dense.pack ((R.drop 16).take 8) 6395 30 4 1 vR41_24 = vR41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_16 : Dense.pack (R.drop 16) 6395 30 4 1 0 = vR41_16 :=
  Dense.suffix (start := 16) (count := 8) qR41_24 pR41_16

private noncomputable def vR41_8 : Nat :=
  sevenBlock! R 6395 30 4 1 8 8 vR41_16

private theorem pR41_8 :
    Dense.pack ((R.drop 8).take 8) 6395 30 4 1 vR41_16 = vR41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_8 : Dense.pack (R.drop 8) 6395 30 4 1 0 = vR41_8 :=
  Dense.suffix (start := 8) (count := 8) qR41_16 pR41_8

private theorem pR41_0 :
    Dense.pack (R.take 8) 6395 30 4 1 vR41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_0 : Dense.pack R 6395 30 4 1 0 = result41 :=
  Dense.first (count := 8) qR41_8 pR41_0

private theorem check41 : Dense.widePack L 6395 30 4 1 0 = Dense.widePack R 6395 30 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL41_0,qR41_0]

private noncomputable def vL42_132 : Nat :=
  sevenBlock! L 6395 13 4 2 132 5 0

private theorem qL42_132 : Dense.pack (L.drop 132) 6395 13 4 2 0 = vL42_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL42_120 : Nat :=
  sevenBlock! L 6395 13 4 2 120 12 vL42_132

private theorem pL42_120 :
    Dense.pack ((L.drop 120).take 12) 6395 13 4 2 vL42_132 = vL42_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_120 : Dense.pack (L.drop 120) 6395 13 4 2 0 = vL42_120 :=
  Dense.suffix (start := 120) (count := 12) qL42_132 pL42_120

private noncomputable def vL42_108 : Nat :=
  sevenBlock! L 6395 13 4 2 108 12 vL42_120

private theorem pL42_108 :
    Dense.pack ((L.drop 108).take 12) 6395 13 4 2 vL42_120 = vL42_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_108 : Dense.pack (L.drop 108) 6395 13 4 2 0 = vL42_108 :=
  Dense.suffix (start := 108) (count := 12) qL42_120 pL42_108

private noncomputable def vL42_96 : Nat :=
  sevenBlock! L 6395 13 4 2 96 12 vL42_108

private theorem pL42_96 :
    Dense.pack ((L.drop 96).take 12) 6395 13 4 2 vL42_108 = vL42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_96 : Dense.pack (L.drop 96) 6395 13 4 2 0 = vL42_96 :=
  Dense.suffix (start := 96) (count := 12) qL42_108 pL42_96

private noncomputable def vL42_84 : Nat :=
  sevenBlock! L 6395 13 4 2 84 12 vL42_96

private theorem pL42_84 :
    Dense.pack ((L.drop 84).take 12) 6395 13 4 2 vL42_96 = vL42_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_84 : Dense.pack (L.drop 84) 6395 13 4 2 0 = vL42_84 :=
  Dense.suffix (start := 84) (count := 12) qL42_96 pL42_84

private noncomputable def vL42_72 : Nat :=
  sevenBlock! L 6395 13 4 2 72 12 vL42_84

private theorem pL42_72 :
    Dense.pack ((L.drop 72).take 12) 6395 13 4 2 vL42_84 = vL42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_72 : Dense.pack (L.drop 72) 6395 13 4 2 0 = vL42_72 :=
  Dense.suffix (start := 72) (count := 12) qL42_84 pL42_72

private noncomputable def vL42_60 : Nat :=
  sevenBlock! L 6395 13 4 2 60 12 vL42_72

private theorem pL42_60 :
    Dense.pack ((L.drop 60).take 12) 6395 13 4 2 vL42_72 = vL42_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_60 : Dense.pack (L.drop 60) 6395 13 4 2 0 = vL42_60 :=
  Dense.suffix (start := 60) (count := 12) qL42_72 pL42_60

private noncomputable def vL42_48 : Nat :=
  sevenBlock! L 6395 13 4 2 48 12 vL42_60

private theorem pL42_48 :
    Dense.pack ((L.drop 48).take 12) 6395 13 4 2 vL42_60 = vL42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_48 : Dense.pack (L.drop 48) 6395 13 4 2 0 = vL42_48 :=
  Dense.suffix (start := 48) (count := 12) qL42_60 pL42_48

private noncomputable def vL42_36 : Nat :=
  sevenBlock! L 6395 13 4 2 36 12 vL42_48

private theorem pL42_36 :
    Dense.pack ((L.drop 36).take 12) 6395 13 4 2 vL42_48 = vL42_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_36 : Dense.pack (L.drop 36) 6395 13 4 2 0 = vL42_36 :=
  Dense.suffix (start := 36) (count := 12) qL42_48 pL42_36

private noncomputable def vL42_24 : Nat :=
  sevenBlock! L 6395 13 4 2 24 12 vL42_36

private theorem pL42_24 :
    Dense.pack ((L.drop 24).take 12) 6395 13 4 2 vL42_36 = vL42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_24 : Dense.pack (L.drop 24) 6395 13 4 2 0 = vL42_24 :=
  Dense.suffix (start := 24) (count := 12) qL42_36 pL42_24

private noncomputable def vL42_12 : Nat :=
  sevenBlock! L 6395 13 4 2 12 12 vL42_24

private theorem pL42_12 :
    Dense.pack ((L.drop 12).take 12) 6395 13 4 2 vL42_24 = vL42_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_12 : Dense.pack (L.drop 12) 6395 13 4 2 0 = vL42_12 :=
  Dense.suffix (start := 12) (count := 12) qL42_24 pL42_12

private noncomputable def result42 : Nat :=
  sevenBlock! L 6395 13 4 2 0 12 vL42_12

private theorem pL42_0 :
    Dense.pack (L.take 12) 6395 13 4 2 vL42_12 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_0 : Dense.pack L 6395 13 4 2 0 = result42 :=
  Dense.first (count := 12) qL42_12 pL42_0

private noncomputable def vR42_132 : Nat :=
  sevenBlock! R 6395 13 4 2 132 5 0

private theorem qR42_132 : Dense.pack (R.drop 132) 6395 13 4 2 0 = vR42_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR42_120 : Nat :=
  sevenBlock! R 6395 13 4 2 120 12 vR42_132

private theorem pR42_120 :
    Dense.pack ((R.drop 120).take 12) 6395 13 4 2 vR42_132 = vR42_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_120 : Dense.pack (R.drop 120) 6395 13 4 2 0 = vR42_120 :=
  Dense.suffix (start := 120) (count := 12) qR42_132 pR42_120

private noncomputable def vR42_108 : Nat :=
  sevenBlock! R 6395 13 4 2 108 12 vR42_120

private theorem pR42_108 :
    Dense.pack ((R.drop 108).take 12) 6395 13 4 2 vR42_120 = vR42_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_108 : Dense.pack (R.drop 108) 6395 13 4 2 0 = vR42_108 :=
  Dense.suffix (start := 108) (count := 12) qR42_120 pR42_108

private noncomputable def vR42_96 : Nat :=
  sevenBlock! R 6395 13 4 2 96 12 vR42_108

private theorem pR42_96 :
    Dense.pack ((R.drop 96).take 12) 6395 13 4 2 vR42_108 = vR42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_96 : Dense.pack (R.drop 96) 6395 13 4 2 0 = vR42_96 :=
  Dense.suffix (start := 96) (count := 12) qR42_108 pR42_96

private noncomputable def vR42_84 : Nat :=
  sevenBlock! R 6395 13 4 2 84 12 vR42_96

private theorem pR42_84 :
    Dense.pack ((R.drop 84).take 12) 6395 13 4 2 vR42_96 = vR42_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_84 : Dense.pack (R.drop 84) 6395 13 4 2 0 = vR42_84 :=
  Dense.suffix (start := 84) (count := 12) qR42_96 pR42_84

private noncomputable def vR42_72 : Nat :=
  sevenBlock! R 6395 13 4 2 72 12 vR42_84

private theorem pR42_72 :
    Dense.pack ((R.drop 72).take 12) 6395 13 4 2 vR42_84 = vR42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_72 : Dense.pack (R.drop 72) 6395 13 4 2 0 = vR42_72 :=
  Dense.suffix (start := 72) (count := 12) qR42_84 pR42_72

private noncomputable def vR42_60 : Nat :=
  sevenBlock! R 6395 13 4 2 60 12 vR42_72

private theorem pR42_60 :
    Dense.pack ((R.drop 60).take 12) 6395 13 4 2 vR42_72 = vR42_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_60 : Dense.pack (R.drop 60) 6395 13 4 2 0 = vR42_60 :=
  Dense.suffix (start := 60) (count := 12) qR42_72 pR42_60

private noncomputable def vR42_48 : Nat :=
  sevenBlock! R 6395 13 4 2 48 12 vR42_60

private theorem pR42_48 :
    Dense.pack ((R.drop 48).take 12) 6395 13 4 2 vR42_60 = vR42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_48 : Dense.pack (R.drop 48) 6395 13 4 2 0 = vR42_48 :=
  Dense.suffix (start := 48) (count := 12) qR42_60 pR42_48

private noncomputable def vR42_36 : Nat :=
  sevenBlock! R 6395 13 4 2 36 12 vR42_48

private theorem pR42_36 :
    Dense.pack ((R.drop 36).take 12) 6395 13 4 2 vR42_48 = vR42_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_36 : Dense.pack (R.drop 36) 6395 13 4 2 0 = vR42_36 :=
  Dense.suffix (start := 36) (count := 12) qR42_48 pR42_36

private noncomputable def vR42_24 : Nat :=
  sevenBlock! R 6395 13 4 2 24 12 vR42_36

private theorem pR42_24 :
    Dense.pack ((R.drop 24).take 12) 6395 13 4 2 vR42_36 = vR42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_24 : Dense.pack (R.drop 24) 6395 13 4 2 0 = vR42_24 :=
  Dense.suffix (start := 24) (count := 12) qR42_36 pR42_24

private noncomputable def vR42_12 : Nat :=
  sevenBlock! R 6395 13 4 2 12 12 vR42_24

private theorem pR42_12 :
    Dense.pack ((R.drop 12).take 12) 6395 13 4 2 vR42_24 = vR42_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_12 : Dense.pack (R.drop 12) 6395 13 4 2 0 = vR42_12 :=
  Dense.suffix (start := 12) (count := 12) qR42_24 pR42_12

private theorem pR42_0 :
    Dense.pack (R.take 12) 6395 13 4 2 vR42_12 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_0 : Dense.pack R 6395 13 4 2 0 = result42 :=
  Dense.first (count := 12) qR42_12 pR42_0

private theorem check42 : Dense.widePack L 6395 13 4 2 0 = Dense.widePack R 6395 13 4 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL42_0,qR42_0]

private noncomputable def vL43_136 : Nat :=
  sevenBlock! L 6395 37 4 3 136 1 0

private theorem qL43_136 : Dense.pack (L.drop 136) 6395 37 4 3 0 = vL43_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL43_128 : Nat :=
  sevenBlock! L 6395 37 4 3 128 8 vL43_136

private theorem pL43_128 :
    Dense.pack ((L.drop 128).take 8) 6395 37 4 3 vL43_136 = vL43_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_128 : Dense.pack (L.drop 128) 6395 37 4 3 0 = vL43_128 :=
  Dense.suffix (start := 128) (count := 8) qL43_136 pL43_128

private noncomputable def vL43_120 : Nat :=
  sevenBlock! L 6395 37 4 3 120 8 vL43_128

private theorem pL43_120 :
    Dense.pack ((L.drop 120).take 8) 6395 37 4 3 vL43_128 = vL43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_120 : Dense.pack (L.drop 120) 6395 37 4 3 0 = vL43_120 :=
  Dense.suffix (start := 120) (count := 8) qL43_128 pL43_120

private noncomputable def vL43_112 : Nat :=
  sevenBlock! L 6395 37 4 3 112 8 vL43_120

private theorem pL43_112 :
    Dense.pack ((L.drop 112).take 8) 6395 37 4 3 vL43_120 = vL43_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_112 : Dense.pack (L.drop 112) 6395 37 4 3 0 = vL43_112 :=
  Dense.suffix (start := 112) (count := 8) qL43_120 pL43_112

private noncomputable def vL43_104 : Nat :=
  sevenBlock! L 6395 37 4 3 104 8 vL43_112

private theorem pL43_104 :
    Dense.pack ((L.drop 104).take 8) 6395 37 4 3 vL43_112 = vL43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_104 : Dense.pack (L.drop 104) 6395 37 4 3 0 = vL43_104 :=
  Dense.suffix (start := 104) (count := 8) qL43_112 pL43_104

private noncomputable def vL43_96 : Nat :=
  sevenBlock! L 6395 37 4 3 96 8 vL43_104

private theorem pL43_96 :
    Dense.pack ((L.drop 96).take 8) 6395 37 4 3 vL43_104 = vL43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_96 : Dense.pack (L.drop 96) 6395 37 4 3 0 = vL43_96 :=
  Dense.suffix (start := 96) (count := 8) qL43_104 pL43_96

private noncomputable def vL43_88 : Nat :=
  sevenBlock! L 6395 37 4 3 88 8 vL43_96

private theorem pL43_88 :
    Dense.pack ((L.drop 88).take 8) 6395 37 4 3 vL43_96 = vL43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_88 : Dense.pack (L.drop 88) 6395 37 4 3 0 = vL43_88 :=
  Dense.suffix (start := 88) (count := 8) qL43_96 pL43_88

private noncomputable def vL43_80 : Nat :=
  sevenBlock! L 6395 37 4 3 80 8 vL43_88

private theorem pL43_80 :
    Dense.pack ((L.drop 80).take 8) 6395 37 4 3 vL43_88 = vL43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_80 : Dense.pack (L.drop 80) 6395 37 4 3 0 = vL43_80 :=
  Dense.suffix (start := 80) (count := 8) qL43_88 pL43_80

private noncomputable def vL43_72 : Nat :=
  sevenBlock! L 6395 37 4 3 72 8 vL43_80

private theorem pL43_72 :
    Dense.pack ((L.drop 72).take 8) 6395 37 4 3 vL43_80 = vL43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_72 : Dense.pack (L.drop 72) 6395 37 4 3 0 = vL43_72 :=
  Dense.suffix (start := 72) (count := 8) qL43_80 pL43_72

private noncomputable def vL43_64 : Nat :=
  sevenBlock! L 6395 37 4 3 64 8 vL43_72

private theorem pL43_64 :
    Dense.pack ((L.drop 64).take 8) 6395 37 4 3 vL43_72 = vL43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_64 : Dense.pack (L.drop 64) 6395 37 4 3 0 = vL43_64 :=
  Dense.suffix (start := 64) (count := 8) qL43_72 pL43_64

private noncomputable def vL43_56 : Nat :=
  sevenBlock! L 6395 37 4 3 56 8 vL43_64

private theorem pL43_56 :
    Dense.pack ((L.drop 56).take 8) 6395 37 4 3 vL43_64 = vL43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_56 : Dense.pack (L.drop 56) 6395 37 4 3 0 = vL43_56 :=
  Dense.suffix (start := 56) (count := 8) qL43_64 pL43_56

private noncomputable def vL43_48 : Nat :=
  sevenBlock! L 6395 37 4 3 48 8 vL43_56

private theorem pL43_48 :
    Dense.pack ((L.drop 48).take 8) 6395 37 4 3 vL43_56 = vL43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_48 : Dense.pack (L.drop 48) 6395 37 4 3 0 = vL43_48 :=
  Dense.suffix (start := 48) (count := 8) qL43_56 pL43_48

private noncomputable def vL43_40 : Nat :=
  sevenBlock! L 6395 37 4 3 40 8 vL43_48

private theorem pL43_40 :
    Dense.pack ((L.drop 40).take 8) 6395 37 4 3 vL43_48 = vL43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_40 : Dense.pack (L.drop 40) 6395 37 4 3 0 = vL43_40 :=
  Dense.suffix (start := 40) (count := 8) qL43_48 pL43_40

private noncomputable def vL43_32 : Nat :=
  sevenBlock! L 6395 37 4 3 32 8 vL43_40

private theorem pL43_32 :
    Dense.pack ((L.drop 32).take 8) 6395 37 4 3 vL43_40 = vL43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_32 : Dense.pack (L.drop 32) 6395 37 4 3 0 = vL43_32 :=
  Dense.suffix (start := 32) (count := 8) qL43_40 pL43_32

private noncomputable def vL43_24 : Nat :=
  sevenBlock! L 6395 37 4 3 24 8 vL43_32

private theorem pL43_24 :
    Dense.pack ((L.drop 24).take 8) 6395 37 4 3 vL43_32 = vL43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_24 : Dense.pack (L.drop 24) 6395 37 4 3 0 = vL43_24 :=
  Dense.suffix (start := 24) (count := 8) qL43_32 pL43_24

private noncomputable def vL43_16 : Nat :=
  sevenBlock! L 6395 37 4 3 16 8 vL43_24

private theorem pL43_16 :
    Dense.pack ((L.drop 16).take 8) 6395 37 4 3 vL43_24 = vL43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_16 : Dense.pack (L.drop 16) 6395 37 4 3 0 = vL43_16 :=
  Dense.suffix (start := 16) (count := 8) qL43_24 pL43_16

private noncomputable def vL43_8 : Nat :=
  sevenBlock! L 6395 37 4 3 8 8 vL43_16

private theorem pL43_8 :
    Dense.pack ((L.drop 8).take 8) 6395 37 4 3 vL43_16 = vL43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_8 : Dense.pack (L.drop 8) 6395 37 4 3 0 = vL43_8 :=
  Dense.suffix (start := 8) (count := 8) qL43_16 pL43_8

private noncomputable def result43 : Nat :=
  sevenBlock! L 6395 37 4 3 0 8 vL43_8

private theorem pL43_0 :
    Dense.pack (L.take 8) 6395 37 4 3 vL43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_0 : Dense.pack L 6395 37 4 3 0 = result43 :=
  Dense.first (count := 8) qL43_8 pL43_0

private noncomputable def vR43_136 : Nat :=
  sevenBlock! R 6395 37 4 3 136 1 0

private theorem qR43_136 : Dense.pack (R.drop 136) 6395 37 4 3 0 = vR43_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR43_128 : Nat :=
  sevenBlock! R 6395 37 4 3 128 8 vR43_136

private theorem pR43_128 :
    Dense.pack ((R.drop 128).take 8) 6395 37 4 3 vR43_136 = vR43_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_128 : Dense.pack (R.drop 128) 6395 37 4 3 0 = vR43_128 :=
  Dense.suffix (start := 128) (count := 8) qR43_136 pR43_128

private noncomputable def vR43_120 : Nat :=
  sevenBlock! R 6395 37 4 3 120 8 vR43_128

private theorem pR43_120 :
    Dense.pack ((R.drop 120).take 8) 6395 37 4 3 vR43_128 = vR43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_120 : Dense.pack (R.drop 120) 6395 37 4 3 0 = vR43_120 :=
  Dense.suffix (start := 120) (count := 8) qR43_128 pR43_120

private noncomputable def vR43_112 : Nat :=
  sevenBlock! R 6395 37 4 3 112 8 vR43_120

private theorem pR43_112 :
    Dense.pack ((R.drop 112).take 8) 6395 37 4 3 vR43_120 = vR43_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_112 : Dense.pack (R.drop 112) 6395 37 4 3 0 = vR43_112 :=
  Dense.suffix (start := 112) (count := 8) qR43_120 pR43_112

private noncomputable def vR43_104 : Nat :=
  sevenBlock! R 6395 37 4 3 104 8 vR43_112

private theorem pR43_104 :
    Dense.pack ((R.drop 104).take 8) 6395 37 4 3 vR43_112 = vR43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_104 : Dense.pack (R.drop 104) 6395 37 4 3 0 = vR43_104 :=
  Dense.suffix (start := 104) (count := 8) qR43_112 pR43_104

private noncomputable def vR43_96 : Nat :=
  sevenBlock! R 6395 37 4 3 96 8 vR43_104

private theorem pR43_96 :
    Dense.pack ((R.drop 96).take 8) 6395 37 4 3 vR43_104 = vR43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_96 : Dense.pack (R.drop 96) 6395 37 4 3 0 = vR43_96 :=
  Dense.suffix (start := 96) (count := 8) qR43_104 pR43_96

private noncomputable def vR43_88 : Nat :=
  sevenBlock! R 6395 37 4 3 88 8 vR43_96

private theorem pR43_88 :
    Dense.pack ((R.drop 88).take 8) 6395 37 4 3 vR43_96 = vR43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_88 : Dense.pack (R.drop 88) 6395 37 4 3 0 = vR43_88 :=
  Dense.suffix (start := 88) (count := 8) qR43_96 pR43_88

private noncomputable def vR43_80 : Nat :=
  sevenBlock! R 6395 37 4 3 80 8 vR43_88

private theorem pR43_80 :
    Dense.pack ((R.drop 80).take 8) 6395 37 4 3 vR43_88 = vR43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_80 : Dense.pack (R.drop 80) 6395 37 4 3 0 = vR43_80 :=
  Dense.suffix (start := 80) (count := 8) qR43_88 pR43_80

private noncomputable def vR43_72 : Nat :=
  sevenBlock! R 6395 37 4 3 72 8 vR43_80

private theorem pR43_72 :
    Dense.pack ((R.drop 72).take 8) 6395 37 4 3 vR43_80 = vR43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_72 : Dense.pack (R.drop 72) 6395 37 4 3 0 = vR43_72 :=
  Dense.suffix (start := 72) (count := 8) qR43_80 pR43_72

private noncomputable def vR43_64 : Nat :=
  sevenBlock! R 6395 37 4 3 64 8 vR43_72

private theorem pR43_64 :
    Dense.pack ((R.drop 64).take 8) 6395 37 4 3 vR43_72 = vR43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_64 : Dense.pack (R.drop 64) 6395 37 4 3 0 = vR43_64 :=
  Dense.suffix (start := 64) (count := 8) qR43_72 pR43_64

private noncomputable def vR43_56 : Nat :=
  sevenBlock! R 6395 37 4 3 56 8 vR43_64

private theorem pR43_56 :
    Dense.pack ((R.drop 56).take 8) 6395 37 4 3 vR43_64 = vR43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_56 : Dense.pack (R.drop 56) 6395 37 4 3 0 = vR43_56 :=
  Dense.suffix (start := 56) (count := 8) qR43_64 pR43_56

private noncomputable def vR43_48 : Nat :=
  sevenBlock! R 6395 37 4 3 48 8 vR43_56

private theorem pR43_48 :
    Dense.pack ((R.drop 48).take 8) 6395 37 4 3 vR43_56 = vR43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_48 : Dense.pack (R.drop 48) 6395 37 4 3 0 = vR43_48 :=
  Dense.suffix (start := 48) (count := 8) qR43_56 pR43_48

private noncomputable def vR43_40 : Nat :=
  sevenBlock! R 6395 37 4 3 40 8 vR43_48

private theorem pR43_40 :
    Dense.pack ((R.drop 40).take 8) 6395 37 4 3 vR43_48 = vR43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_40 : Dense.pack (R.drop 40) 6395 37 4 3 0 = vR43_40 :=
  Dense.suffix (start := 40) (count := 8) qR43_48 pR43_40

private noncomputable def vR43_32 : Nat :=
  sevenBlock! R 6395 37 4 3 32 8 vR43_40

private theorem pR43_32 :
    Dense.pack ((R.drop 32).take 8) 6395 37 4 3 vR43_40 = vR43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_32 : Dense.pack (R.drop 32) 6395 37 4 3 0 = vR43_32 :=
  Dense.suffix (start := 32) (count := 8) qR43_40 pR43_32

private noncomputable def vR43_24 : Nat :=
  sevenBlock! R 6395 37 4 3 24 8 vR43_32

private theorem pR43_24 :
    Dense.pack ((R.drop 24).take 8) 6395 37 4 3 vR43_32 = vR43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_24 : Dense.pack (R.drop 24) 6395 37 4 3 0 = vR43_24 :=
  Dense.suffix (start := 24) (count := 8) qR43_32 pR43_24

private noncomputable def vR43_16 : Nat :=
  sevenBlock! R 6395 37 4 3 16 8 vR43_24

private theorem pR43_16 :
    Dense.pack ((R.drop 16).take 8) 6395 37 4 3 vR43_24 = vR43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_16 : Dense.pack (R.drop 16) 6395 37 4 3 0 = vR43_16 :=
  Dense.suffix (start := 16) (count := 8) qR43_24 pR43_16

private noncomputable def vR43_8 : Nat :=
  sevenBlock! R 6395 37 4 3 8 8 vR43_16

private theorem pR43_8 :
    Dense.pack ((R.drop 8).take 8) 6395 37 4 3 vR43_16 = vR43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_8 : Dense.pack (R.drop 8) 6395 37 4 3 0 = vR43_8 :=
  Dense.suffix (start := 8) (count := 8) qR43_16 pR43_8

private theorem pR43_0 :
    Dense.pack (R.take 8) 6395 37 4 3 vR43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_0 : Dense.pack R 6395 37 4 3 0 = result43 :=
  Dense.first (count := 8) qR43_8 pR43_0

private theorem check43 : Dense.widePack L 6395 37 4 3 0 = Dense.widePack R 6395 37 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL43_0,qR43_0]

theorem rowA4 : Signed.testRow L R 6395 m axis 4 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 4 := ht
  interval_cases t
  · exact Or.inr check40
  · exact Or.inr check41
  · exact Or.inr check42
  · exact Or.inr check43

end Erdos699.Peaks.Eight.Sides1602.P136
