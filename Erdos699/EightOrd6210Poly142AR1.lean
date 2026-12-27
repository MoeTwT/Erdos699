module

public import Erdos699.EightOrd6210Poly142AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.P142
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL10_136 : Nat :=
  sevenBlock! L 4419 31 1 0 136 7 0

private theorem qL10_136 : Dense.pack (L.drop 136) 4419 31 1 0 0 = vL10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL10_128 : Nat :=
  sevenBlock! L 4419 31 1 0 128 8 vL10_136

private theorem pL10_128 :
    Dense.pack ((L.drop 128).take 8) 4419 31 1 0 vL10_136 = vL10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_128 : Dense.pack (L.drop 128) 4419 31 1 0 0 = vL10_128 :=
  Dense.suffix (start := 128) (count := 8) qL10_136 pL10_128

private noncomputable def vL10_120 : Nat :=
  sevenBlock! L 4419 31 1 0 120 8 vL10_128

private theorem pL10_120 :
    Dense.pack ((L.drop 120).take 8) 4419 31 1 0 vL10_128 = vL10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_120 : Dense.pack (L.drop 120) 4419 31 1 0 0 = vL10_120 :=
  Dense.suffix (start := 120) (count := 8) qL10_128 pL10_120

private noncomputable def vL10_112 : Nat :=
  sevenBlock! L 4419 31 1 0 112 8 vL10_120

private theorem pL10_112 :
    Dense.pack ((L.drop 112).take 8) 4419 31 1 0 vL10_120 = vL10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_112 : Dense.pack (L.drop 112) 4419 31 1 0 0 = vL10_112 :=
  Dense.suffix (start := 112) (count := 8) qL10_120 pL10_112

private noncomputable def vL10_104 : Nat :=
  sevenBlock! L 4419 31 1 0 104 8 vL10_112

private theorem pL10_104 :
    Dense.pack ((L.drop 104).take 8) 4419 31 1 0 vL10_112 = vL10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_104 : Dense.pack (L.drop 104) 4419 31 1 0 0 = vL10_104 :=
  Dense.suffix (start := 104) (count := 8) qL10_112 pL10_104

private noncomputable def vL10_96 : Nat :=
  sevenBlock! L 4419 31 1 0 96 8 vL10_104

private theorem pL10_96 :
    Dense.pack ((L.drop 96).take 8) 4419 31 1 0 vL10_104 = vL10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_96 : Dense.pack (L.drop 96) 4419 31 1 0 0 = vL10_96 :=
  Dense.suffix (start := 96) (count := 8) qL10_104 pL10_96

private noncomputable def vL10_88 : Nat :=
  sevenBlock! L 4419 31 1 0 88 8 vL10_96

private theorem pL10_88 :
    Dense.pack ((L.drop 88).take 8) 4419 31 1 0 vL10_96 = vL10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_88 : Dense.pack (L.drop 88) 4419 31 1 0 0 = vL10_88 :=
  Dense.suffix (start := 88) (count := 8) qL10_96 pL10_88

private noncomputable def vL10_80 : Nat :=
  sevenBlock! L 4419 31 1 0 80 8 vL10_88

private theorem pL10_80 :
    Dense.pack ((L.drop 80).take 8) 4419 31 1 0 vL10_88 = vL10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_80 : Dense.pack (L.drop 80) 4419 31 1 0 0 = vL10_80 :=
  Dense.suffix (start := 80) (count := 8) qL10_88 pL10_80

private noncomputable def vL10_72 : Nat :=
  sevenBlock! L 4419 31 1 0 72 8 vL10_80

private theorem pL10_72 :
    Dense.pack ((L.drop 72).take 8) 4419 31 1 0 vL10_80 = vL10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_72 : Dense.pack (L.drop 72) 4419 31 1 0 0 = vL10_72 :=
  Dense.suffix (start := 72) (count := 8) qL10_80 pL10_72

private noncomputable def vL10_64 : Nat :=
  sevenBlock! L 4419 31 1 0 64 8 vL10_72

private theorem pL10_64 :
    Dense.pack ((L.drop 64).take 8) 4419 31 1 0 vL10_72 = vL10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_64 : Dense.pack (L.drop 64) 4419 31 1 0 0 = vL10_64 :=
  Dense.suffix (start := 64) (count := 8) qL10_72 pL10_64

private noncomputable def vL10_56 : Nat :=
  sevenBlock! L 4419 31 1 0 56 8 vL10_64

private theorem pL10_56 :
    Dense.pack ((L.drop 56).take 8) 4419 31 1 0 vL10_64 = vL10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_56 : Dense.pack (L.drop 56) 4419 31 1 0 0 = vL10_56 :=
  Dense.suffix (start := 56) (count := 8) qL10_64 pL10_56

private noncomputable def vL10_48 : Nat :=
  sevenBlock! L 4419 31 1 0 48 8 vL10_56

private theorem pL10_48 :
    Dense.pack ((L.drop 48).take 8) 4419 31 1 0 vL10_56 = vL10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_48 : Dense.pack (L.drop 48) 4419 31 1 0 0 = vL10_48 :=
  Dense.suffix (start := 48) (count := 8) qL10_56 pL10_48

private noncomputable def vL10_40 : Nat :=
  sevenBlock! L 4419 31 1 0 40 8 vL10_48

private theorem pL10_40 :
    Dense.pack ((L.drop 40).take 8) 4419 31 1 0 vL10_48 = vL10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_40 : Dense.pack (L.drop 40) 4419 31 1 0 0 = vL10_40 :=
  Dense.suffix (start := 40) (count := 8) qL10_48 pL10_40

private noncomputable def vL10_32 : Nat :=
  sevenBlock! L 4419 31 1 0 32 8 vL10_40

private theorem pL10_32 :
    Dense.pack ((L.drop 32).take 8) 4419 31 1 0 vL10_40 = vL10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_32 : Dense.pack (L.drop 32) 4419 31 1 0 0 = vL10_32 :=
  Dense.suffix (start := 32) (count := 8) qL10_40 pL10_32

private noncomputable def vL10_24 : Nat :=
  sevenBlock! L 4419 31 1 0 24 8 vL10_32

private theorem pL10_24 :
    Dense.pack ((L.drop 24).take 8) 4419 31 1 0 vL10_32 = vL10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_24 : Dense.pack (L.drop 24) 4419 31 1 0 0 = vL10_24 :=
  Dense.suffix (start := 24) (count := 8) qL10_32 pL10_24

private noncomputable def vL10_16 : Nat :=
  sevenBlock! L 4419 31 1 0 16 8 vL10_24

private theorem pL10_16 :
    Dense.pack ((L.drop 16).take 8) 4419 31 1 0 vL10_24 = vL10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_16 : Dense.pack (L.drop 16) 4419 31 1 0 0 = vL10_16 :=
  Dense.suffix (start := 16) (count := 8) qL10_24 pL10_16

private noncomputable def vL10_8 : Nat :=
  sevenBlock! L 4419 31 1 0 8 8 vL10_16

private theorem pL10_8 :
    Dense.pack ((L.drop 8).take 8) 4419 31 1 0 vL10_16 = vL10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_8 : Dense.pack (L.drop 8) 4419 31 1 0 0 = vL10_8 :=
  Dense.suffix (start := 8) (count := 8) qL10_16 pL10_8

private noncomputable def result10 : Nat :=
  sevenBlock! L 4419 31 1 0 0 8 vL10_8

private theorem pL10_0 :
    Dense.pack (L.take 8) 4419 31 1 0 vL10_8 = result10 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_0 : Dense.pack L 4419 31 1 0 0 = result10 :=
  Dense.first (count := 8) qL10_8 pL10_0

private noncomputable def vR10_136 : Nat :=
  sevenBlock! R 4419 31 1 0 136 7 0

private theorem qR10_136 : Dense.pack (R.drop 136) 4419 31 1 0 0 = vR10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR10_128 : Nat :=
  sevenBlock! R 4419 31 1 0 128 8 vR10_136

private theorem pR10_128 :
    Dense.pack ((R.drop 128).take 8) 4419 31 1 0 vR10_136 = vR10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_128 : Dense.pack (R.drop 128) 4419 31 1 0 0 = vR10_128 :=
  Dense.suffix (start := 128) (count := 8) qR10_136 pR10_128

private noncomputable def vR10_120 : Nat :=
  sevenBlock! R 4419 31 1 0 120 8 vR10_128

private theorem pR10_120 :
    Dense.pack ((R.drop 120).take 8) 4419 31 1 0 vR10_128 = vR10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_120 : Dense.pack (R.drop 120) 4419 31 1 0 0 = vR10_120 :=
  Dense.suffix (start := 120) (count := 8) qR10_128 pR10_120

private noncomputable def vR10_112 : Nat :=
  sevenBlock! R 4419 31 1 0 112 8 vR10_120

private theorem pR10_112 :
    Dense.pack ((R.drop 112).take 8) 4419 31 1 0 vR10_120 = vR10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_112 : Dense.pack (R.drop 112) 4419 31 1 0 0 = vR10_112 :=
  Dense.suffix (start := 112) (count := 8) qR10_120 pR10_112

private noncomputable def vR10_104 : Nat :=
  sevenBlock! R 4419 31 1 0 104 8 vR10_112

private theorem pR10_104 :
    Dense.pack ((R.drop 104).take 8) 4419 31 1 0 vR10_112 = vR10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_104 : Dense.pack (R.drop 104) 4419 31 1 0 0 = vR10_104 :=
  Dense.suffix (start := 104) (count := 8) qR10_112 pR10_104

private noncomputable def vR10_96 : Nat :=
  sevenBlock! R 4419 31 1 0 96 8 vR10_104

private theorem pR10_96 :
    Dense.pack ((R.drop 96).take 8) 4419 31 1 0 vR10_104 = vR10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_96 : Dense.pack (R.drop 96) 4419 31 1 0 0 = vR10_96 :=
  Dense.suffix (start := 96) (count := 8) qR10_104 pR10_96

private noncomputable def vR10_88 : Nat :=
  sevenBlock! R 4419 31 1 0 88 8 vR10_96

private theorem pR10_88 :
    Dense.pack ((R.drop 88).take 8) 4419 31 1 0 vR10_96 = vR10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_88 : Dense.pack (R.drop 88) 4419 31 1 0 0 = vR10_88 :=
  Dense.suffix (start := 88) (count := 8) qR10_96 pR10_88

private noncomputable def vR10_80 : Nat :=
  sevenBlock! R 4419 31 1 0 80 8 vR10_88

private theorem pR10_80 :
    Dense.pack ((R.drop 80).take 8) 4419 31 1 0 vR10_88 = vR10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_80 : Dense.pack (R.drop 80) 4419 31 1 0 0 = vR10_80 :=
  Dense.suffix (start := 80) (count := 8) qR10_88 pR10_80

private noncomputable def vR10_72 : Nat :=
  sevenBlock! R 4419 31 1 0 72 8 vR10_80

private theorem pR10_72 :
    Dense.pack ((R.drop 72).take 8) 4419 31 1 0 vR10_80 = vR10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_72 : Dense.pack (R.drop 72) 4419 31 1 0 0 = vR10_72 :=
  Dense.suffix (start := 72) (count := 8) qR10_80 pR10_72

private noncomputable def vR10_64 : Nat :=
  sevenBlock! R 4419 31 1 0 64 8 vR10_72

private theorem pR10_64 :
    Dense.pack ((R.drop 64).take 8) 4419 31 1 0 vR10_72 = vR10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_64 : Dense.pack (R.drop 64) 4419 31 1 0 0 = vR10_64 :=
  Dense.suffix (start := 64) (count := 8) qR10_72 pR10_64

private noncomputable def vR10_56 : Nat :=
  sevenBlock! R 4419 31 1 0 56 8 vR10_64

private theorem pR10_56 :
    Dense.pack ((R.drop 56).take 8) 4419 31 1 0 vR10_64 = vR10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_56 : Dense.pack (R.drop 56) 4419 31 1 0 0 = vR10_56 :=
  Dense.suffix (start := 56) (count := 8) qR10_64 pR10_56

private noncomputable def vR10_48 : Nat :=
  sevenBlock! R 4419 31 1 0 48 8 vR10_56

private theorem pR10_48 :
    Dense.pack ((R.drop 48).take 8) 4419 31 1 0 vR10_56 = vR10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_48 : Dense.pack (R.drop 48) 4419 31 1 0 0 = vR10_48 :=
  Dense.suffix (start := 48) (count := 8) qR10_56 pR10_48

private noncomputable def vR10_40 : Nat :=
  sevenBlock! R 4419 31 1 0 40 8 vR10_48

private theorem pR10_40 :
    Dense.pack ((R.drop 40).take 8) 4419 31 1 0 vR10_48 = vR10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_40 : Dense.pack (R.drop 40) 4419 31 1 0 0 = vR10_40 :=
  Dense.suffix (start := 40) (count := 8) qR10_48 pR10_40

private noncomputable def vR10_32 : Nat :=
  sevenBlock! R 4419 31 1 0 32 8 vR10_40

private theorem pR10_32 :
    Dense.pack ((R.drop 32).take 8) 4419 31 1 0 vR10_40 = vR10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_32 : Dense.pack (R.drop 32) 4419 31 1 0 0 = vR10_32 :=
  Dense.suffix (start := 32) (count := 8) qR10_40 pR10_32

private noncomputable def vR10_24 : Nat :=
  sevenBlock! R 4419 31 1 0 24 8 vR10_32

private theorem pR10_24 :
    Dense.pack ((R.drop 24).take 8) 4419 31 1 0 vR10_32 = vR10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_24 : Dense.pack (R.drop 24) 4419 31 1 0 0 = vR10_24 :=
  Dense.suffix (start := 24) (count := 8) qR10_32 pR10_24

private noncomputable def vR10_16 : Nat :=
  sevenBlock! R 4419 31 1 0 16 8 vR10_24

private theorem pR10_16 :
    Dense.pack ((R.drop 16).take 8) 4419 31 1 0 vR10_24 = vR10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_16 : Dense.pack (R.drop 16) 4419 31 1 0 0 = vR10_16 :=
  Dense.suffix (start := 16) (count := 8) qR10_24 pR10_16

private noncomputable def vR10_8 : Nat :=
  sevenBlock! R 4419 31 1 0 8 8 vR10_16

private theorem pR10_8 :
    Dense.pack ((R.drop 8).take 8) 4419 31 1 0 vR10_16 = vR10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_8 : Dense.pack (R.drop 8) 4419 31 1 0 0 = vR10_8 :=
  Dense.suffix (start := 8) (count := 8) qR10_16 pR10_8

private theorem pR10_0 :
    Dense.pack (R.take 8) 4419 31 1 0 vR10_8 = result10 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_0 : Dense.pack R 4419 31 1 0 0 = result10 :=
  Dense.first (count := 8) qR10_8 pR10_0

private theorem check10 : Dense.widePack L 4419 31 1 0 0 = Dense.widePack R 4419 31 1 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL10_0,qR10_0]

private theorem check11 : Dense.widePack L 4419 5 1 1 0 = Dense.widePack R 4419 5 1 1 0 := by
  decide +kernel

private noncomputable def vL12_136 : Nat :=
  sevenBlock! L 4419 35 1 2 136 7 0

private theorem qL12_136 : Dense.pack (L.drop 136) 4419 35 1 2 0 = vL12_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL12_128 : Nat :=
  sevenBlock! L 4419 35 1 2 128 8 vL12_136

private theorem pL12_128 :
    Dense.pack ((L.drop 128).take 8) 4419 35 1 2 vL12_136 = vL12_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_128 : Dense.pack (L.drop 128) 4419 35 1 2 0 = vL12_128 :=
  Dense.suffix (start := 128) (count := 8) qL12_136 pL12_128

private noncomputable def vL12_120 : Nat :=
  sevenBlock! L 4419 35 1 2 120 8 vL12_128

private theorem pL12_120 :
    Dense.pack ((L.drop 120).take 8) 4419 35 1 2 vL12_128 = vL12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_120 : Dense.pack (L.drop 120) 4419 35 1 2 0 = vL12_120 :=
  Dense.suffix (start := 120) (count := 8) qL12_128 pL12_120

private noncomputable def vL12_112 : Nat :=
  sevenBlock! L 4419 35 1 2 112 8 vL12_120

private theorem pL12_112 :
    Dense.pack ((L.drop 112).take 8) 4419 35 1 2 vL12_120 = vL12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_112 : Dense.pack (L.drop 112) 4419 35 1 2 0 = vL12_112 :=
  Dense.suffix (start := 112) (count := 8) qL12_120 pL12_112

private noncomputable def vL12_104 : Nat :=
  sevenBlock! L 4419 35 1 2 104 8 vL12_112

private theorem pL12_104 :
    Dense.pack ((L.drop 104).take 8) 4419 35 1 2 vL12_112 = vL12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_104 : Dense.pack (L.drop 104) 4419 35 1 2 0 = vL12_104 :=
  Dense.suffix (start := 104) (count := 8) qL12_112 pL12_104

private noncomputable def vL12_96 : Nat :=
  sevenBlock! L 4419 35 1 2 96 8 vL12_104

private theorem pL12_96 :
    Dense.pack ((L.drop 96).take 8) 4419 35 1 2 vL12_104 = vL12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_96 : Dense.pack (L.drop 96) 4419 35 1 2 0 = vL12_96 :=
  Dense.suffix (start := 96) (count := 8) qL12_104 pL12_96

private noncomputable def vL12_88 : Nat :=
  sevenBlock! L 4419 35 1 2 88 8 vL12_96

private theorem pL12_88 :
    Dense.pack ((L.drop 88).take 8) 4419 35 1 2 vL12_96 = vL12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_88 : Dense.pack (L.drop 88) 4419 35 1 2 0 = vL12_88 :=
  Dense.suffix (start := 88) (count := 8) qL12_96 pL12_88

private noncomputable def vL12_80 : Nat :=
  sevenBlock! L 4419 35 1 2 80 8 vL12_88

private theorem pL12_80 :
    Dense.pack ((L.drop 80).take 8) 4419 35 1 2 vL12_88 = vL12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_80 : Dense.pack (L.drop 80) 4419 35 1 2 0 = vL12_80 :=
  Dense.suffix (start := 80) (count := 8) qL12_88 pL12_80

private noncomputable def vL12_72 : Nat :=
  sevenBlock! L 4419 35 1 2 72 8 vL12_80

private theorem pL12_72 :
    Dense.pack ((L.drop 72).take 8) 4419 35 1 2 vL12_80 = vL12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_72 : Dense.pack (L.drop 72) 4419 35 1 2 0 = vL12_72 :=
  Dense.suffix (start := 72) (count := 8) qL12_80 pL12_72

private noncomputable def vL12_64 : Nat :=
  sevenBlock! L 4419 35 1 2 64 8 vL12_72

private theorem pL12_64 :
    Dense.pack ((L.drop 64).take 8) 4419 35 1 2 vL12_72 = vL12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_64 : Dense.pack (L.drop 64) 4419 35 1 2 0 = vL12_64 :=
  Dense.suffix (start := 64) (count := 8) qL12_72 pL12_64

private noncomputable def vL12_56 : Nat :=
  sevenBlock! L 4419 35 1 2 56 8 vL12_64

private theorem pL12_56 :
    Dense.pack ((L.drop 56).take 8) 4419 35 1 2 vL12_64 = vL12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_56 : Dense.pack (L.drop 56) 4419 35 1 2 0 = vL12_56 :=
  Dense.suffix (start := 56) (count := 8) qL12_64 pL12_56

private noncomputable def vL12_48 : Nat :=
  sevenBlock! L 4419 35 1 2 48 8 vL12_56

private theorem pL12_48 :
    Dense.pack ((L.drop 48).take 8) 4419 35 1 2 vL12_56 = vL12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_48 : Dense.pack (L.drop 48) 4419 35 1 2 0 = vL12_48 :=
  Dense.suffix (start := 48) (count := 8) qL12_56 pL12_48

private noncomputable def vL12_40 : Nat :=
  sevenBlock! L 4419 35 1 2 40 8 vL12_48

private theorem pL12_40 :
    Dense.pack ((L.drop 40).take 8) 4419 35 1 2 vL12_48 = vL12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_40 : Dense.pack (L.drop 40) 4419 35 1 2 0 = vL12_40 :=
  Dense.suffix (start := 40) (count := 8) qL12_48 pL12_40

private noncomputable def vL12_32 : Nat :=
  sevenBlock! L 4419 35 1 2 32 8 vL12_40

private theorem pL12_32 :
    Dense.pack ((L.drop 32).take 8) 4419 35 1 2 vL12_40 = vL12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_32 : Dense.pack (L.drop 32) 4419 35 1 2 0 = vL12_32 :=
  Dense.suffix (start := 32) (count := 8) qL12_40 pL12_32

private noncomputable def vL12_24 : Nat :=
  sevenBlock! L 4419 35 1 2 24 8 vL12_32

private theorem pL12_24 :
    Dense.pack ((L.drop 24).take 8) 4419 35 1 2 vL12_32 = vL12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_24 : Dense.pack (L.drop 24) 4419 35 1 2 0 = vL12_24 :=
  Dense.suffix (start := 24) (count := 8) qL12_32 pL12_24

private noncomputable def vL12_16 : Nat :=
  sevenBlock! L 4419 35 1 2 16 8 vL12_24

private theorem pL12_16 :
    Dense.pack ((L.drop 16).take 8) 4419 35 1 2 vL12_24 = vL12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_16 : Dense.pack (L.drop 16) 4419 35 1 2 0 = vL12_16 :=
  Dense.suffix (start := 16) (count := 8) qL12_24 pL12_16

private noncomputable def vL12_8 : Nat :=
  sevenBlock! L 4419 35 1 2 8 8 vL12_16

private theorem pL12_8 :
    Dense.pack ((L.drop 8).take 8) 4419 35 1 2 vL12_16 = vL12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_8 : Dense.pack (L.drop 8) 4419 35 1 2 0 = vL12_8 :=
  Dense.suffix (start := 8) (count := 8) qL12_16 pL12_8

private noncomputable def result12 : Nat :=
  sevenBlock! L 4419 35 1 2 0 8 vL12_8

private theorem pL12_0 :
    Dense.pack (L.take 8) 4419 35 1 2 vL12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_0 : Dense.pack L 4419 35 1 2 0 = result12 :=
  Dense.first (count := 8) qL12_8 pL12_0

private noncomputable def vR12_136 : Nat :=
  sevenBlock! R 4419 35 1 2 136 7 0

private theorem qR12_136 : Dense.pack (R.drop 136) 4419 35 1 2 0 = vR12_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR12_128 : Nat :=
  sevenBlock! R 4419 35 1 2 128 8 vR12_136

private theorem pR12_128 :
    Dense.pack ((R.drop 128).take 8) 4419 35 1 2 vR12_136 = vR12_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_128 : Dense.pack (R.drop 128) 4419 35 1 2 0 = vR12_128 :=
  Dense.suffix (start := 128) (count := 8) qR12_136 pR12_128

private noncomputable def vR12_120 : Nat :=
  sevenBlock! R 4419 35 1 2 120 8 vR12_128

private theorem pR12_120 :
    Dense.pack ((R.drop 120).take 8) 4419 35 1 2 vR12_128 = vR12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_120 : Dense.pack (R.drop 120) 4419 35 1 2 0 = vR12_120 :=
  Dense.suffix (start := 120) (count := 8) qR12_128 pR12_120

private noncomputable def vR12_112 : Nat :=
  sevenBlock! R 4419 35 1 2 112 8 vR12_120

private theorem pR12_112 :
    Dense.pack ((R.drop 112).take 8) 4419 35 1 2 vR12_120 = vR12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_112 : Dense.pack (R.drop 112) 4419 35 1 2 0 = vR12_112 :=
  Dense.suffix (start := 112) (count := 8) qR12_120 pR12_112

private noncomputable def vR12_104 : Nat :=
  sevenBlock! R 4419 35 1 2 104 8 vR12_112

private theorem pR12_104 :
    Dense.pack ((R.drop 104).take 8) 4419 35 1 2 vR12_112 = vR12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_104 : Dense.pack (R.drop 104) 4419 35 1 2 0 = vR12_104 :=
  Dense.suffix (start := 104) (count := 8) qR12_112 pR12_104

private noncomputable def vR12_96 : Nat :=
  sevenBlock! R 4419 35 1 2 96 8 vR12_104

private theorem pR12_96 :
    Dense.pack ((R.drop 96).take 8) 4419 35 1 2 vR12_104 = vR12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_96 : Dense.pack (R.drop 96) 4419 35 1 2 0 = vR12_96 :=
  Dense.suffix (start := 96) (count := 8) qR12_104 pR12_96

private noncomputable def vR12_88 : Nat :=
  sevenBlock! R 4419 35 1 2 88 8 vR12_96

private theorem pR12_88 :
    Dense.pack ((R.drop 88).take 8) 4419 35 1 2 vR12_96 = vR12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_88 : Dense.pack (R.drop 88) 4419 35 1 2 0 = vR12_88 :=
  Dense.suffix (start := 88) (count := 8) qR12_96 pR12_88

private noncomputable def vR12_80 : Nat :=
  sevenBlock! R 4419 35 1 2 80 8 vR12_88

private theorem pR12_80 :
    Dense.pack ((R.drop 80).take 8) 4419 35 1 2 vR12_88 = vR12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_80 : Dense.pack (R.drop 80) 4419 35 1 2 0 = vR12_80 :=
  Dense.suffix (start := 80) (count := 8) qR12_88 pR12_80

private noncomputable def vR12_72 : Nat :=
  sevenBlock! R 4419 35 1 2 72 8 vR12_80

private theorem pR12_72 :
    Dense.pack ((R.drop 72).take 8) 4419 35 1 2 vR12_80 = vR12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_72 : Dense.pack (R.drop 72) 4419 35 1 2 0 = vR12_72 :=
  Dense.suffix (start := 72) (count := 8) qR12_80 pR12_72

private noncomputable def vR12_64 : Nat :=
  sevenBlock! R 4419 35 1 2 64 8 vR12_72

private theorem pR12_64 :
    Dense.pack ((R.drop 64).take 8) 4419 35 1 2 vR12_72 = vR12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_64 : Dense.pack (R.drop 64) 4419 35 1 2 0 = vR12_64 :=
  Dense.suffix (start := 64) (count := 8) qR12_72 pR12_64

private noncomputable def vR12_56 : Nat :=
  sevenBlock! R 4419 35 1 2 56 8 vR12_64

private theorem pR12_56 :
    Dense.pack ((R.drop 56).take 8) 4419 35 1 2 vR12_64 = vR12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_56 : Dense.pack (R.drop 56) 4419 35 1 2 0 = vR12_56 :=
  Dense.suffix (start := 56) (count := 8) qR12_64 pR12_56

private noncomputable def vR12_48 : Nat :=
  sevenBlock! R 4419 35 1 2 48 8 vR12_56

private theorem pR12_48 :
    Dense.pack ((R.drop 48).take 8) 4419 35 1 2 vR12_56 = vR12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_48 : Dense.pack (R.drop 48) 4419 35 1 2 0 = vR12_48 :=
  Dense.suffix (start := 48) (count := 8) qR12_56 pR12_48

private noncomputable def vR12_40 : Nat :=
  sevenBlock! R 4419 35 1 2 40 8 vR12_48

private theorem pR12_40 :
    Dense.pack ((R.drop 40).take 8) 4419 35 1 2 vR12_48 = vR12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_40 : Dense.pack (R.drop 40) 4419 35 1 2 0 = vR12_40 :=
  Dense.suffix (start := 40) (count := 8) qR12_48 pR12_40

private noncomputable def vR12_32 : Nat :=
  sevenBlock! R 4419 35 1 2 32 8 vR12_40

private theorem pR12_32 :
    Dense.pack ((R.drop 32).take 8) 4419 35 1 2 vR12_40 = vR12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_32 : Dense.pack (R.drop 32) 4419 35 1 2 0 = vR12_32 :=
  Dense.suffix (start := 32) (count := 8) qR12_40 pR12_32

private noncomputable def vR12_24 : Nat :=
  sevenBlock! R 4419 35 1 2 24 8 vR12_32

private theorem pR12_24 :
    Dense.pack ((R.drop 24).take 8) 4419 35 1 2 vR12_32 = vR12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_24 : Dense.pack (R.drop 24) 4419 35 1 2 0 = vR12_24 :=
  Dense.suffix (start := 24) (count := 8) qR12_32 pR12_24

private noncomputable def vR12_16 : Nat :=
  sevenBlock! R 4419 35 1 2 16 8 vR12_24

private theorem pR12_16 :
    Dense.pack ((R.drop 16).take 8) 4419 35 1 2 vR12_24 = vR12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_16 : Dense.pack (R.drop 16) 4419 35 1 2 0 = vR12_16 :=
  Dense.suffix (start := 16) (count := 8) qR12_24 pR12_16

private noncomputable def vR12_8 : Nat :=
  sevenBlock! R 4419 35 1 2 8 8 vR12_16

private theorem pR12_8 :
    Dense.pack ((R.drop 8).take 8) 4419 35 1 2 vR12_16 = vR12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_8 : Dense.pack (R.drop 8) 4419 35 1 2 0 = vR12_8 :=
  Dense.suffix (start := 8) (count := 8) qR12_16 pR12_8

private theorem pR12_0 :
    Dense.pack (R.take 8) 4419 35 1 2 vR12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_0 : Dense.pack R 4419 35 1 2 0 = result12 :=
  Dense.first (count := 8) qR12_8 pR12_0

private theorem check12 : Dense.widePack L 4419 35 1 2 0 = Dense.widePack R 4419 35 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL12_0,qR12_0]

private noncomputable def vL13_136 : Nat :=
  sevenBlock! L 4419 26 1 3 136 7 0

private theorem qL13_136 : Dense.pack (L.drop 136) 4419 26 1 3 0 = vL13_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL13_128 : Nat :=
  sevenBlock! L 4419 26 1 3 128 8 vL13_136

private theorem pL13_128 :
    Dense.pack ((L.drop 128).take 8) 4419 26 1 3 vL13_136 = vL13_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_128 : Dense.pack (L.drop 128) 4419 26 1 3 0 = vL13_128 :=
  Dense.suffix (start := 128) (count := 8) qL13_136 pL13_128

private noncomputable def vL13_120 : Nat :=
  sevenBlock! L 4419 26 1 3 120 8 vL13_128

private theorem pL13_120 :
    Dense.pack ((L.drop 120).take 8) 4419 26 1 3 vL13_128 = vL13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_120 : Dense.pack (L.drop 120) 4419 26 1 3 0 = vL13_120 :=
  Dense.suffix (start := 120) (count := 8) qL13_128 pL13_120

private noncomputable def vL13_112 : Nat :=
  sevenBlock! L 4419 26 1 3 112 8 vL13_120

private theorem pL13_112 :
    Dense.pack ((L.drop 112).take 8) 4419 26 1 3 vL13_120 = vL13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_112 : Dense.pack (L.drop 112) 4419 26 1 3 0 = vL13_112 :=
  Dense.suffix (start := 112) (count := 8) qL13_120 pL13_112

private noncomputable def vL13_104 : Nat :=
  sevenBlock! L 4419 26 1 3 104 8 vL13_112

private theorem pL13_104 :
    Dense.pack ((L.drop 104).take 8) 4419 26 1 3 vL13_112 = vL13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_104 : Dense.pack (L.drop 104) 4419 26 1 3 0 = vL13_104 :=
  Dense.suffix (start := 104) (count := 8) qL13_112 pL13_104

private noncomputable def vL13_96 : Nat :=
  sevenBlock! L 4419 26 1 3 96 8 vL13_104

private theorem pL13_96 :
    Dense.pack ((L.drop 96).take 8) 4419 26 1 3 vL13_104 = vL13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_96 : Dense.pack (L.drop 96) 4419 26 1 3 0 = vL13_96 :=
  Dense.suffix (start := 96) (count := 8) qL13_104 pL13_96

private noncomputable def vL13_88 : Nat :=
  sevenBlock! L 4419 26 1 3 88 8 vL13_96

private theorem pL13_88 :
    Dense.pack ((L.drop 88).take 8) 4419 26 1 3 vL13_96 = vL13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_88 : Dense.pack (L.drop 88) 4419 26 1 3 0 = vL13_88 :=
  Dense.suffix (start := 88) (count := 8) qL13_96 pL13_88

private noncomputable def vL13_80 : Nat :=
  sevenBlock! L 4419 26 1 3 80 8 vL13_88

private theorem pL13_80 :
    Dense.pack ((L.drop 80).take 8) 4419 26 1 3 vL13_88 = vL13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_80 : Dense.pack (L.drop 80) 4419 26 1 3 0 = vL13_80 :=
  Dense.suffix (start := 80) (count := 8) qL13_88 pL13_80

private noncomputable def vL13_72 : Nat :=
  sevenBlock! L 4419 26 1 3 72 8 vL13_80

private theorem pL13_72 :
    Dense.pack ((L.drop 72).take 8) 4419 26 1 3 vL13_80 = vL13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_72 : Dense.pack (L.drop 72) 4419 26 1 3 0 = vL13_72 :=
  Dense.suffix (start := 72) (count := 8) qL13_80 pL13_72

private noncomputable def vL13_64 : Nat :=
  sevenBlock! L 4419 26 1 3 64 8 vL13_72

private theorem pL13_64 :
    Dense.pack ((L.drop 64).take 8) 4419 26 1 3 vL13_72 = vL13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_64 : Dense.pack (L.drop 64) 4419 26 1 3 0 = vL13_64 :=
  Dense.suffix (start := 64) (count := 8) qL13_72 pL13_64

private noncomputable def vL13_56 : Nat :=
  sevenBlock! L 4419 26 1 3 56 8 vL13_64

private theorem pL13_56 :
    Dense.pack ((L.drop 56).take 8) 4419 26 1 3 vL13_64 = vL13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_56 : Dense.pack (L.drop 56) 4419 26 1 3 0 = vL13_56 :=
  Dense.suffix (start := 56) (count := 8) qL13_64 pL13_56

private noncomputable def vL13_48 : Nat :=
  sevenBlock! L 4419 26 1 3 48 8 vL13_56

private theorem pL13_48 :
    Dense.pack ((L.drop 48).take 8) 4419 26 1 3 vL13_56 = vL13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_48 : Dense.pack (L.drop 48) 4419 26 1 3 0 = vL13_48 :=
  Dense.suffix (start := 48) (count := 8) qL13_56 pL13_48

private noncomputable def vL13_40 : Nat :=
  sevenBlock! L 4419 26 1 3 40 8 vL13_48

private theorem pL13_40 :
    Dense.pack ((L.drop 40).take 8) 4419 26 1 3 vL13_48 = vL13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_40 : Dense.pack (L.drop 40) 4419 26 1 3 0 = vL13_40 :=
  Dense.suffix (start := 40) (count := 8) qL13_48 pL13_40

private noncomputable def vL13_32 : Nat :=
  sevenBlock! L 4419 26 1 3 32 8 vL13_40

private theorem pL13_32 :
    Dense.pack ((L.drop 32).take 8) 4419 26 1 3 vL13_40 = vL13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_32 : Dense.pack (L.drop 32) 4419 26 1 3 0 = vL13_32 :=
  Dense.suffix (start := 32) (count := 8) qL13_40 pL13_32

private noncomputable def vL13_24 : Nat :=
  sevenBlock! L 4419 26 1 3 24 8 vL13_32

private theorem pL13_24 :
    Dense.pack ((L.drop 24).take 8) 4419 26 1 3 vL13_32 = vL13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_24 : Dense.pack (L.drop 24) 4419 26 1 3 0 = vL13_24 :=
  Dense.suffix (start := 24) (count := 8) qL13_32 pL13_24

private noncomputable def vL13_16 : Nat :=
  sevenBlock! L 4419 26 1 3 16 8 vL13_24

private theorem pL13_16 :
    Dense.pack ((L.drop 16).take 8) 4419 26 1 3 vL13_24 = vL13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_16 : Dense.pack (L.drop 16) 4419 26 1 3 0 = vL13_16 :=
  Dense.suffix (start := 16) (count := 8) qL13_24 pL13_16

private noncomputable def vL13_8 : Nat :=
  sevenBlock! L 4419 26 1 3 8 8 vL13_16

private theorem pL13_8 :
    Dense.pack ((L.drop 8).take 8) 4419 26 1 3 vL13_16 = vL13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_8 : Dense.pack (L.drop 8) 4419 26 1 3 0 = vL13_8 :=
  Dense.suffix (start := 8) (count := 8) qL13_16 pL13_8

private noncomputable def result13 : Nat :=
  sevenBlock! L 4419 26 1 3 0 8 vL13_8

private theorem pL13_0 :
    Dense.pack (L.take 8) 4419 26 1 3 vL13_8 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_0 : Dense.pack L 4419 26 1 3 0 = result13 :=
  Dense.first (count := 8) qL13_8 pL13_0

private noncomputable def vR13_136 : Nat :=
  sevenBlock! R 4419 26 1 3 136 7 0

private theorem qR13_136 : Dense.pack (R.drop 136) 4419 26 1 3 0 = vR13_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR13_128 : Nat :=
  sevenBlock! R 4419 26 1 3 128 8 vR13_136

private theorem pR13_128 :
    Dense.pack ((R.drop 128).take 8) 4419 26 1 3 vR13_136 = vR13_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_128 : Dense.pack (R.drop 128) 4419 26 1 3 0 = vR13_128 :=
  Dense.suffix (start := 128) (count := 8) qR13_136 pR13_128

private noncomputable def vR13_120 : Nat :=
  sevenBlock! R 4419 26 1 3 120 8 vR13_128

private theorem pR13_120 :
    Dense.pack ((R.drop 120).take 8) 4419 26 1 3 vR13_128 = vR13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_120 : Dense.pack (R.drop 120) 4419 26 1 3 0 = vR13_120 :=
  Dense.suffix (start := 120) (count := 8) qR13_128 pR13_120

private noncomputable def vR13_112 : Nat :=
  sevenBlock! R 4419 26 1 3 112 8 vR13_120

private theorem pR13_112 :
    Dense.pack ((R.drop 112).take 8) 4419 26 1 3 vR13_120 = vR13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_112 : Dense.pack (R.drop 112) 4419 26 1 3 0 = vR13_112 :=
  Dense.suffix (start := 112) (count := 8) qR13_120 pR13_112

private noncomputable def vR13_104 : Nat :=
  sevenBlock! R 4419 26 1 3 104 8 vR13_112

private theorem pR13_104 :
    Dense.pack ((R.drop 104).take 8) 4419 26 1 3 vR13_112 = vR13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_104 : Dense.pack (R.drop 104) 4419 26 1 3 0 = vR13_104 :=
  Dense.suffix (start := 104) (count := 8) qR13_112 pR13_104

private noncomputable def vR13_96 : Nat :=
  sevenBlock! R 4419 26 1 3 96 8 vR13_104

private theorem pR13_96 :
    Dense.pack ((R.drop 96).take 8) 4419 26 1 3 vR13_104 = vR13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_96 : Dense.pack (R.drop 96) 4419 26 1 3 0 = vR13_96 :=
  Dense.suffix (start := 96) (count := 8) qR13_104 pR13_96

private noncomputable def vR13_88 : Nat :=
  sevenBlock! R 4419 26 1 3 88 8 vR13_96

private theorem pR13_88 :
    Dense.pack ((R.drop 88).take 8) 4419 26 1 3 vR13_96 = vR13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_88 : Dense.pack (R.drop 88) 4419 26 1 3 0 = vR13_88 :=
  Dense.suffix (start := 88) (count := 8) qR13_96 pR13_88

private noncomputable def vR13_80 : Nat :=
  sevenBlock! R 4419 26 1 3 80 8 vR13_88

private theorem pR13_80 :
    Dense.pack ((R.drop 80).take 8) 4419 26 1 3 vR13_88 = vR13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_80 : Dense.pack (R.drop 80) 4419 26 1 3 0 = vR13_80 :=
  Dense.suffix (start := 80) (count := 8) qR13_88 pR13_80

private noncomputable def vR13_72 : Nat :=
  sevenBlock! R 4419 26 1 3 72 8 vR13_80

private theorem pR13_72 :
    Dense.pack ((R.drop 72).take 8) 4419 26 1 3 vR13_80 = vR13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_72 : Dense.pack (R.drop 72) 4419 26 1 3 0 = vR13_72 :=
  Dense.suffix (start := 72) (count := 8) qR13_80 pR13_72

private noncomputable def vR13_64 : Nat :=
  sevenBlock! R 4419 26 1 3 64 8 vR13_72

private theorem pR13_64 :
    Dense.pack ((R.drop 64).take 8) 4419 26 1 3 vR13_72 = vR13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_64 : Dense.pack (R.drop 64) 4419 26 1 3 0 = vR13_64 :=
  Dense.suffix (start := 64) (count := 8) qR13_72 pR13_64

private noncomputable def vR13_56 : Nat :=
  sevenBlock! R 4419 26 1 3 56 8 vR13_64

private theorem pR13_56 :
    Dense.pack ((R.drop 56).take 8) 4419 26 1 3 vR13_64 = vR13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_56 : Dense.pack (R.drop 56) 4419 26 1 3 0 = vR13_56 :=
  Dense.suffix (start := 56) (count := 8) qR13_64 pR13_56

private noncomputable def vR13_48 : Nat :=
  sevenBlock! R 4419 26 1 3 48 8 vR13_56

private theorem pR13_48 :
    Dense.pack ((R.drop 48).take 8) 4419 26 1 3 vR13_56 = vR13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_48 : Dense.pack (R.drop 48) 4419 26 1 3 0 = vR13_48 :=
  Dense.suffix (start := 48) (count := 8) qR13_56 pR13_48

private noncomputable def vR13_40 : Nat :=
  sevenBlock! R 4419 26 1 3 40 8 vR13_48

private theorem pR13_40 :
    Dense.pack ((R.drop 40).take 8) 4419 26 1 3 vR13_48 = vR13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_40 : Dense.pack (R.drop 40) 4419 26 1 3 0 = vR13_40 :=
  Dense.suffix (start := 40) (count := 8) qR13_48 pR13_40

private noncomputable def vR13_32 : Nat :=
  sevenBlock! R 4419 26 1 3 32 8 vR13_40

private theorem pR13_32 :
    Dense.pack ((R.drop 32).take 8) 4419 26 1 3 vR13_40 = vR13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_32 : Dense.pack (R.drop 32) 4419 26 1 3 0 = vR13_32 :=
  Dense.suffix (start := 32) (count := 8) qR13_40 pR13_32

private noncomputable def vR13_24 : Nat :=
  sevenBlock! R 4419 26 1 3 24 8 vR13_32

private theorem pR13_24 :
    Dense.pack ((R.drop 24).take 8) 4419 26 1 3 vR13_32 = vR13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_24 : Dense.pack (R.drop 24) 4419 26 1 3 0 = vR13_24 :=
  Dense.suffix (start := 24) (count := 8) qR13_32 pR13_24

private noncomputable def vR13_16 : Nat :=
  sevenBlock! R 4419 26 1 3 16 8 vR13_24

private theorem pR13_16 :
    Dense.pack ((R.drop 16).take 8) 4419 26 1 3 vR13_24 = vR13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_16 : Dense.pack (R.drop 16) 4419 26 1 3 0 = vR13_16 :=
  Dense.suffix (start := 16) (count := 8) qR13_24 pR13_16

private noncomputable def vR13_8 : Nat :=
  sevenBlock! R 4419 26 1 3 8 8 vR13_16

private theorem pR13_8 :
    Dense.pack ((R.drop 8).take 8) 4419 26 1 3 vR13_16 = vR13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_8 : Dense.pack (R.drop 8) 4419 26 1 3 0 = vR13_8 :=
  Dense.suffix (start := 8) (count := 8) qR13_16 pR13_8

private theorem pR13_0 :
    Dense.pack (R.take 8) 4419 26 1 3 vR13_8 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_0 : Dense.pack R 4419 26 1 3 0 = result13 :=
  Dense.first (count := 8) qR13_8 pR13_0

private theorem check13 : Dense.widePack L 4419 26 1 3 0 = Dense.widePack R 4419 26 1 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL13_0,qR13_0]

private noncomputable def vL14_136 : Nat :=
  sevenBlock! L 4419 28 1 4 136 7 0

private theorem qL14_136 : Dense.pack (L.drop 136) 4419 28 1 4 0 = vL14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL14_128 : Nat :=
  sevenBlock! L 4419 28 1 4 128 8 vL14_136

private theorem pL14_128 :
    Dense.pack ((L.drop 128).take 8) 4419 28 1 4 vL14_136 = vL14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_128 : Dense.pack (L.drop 128) 4419 28 1 4 0 = vL14_128 :=
  Dense.suffix (start := 128) (count := 8) qL14_136 pL14_128

private noncomputable def vL14_120 : Nat :=
  sevenBlock! L 4419 28 1 4 120 8 vL14_128

private theorem pL14_120 :
    Dense.pack ((L.drop 120).take 8) 4419 28 1 4 vL14_128 = vL14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_120 : Dense.pack (L.drop 120) 4419 28 1 4 0 = vL14_120 :=
  Dense.suffix (start := 120) (count := 8) qL14_128 pL14_120

private noncomputable def vL14_112 : Nat :=
  sevenBlock! L 4419 28 1 4 112 8 vL14_120

private theorem pL14_112 :
    Dense.pack ((L.drop 112).take 8) 4419 28 1 4 vL14_120 = vL14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_112 : Dense.pack (L.drop 112) 4419 28 1 4 0 = vL14_112 :=
  Dense.suffix (start := 112) (count := 8) qL14_120 pL14_112

private noncomputable def vL14_104 : Nat :=
  sevenBlock! L 4419 28 1 4 104 8 vL14_112

private theorem pL14_104 :
    Dense.pack ((L.drop 104).take 8) 4419 28 1 4 vL14_112 = vL14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_104 : Dense.pack (L.drop 104) 4419 28 1 4 0 = vL14_104 :=
  Dense.suffix (start := 104) (count := 8) qL14_112 pL14_104

private noncomputable def vL14_96 : Nat :=
  sevenBlock! L 4419 28 1 4 96 8 vL14_104

private theorem pL14_96 :
    Dense.pack ((L.drop 96).take 8) 4419 28 1 4 vL14_104 = vL14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_96 : Dense.pack (L.drop 96) 4419 28 1 4 0 = vL14_96 :=
  Dense.suffix (start := 96) (count := 8) qL14_104 pL14_96

private noncomputable def vL14_88 : Nat :=
  sevenBlock! L 4419 28 1 4 88 8 vL14_96

private theorem pL14_88 :
    Dense.pack ((L.drop 88).take 8) 4419 28 1 4 vL14_96 = vL14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_88 : Dense.pack (L.drop 88) 4419 28 1 4 0 = vL14_88 :=
  Dense.suffix (start := 88) (count := 8) qL14_96 pL14_88

private noncomputable def vL14_80 : Nat :=
  sevenBlock! L 4419 28 1 4 80 8 vL14_88

private theorem pL14_80 :
    Dense.pack ((L.drop 80).take 8) 4419 28 1 4 vL14_88 = vL14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_80 : Dense.pack (L.drop 80) 4419 28 1 4 0 = vL14_80 :=
  Dense.suffix (start := 80) (count := 8) qL14_88 pL14_80

private noncomputable def vL14_72 : Nat :=
  sevenBlock! L 4419 28 1 4 72 8 vL14_80

private theorem pL14_72 :
    Dense.pack ((L.drop 72).take 8) 4419 28 1 4 vL14_80 = vL14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_72 : Dense.pack (L.drop 72) 4419 28 1 4 0 = vL14_72 :=
  Dense.suffix (start := 72) (count := 8) qL14_80 pL14_72

private noncomputable def vL14_64 : Nat :=
  sevenBlock! L 4419 28 1 4 64 8 vL14_72

private theorem pL14_64 :
    Dense.pack ((L.drop 64).take 8) 4419 28 1 4 vL14_72 = vL14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_64 : Dense.pack (L.drop 64) 4419 28 1 4 0 = vL14_64 :=
  Dense.suffix (start := 64) (count := 8) qL14_72 pL14_64

private noncomputable def vL14_56 : Nat :=
  sevenBlock! L 4419 28 1 4 56 8 vL14_64

private theorem pL14_56 :
    Dense.pack ((L.drop 56).take 8) 4419 28 1 4 vL14_64 = vL14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_56 : Dense.pack (L.drop 56) 4419 28 1 4 0 = vL14_56 :=
  Dense.suffix (start := 56) (count := 8) qL14_64 pL14_56

private noncomputable def vL14_48 : Nat :=
  sevenBlock! L 4419 28 1 4 48 8 vL14_56

private theorem pL14_48 :
    Dense.pack ((L.drop 48).take 8) 4419 28 1 4 vL14_56 = vL14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_48 : Dense.pack (L.drop 48) 4419 28 1 4 0 = vL14_48 :=
  Dense.suffix (start := 48) (count := 8) qL14_56 pL14_48

private noncomputable def vL14_40 : Nat :=
  sevenBlock! L 4419 28 1 4 40 8 vL14_48

private theorem pL14_40 :
    Dense.pack ((L.drop 40).take 8) 4419 28 1 4 vL14_48 = vL14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_40 : Dense.pack (L.drop 40) 4419 28 1 4 0 = vL14_40 :=
  Dense.suffix (start := 40) (count := 8) qL14_48 pL14_40

private noncomputable def vL14_32 : Nat :=
  sevenBlock! L 4419 28 1 4 32 8 vL14_40

private theorem pL14_32 :
    Dense.pack ((L.drop 32).take 8) 4419 28 1 4 vL14_40 = vL14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_32 : Dense.pack (L.drop 32) 4419 28 1 4 0 = vL14_32 :=
  Dense.suffix (start := 32) (count := 8) qL14_40 pL14_32

private noncomputable def vL14_24 : Nat :=
  sevenBlock! L 4419 28 1 4 24 8 vL14_32

private theorem pL14_24 :
    Dense.pack ((L.drop 24).take 8) 4419 28 1 4 vL14_32 = vL14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_24 : Dense.pack (L.drop 24) 4419 28 1 4 0 = vL14_24 :=
  Dense.suffix (start := 24) (count := 8) qL14_32 pL14_24

private noncomputable def vL14_16 : Nat :=
  sevenBlock! L 4419 28 1 4 16 8 vL14_24

private theorem pL14_16 :
    Dense.pack ((L.drop 16).take 8) 4419 28 1 4 vL14_24 = vL14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_16 : Dense.pack (L.drop 16) 4419 28 1 4 0 = vL14_16 :=
  Dense.suffix (start := 16) (count := 8) qL14_24 pL14_16

private noncomputable def vL14_8 : Nat :=
  sevenBlock! L 4419 28 1 4 8 8 vL14_16

private theorem pL14_8 :
    Dense.pack ((L.drop 8).take 8) 4419 28 1 4 vL14_16 = vL14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_8 : Dense.pack (L.drop 8) 4419 28 1 4 0 = vL14_8 :=
  Dense.suffix (start := 8) (count := 8) qL14_16 pL14_8

private noncomputable def result14 : Nat :=
  sevenBlock! L 4419 28 1 4 0 8 vL14_8

private theorem pL14_0 :
    Dense.pack (L.take 8) 4419 28 1 4 vL14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_0 : Dense.pack L 4419 28 1 4 0 = result14 :=
  Dense.first (count := 8) qL14_8 pL14_0

private noncomputable def vR14_136 : Nat :=
  sevenBlock! R 4419 28 1 4 136 7 0

private theorem qR14_136 : Dense.pack (R.drop 136) 4419 28 1 4 0 = vR14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR14_128 : Nat :=
  sevenBlock! R 4419 28 1 4 128 8 vR14_136

private theorem pR14_128 :
    Dense.pack ((R.drop 128).take 8) 4419 28 1 4 vR14_136 = vR14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_128 : Dense.pack (R.drop 128) 4419 28 1 4 0 = vR14_128 :=
  Dense.suffix (start := 128) (count := 8) qR14_136 pR14_128

private noncomputable def vR14_120 : Nat :=
  sevenBlock! R 4419 28 1 4 120 8 vR14_128

private theorem pR14_120 :
    Dense.pack ((R.drop 120).take 8) 4419 28 1 4 vR14_128 = vR14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_120 : Dense.pack (R.drop 120) 4419 28 1 4 0 = vR14_120 :=
  Dense.suffix (start := 120) (count := 8) qR14_128 pR14_120

private noncomputable def vR14_112 : Nat :=
  sevenBlock! R 4419 28 1 4 112 8 vR14_120

private theorem pR14_112 :
    Dense.pack ((R.drop 112).take 8) 4419 28 1 4 vR14_120 = vR14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_112 : Dense.pack (R.drop 112) 4419 28 1 4 0 = vR14_112 :=
  Dense.suffix (start := 112) (count := 8) qR14_120 pR14_112

private noncomputable def vR14_104 : Nat :=
  sevenBlock! R 4419 28 1 4 104 8 vR14_112

private theorem pR14_104 :
    Dense.pack ((R.drop 104).take 8) 4419 28 1 4 vR14_112 = vR14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_104 : Dense.pack (R.drop 104) 4419 28 1 4 0 = vR14_104 :=
  Dense.suffix (start := 104) (count := 8) qR14_112 pR14_104

private noncomputable def vR14_96 : Nat :=
  sevenBlock! R 4419 28 1 4 96 8 vR14_104

private theorem pR14_96 :
    Dense.pack ((R.drop 96).take 8) 4419 28 1 4 vR14_104 = vR14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_96 : Dense.pack (R.drop 96) 4419 28 1 4 0 = vR14_96 :=
  Dense.suffix (start := 96) (count := 8) qR14_104 pR14_96

private noncomputable def vR14_88 : Nat :=
  sevenBlock! R 4419 28 1 4 88 8 vR14_96

private theorem pR14_88 :
    Dense.pack ((R.drop 88).take 8) 4419 28 1 4 vR14_96 = vR14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_88 : Dense.pack (R.drop 88) 4419 28 1 4 0 = vR14_88 :=
  Dense.suffix (start := 88) (count := 8) qR14_96 pR14_88

private noncomputable def vR14_80 : Nat :=
  sevenBlock! R 4419 28 1 4 80 8 vR14_88

private theorem pR14_80 :
    Dense.pack ((R.drop 80).take 8) 4419 28 1 4 vR14_88 = vR14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_80 : Dense.pack (R.drop 80) 4419 28 1 4 0 = vR14_80 :=
  Dense.suffix (start := 80) (count := 8) qR14_88 pR14_80

private noncomputable def vR14_72 : Nat :=
  sevenBlock! R 4419 28 1 4 72 8 vR14_80

private theorem pR14_72 :
    Dense.pack ((R.drop 72).take 8) 4419 28 1 4 vR14_80 = vR14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_72 : Dense.pack (R.drop 72) 4419 28 1 4 0 = vR14_72 :=
  Dense.suffix (start := 72) (count := 8) qR14_80 pR14_72

private noncomputable def vR14_64 : Nat :=
  sevenBlock! R 4419 28 1 4 64 8 vR14_72

private theorem pR14_64 :
    Dense.pack ((R.drop 64).take 8) 4419 28 1 4 vR14_72 = vR14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_64 : Dense.pack (R.drop 64) 4419 28 1 4 0 = vR14_64 :=
  Dense.suffix (start := 64) (count := 8) qR14_72 pR14_64

private noncomputable def vR14_56 : Nat :=
  sevenBlock! R 4419 28 1 4 56 8 vR14_64

private theorem pR14_56 :
    Dense.pack ((R.drop 56).take 8) 4419 28 1 4 vR14_64 = vR14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_56 : Dense.pack (R.drop 56) 4419 28 1 4 0 = vR14_56 :=
  Dense.suffix (start := 56) (count := 8) qR14_64 pR14_56

private noncomputable def vR14_48 : Nat :=
  sevenBlock! R 4419 28 1 4 48 8 vR14_56

private theorem pR14_48 :
    Dense.pack ((R.drop 48).take 8) 4419 28 1 4 vR14_56 = vR14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_48 : Dense.pack (R.drop 48) 4419 28 1 4 0 = vR14_48 :=
  Dense.suffix (start := 48) (count := 8) qR14_56 pR14_48

private noncomputable def vR14_40 : Nat :=
  sevenBlock! R 4419 28 1 4 40 8 vR14_48

private theorem pR14_40 :
    Dense.pack ((R.drop 40).take 8) 4419 28 1 4 vR14_48 = vR14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_40 : Dense.pack (R.drop 40) 4419 28 1 4 0 = vR14_40 :=
  Dense.suffix (start := 40) (count := 8) qR14_48 pR14_40

private noncomputable def vR14_32 : Nat :=
  sevenBlock! R 4419 28 1 4 32 8 vR14_40

private theorem pR14_32 :
    Dense.pack ((R.drop 32).take 8) 4419 28 1 4 vR14_40 = vR14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_32 : Dense.pack (R.drop 32) 4419 28 1 4 0 = vR14_32 :=
  Dense.suffix (start := 32) (count := 8) qR14_40 pR14_32

private noncomputable def vR14_24 : Nat :=
  sevenBlock! R 4419 28 1 4 24 8 vR14_32

private theorem pR14_24 :
    Dense.pack ((R.drop 24).take 8) 4419 28 1 4 vR14_32 = vR14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_24 : Dense.pack (R.drop 24) 4419 28 1 4 0 = vR14_24 :=
  Dense.suffix (start := 24) (count := 8) qR14_32 pR14_24

private noncomputable def vR14_16 : Nat :=
  sevenBlock! R 4419 28 1 4 16 8 vR14_24

private theorem pR14_16 :
    Dense.pack ((R.drop 16).take 8) 4419 28 1 4 vR14_24 = vR14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_16 : Dense.pack (R.drop 16) 4419 28 1 4 0 = vR14_16 :=
  Dense.suffix (start := 16) (count := 8) qR14_24 pR14_16

private noncomputable def vR14_8 : Nat :=
  sevenBlock! R 4419 28 1 4 8 8 vR14_16

private theorem pR14_8 :
    Dense.pack ((R.drop 8).take 8) 4419 28 1 4 vR14_16 = vR14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_8 : Dense.pack (R.drop 8) 4419 28 1 4 0 = vR14_8 :=
  Dense.suffix (start := 8) (count := 8) qR14_16 pR14_8

private theorem pR14_0 :
    Dense.pack (R.take 8) 4419 28 1 4 vR14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_0 : Dense.pack R 4419 28 1 4 0 = result14 :=
  Dense.first (count := 8) qR14_8 pR14_0

private theorem check14 : Dense.widePack L 4419 28 1 4 0 = Dense.widePack R 4419 28 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL14_0,qR14_0]

private theorem check15 : Dense.widePack L 4419 3 1 5 0 = Dense.widePack R 4419 3 1 5 0 := by
  decide +kernel

private theorem check16 : Dense.widePack L 4419 9 1 6 0 = Dense.widePack R 4419 9 1 6 0 := by
  decide +kernel

theorem rowA1 : Signed.testRow L R 4419 m axis 1 = true := by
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

end Erdos699.Peaks.Eight.Ord6210.P142
