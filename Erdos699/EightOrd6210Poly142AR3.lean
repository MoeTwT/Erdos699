module

public import Erdos699.EightOrd6210Poly142AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 3 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.P142
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL30_136 : Nat :=
  sevenBlock! L 4419 36 3 0 136 7 0

private theorem qL30_136 : Dense.pack (L.drop 136) 4419 36 3 0 0 = vL30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL30_128 : Nat :=
  sevenBlock! L 4419 36 3 0 128 8 vL30_136

private theorem pL30_128 :
    Dense.pack ((L.drop 128).take 8) 4419 36 3 0 vL30_136 = vL30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_128 : Dense.pack (L.drop 128) 4419 36 3 0 0 = vL30_128 :=
  Dense.suffix (start := 128) (count := 8) qL30_136 pL30_128

private noncomputable def vL30_120 : Nat :=
  sevenBlock! L 4419 36 3 0 120 8 vL30_128

private theorem pL30_120 :
    Dense.pack ((L.drop 120).take 8) 4419 36 3 0 vL30_128 = vL30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_120 : Dense.pack (L.drop 120) 4419 36 3 0 0 = vL30_120 :=
  Dense.suffix (start := 120) (count := 8) qL30_128 pL30_120

private noncomputable def vL30_112 : Nat :=
  sevenBlock! L 4419 36 3 0 112 8 vL30_120

private theorem pL30_112 :
    Dense.pack ((L.drop 112).take 8) 4419 36 3 0 vL30_120 = vL30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_112 : Dense.pack (L.drop 112) 4419 36 3 0 0 = vL30_112 :=
  Dense.suffix (start := 112) (count := 8) qL30_120 pL30_112

private noncomputable def vL30_104 : Nat :=
  sevenBlock! L 4419 36 3 0 104 8 vL30_112

private theorem pL30_104 :
    Dense.pack ((L.drop 104).take 8) 4419 36 3 0 vL30_112 = vL30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_104 : Dense.pack (L.drop 104) 4419 36 3 0 0 = vL30_104 :=
  Dense.suffix (start := 104) (count := 8) qL30_112 pL30_104

private noncomputable def vL30_96 : Nat :=
  sevenBlock! L 4419 36 3 0 96 8 vL30_104

private theorem pL30_96 :
    Dense.pack ((L.drop 96).take 8) 4419 36 3 0 vL30_104 = vL30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_96 : Dense.pack (L.drop 96) 4419 36 3 0 0 = vL30_96 :=
  Dense.suffix (start := 96) (count := 8) qL30_104 pL30_96

private noncomputable def vL30_88 : Nat :=
  sevenBlock! L 4419 36 3 0 88 8 vL30_96

private theorem pL30_88 :
    Dense.pack ((L.drop 88).take 8) 4419 36 3 0 vL30_96 = vL30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_88 : Dense.pack (L.drop 88) 4419 36 3 0 0 = vL30_88 :=
  Dense.suffix (start := 88) (count := 8) qL30_96 pL30_88

private noncomputable def vL30_80 : Nat :=
  sevenBlock! L 4419 36 3 0 80 8 vL30_88

private theorem pL30_80 :
    Dense.pack ((L.drop 80).take 8) 4419 36 3 0 vL30_88 = vL30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_80 : Dense.pack (L.drop 80) 4419 36 3 0 0 = vL30_80 :=
  Dense.suffix (start := 80) (count := 8) qL30_88 pL30_80

private noncomputable def vL30_72 : Nat :=
  sevenBlock! L 4419 36 3 0 72 8 vL30_80

private theorem pL30_72 :
    Dense.pack ((L.drop 72).take 8) 4419 36 3 0 vL30_80 = vL30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_72 : Dense.pack (L.drop 72) 4419 36 3 0 0 = vL30_72 :=
  Dense.suffix (start := 72) (count := 8) qL30_80 pL30_72

private noncomputable def vL30_64 : Nat :=
  sevenBlock! L 4419 36 3 0 64 8 vL30_72

private theorem pL30_64 :
    Dense.pack ((L.drop 64).take 8) 4419 36 3 0 vL30_72 = vL30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_64 : Dense.pack (L.drop 64) 4419 36 3 0 0 = vL30_64 :=
  Dense.suffix (start := 64) (count := 8) qL30_72 pL30_64

private noncomputable def vL30_56 : Nat :=
  sevenBlock! L 4419 36 3 0 56 8 vL30_64

private theorem pL30_56 :
    Dense.pack ((L.drop 56).take 8) 4419 36 3 0 vL30_64 = vL30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_56 : Dense.pack (L.drop 56) 4419 36 3 0 0 = vL30_56 :=
  Dense.suffix (start := 56) (count := 8) qL30_64 pL30_56

private noncomputable def vL30_48 : Nat :=
  sevenBlock! L 4419 36 3 0 48 8 vL30_56

private theorem pL30_48 :
    Dense.pack ((L.drop 48).take 8) 4419 36 3 0 vL30_56 = vL30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_48 : Dense.pack (L.drop 48) 4419 36 3 0 0 = vL30_48 :=
  Dense.suffix (start := 48) (count := 8) qL30_56 pL30_48

private noncomputable def vL30_40 : Nat :=
  sevenBlock! L 4419 36 3 0 40 8 vL30_48

private theorem pL30_40 :
    Dense.pack ((L.drop 40).take 8) 4419 36 3 0 vL30_48 = vL30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_40 : Dense.pack (L.drop 40) 4419 36 3 0 0 = vL30_40 :=
  Dense.suffix (start := 40) (count := 8) qL30_48 pL30_40

private noncomputable def vL30_32 : Nat :=
  sevenBlock! L 4419 36 3 0 32 8 vL30_40

private theorem pL30_32 :
    Dense.pack ((L.drop 32).take 8) 4419 36 3 0 vL30_40 = vL30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_32 : Dense.pack (L.drop 32) 4419 36 3 0 0 = vL30_32 :=
  Dense.suffix (start := 32) (count := 8) qL30_40 pL30_32

private noncomputable def vL30_24 : Nat :=
  sevenBlock! L 4419 36 3 0 24 8 vL30_32

private theorem pL30_24 :
    Dense.pack ((L.drop 24).take 8) 4419 36 3 0 vL30_32 = vL30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_24 : Dense.pack (L.drop 24) 4419 36 3 0 0 = vL30_24 :=
  Dense.suffix (start := 24) (count := 8) qL30_32 pL30_24

private noncomputable def vL30_16 : Nat :=
  sevenBlock! L 4419 36 3 0 16 8 vL30_24

private theorem pL30_16 :
    Dense.pack ((L.drop 16).take 8) 4419 36 3 0 vL30_24 = vL30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_16 : Dense.pack (L.drop 16) 4419 36 3 0 0 = vL30_16 :=
  Dense.suffix (start := 16) (count := 8) qL30_24 pL30_16

private noncomputable def vL30_8 : Nat :=
  sevenBlock! L 4419 36 3 0 8 8 vL30_16

private theorem pL30_8 :
    Dense.pack ((L.drop 8).take 8) 4419 36 3 0 vL30_16 = vL30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_8 : Dense.pack (L.drop 8) 4419 36 3 0 0 = vL30_8 :=
  Dense.suffix (start := 8) (count := 8) qL30_16 pL30_8

private noncomputable def result30 : Nat :=
  sevenBlock! L 4419 36 3 0 0 8 vL30_8

private theorem pL30_0 :
    Dense.pack (L.take 8) 4419 36 3 0 vL30_8 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL30_0 : Dense.pack L 4419 36 3 0 0 = result30 :=
  Dense.first (count := 8) qL30_8 pL30_0

private noncomputable def vR30_136 : Nat :=
  sevenBlock! R 4419 36 3 0 136 7 0

private theorem qR30_136 : Dense.pack (R.drop 136) 4419 36 3 0 0 = vR30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR30_128 : Nat :=
  sevenBlock! R 4419 36 3 0 128 8 vR30_136

private theorem pR30_128 :
    Dense.pack ((R.drop 128).take 8) 4419 36 3 0 vR30_136 = vR30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_128 : Dense.pack (R.drop 128) 4419 36 3 0 0 = vR30_128 :=
  Dense.suffix (start := 128) (count := 8) qR30_136 pR30_128

private noncomputable def vR30_120 : Nat :=
  sevenBlock! R 4419 36 3 0 120 8 vR30_128

private theorem pR30_120 :
    Dense.pack ((R.drop 120).take 8) 4419 36 3 0 vR30_128 = vR30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_120 : Dense.pack (R.drop 120) 4419 36 3 0 0 = vR30_120 :=
  Dense.suffix (start := 120) (count := 8) qR30_128 pR30_120

private noncomputable def vR30_112 : Nat :=
  sevenBlock! R 4419 36 3 0 112 8 vR30_120

private theorem pR30_112 :
    Dense.pack ((R.drop 112).take 8) 4419 36 3 0 vR30_120 = vR30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_112 : Dense.pack (R.drop 112) 4419 36 3 0 0 = vR30_112 :=
  Dense.suffix (start := 112) (count := 8) qR30_120 pR30_112

private noncomputable def vR30_104 : Nat :=
  sevenBlock! R 4419 36 3 0 104 8 vR30_112

private theorem pR30_104 :
    Dense.pack ((R.drop 104).take 8) 4419 36 3 0 vR30_112 = vR30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_104 : Dense.pack (R.drop 104) 4419 36 3 0 0 = vR30_104 :=
  Dense.suffix (start := 104) (count := 8) qR30_112 pR30_104

private noncomputable def vR30_96 : Nat :=
  sevenBlock! R 4419 36 3 0 96 8 vR30_104

private theorem pR30_96 :
    Dense.pack ((R.drop 96).take 8) 4419 36 3 0 vR30_104 = vR30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_96 : Dense.pack (R.drop 96) 4419 36 3 0 0 = vR30_96 :=
  Dense.suffix (start := 96) (count := 8) qR30_104 pR30_96

private noncomputable def vR30_88 : Nat :=
  sevenBlock! R 4419 36 3 0 88 8 vR30_96

private theorem pR30_88 :
    Dense.pack ((R.drop 88).take 8) 4419 36 3 0 vR30_96 = vR30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_88 : Dense.pack (R.drop 88) 4419 36 3 0 0 = vR30_88 :=
  Dense.suffix (start := 88) (count := 8) qR30_96 pR30_88

private noncomputable def vR30_80 : Nat :=
  sevenBlock! R 4419 36 3 0 80 8 vR30_88

private theorem pR30_80 :
    Dense.pack ((R.drop 80).take 8) 4419 36 3 0 vR30_88 = vR30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_80 : Dense.pack (R.drop 80) 4419 36 3 0 0 = vR30_80 :=
  Dense.suffix (start := 80) (count := 8) qR30_88 pR30_80

private noncomputable def vR30_72 : Nat :=
  sevenBlock! R 4419 36 3 0 72 8 vR30_80

private theorem pR30_72 :
    Dense.pack ((R.drop 72).take 8) 4419 36 3 0 vR30_80 = vR30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_72 : Dense.pack (R.drop 72) 4419 36 3 0 0 = vR30_72 :=
  Dense.suffix (start := 72) (count := 8) qR30_80 pR30_72

private noncomputable def vR30_64 : Nat :=
  sevenBlock! R 4419 36 3 0 64 8 vR30_72

private theorem pR30_64 :
    Dense.pack ((R.drop 64).take 8) 4419 36 3 0 vR30_72 = vR30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_64 : Dense.pack (R.drop 64) 4419 36 3 0 0 = vR30_64 :=
  Dense.suffix (start := 64) (count := 8) qR30_72 pR30_64

private noncomputable def vR30_56 : Nat :=
  sevenBlock! R 4419 36 3 0 56 8 vR30_64

private theorem pR30_56 :
    Dense.pack ((R.drop 56).take 8) 4419 36 3 0 vR30_64 = vR30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_56 : Dense.pack (R.drop 56) 4419 36 3 0 0 = vR30_56 :=
  Dense.suffix (start := 56) (count := 8) qR30_64 pR30_56

private noncomputable def vR30_48 : Nat :=
  sevenBlock! R 4419 36 3 0 48 8 vR30_56

private theorem pR30_48 :
    Dense.pack ((R.drop 48).take 8) 4419 36 3 0 vR30_56 = vR30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_48 : Dense.pack (R.drop 48) 4419 36 3 0 0 = vR30_48 :=
  Dense.suffix (start := 48) (count := 8) qR30_56 pR30_48

private noncomputable def vR30_40 : Nat :=
  sevenBlock! R 4419 36 3 0 40 8 vR30_48

private theorem pR30_40 :
    Dense.pack ((R.drop 40).take 8) 4419 36 3 0 vR30_48 = vR30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_40 : Dense.pack (R.drop 40) 4419 36 3 0 0 = vR30_40 :=
  Dense.suffix (start := 40) (count := 8) qR30_48 pR30_40

private noncomputable def vR30_32 : Nat :=
  sevenBlock! R 4419 36 3 0 32 8 vR30_40

private theorem pR30_32 :
    Dense.pack ((R.drop 32).take 8) 4419 36 3 0 vR30_40 = vR30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_32 : Dense.pack (R.drop 32) 4419 36 3 0 0 = vR30_32 :=
  Dense.suffix (start := 32) (count := 8) qR30_40 pR30_32

private noncomputable def vR30_24 : Nat :=
  sevenBlock! R 4419 36 3 0 24 8 vR30_32

private theorem pR30_24 :
    Dense.pack ((R.drop 24).take 8) 4419 36 3 0 vR30_32 = vR30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_24 : Dense.pack (R.drop 24) 4419 36 3 0 0 = vR30_24 :=
  Dense.suffix (start := 24) (count := 8) qR30_32 pR30_24

private noncomputable def vR30_16 : Nat :=
  sevenBlock! R 4419 36 3 0 16 8 vR30_24

private theorem pR30_16 :
    Dense.pack ((R.drop 16).take 8) 4419 36 3 0 vR30_24 = vR30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_16 : Dense.pack (R.drop 16) 4419 36 3 0 0 = vR30_16 :=
  Dense.suffix (start := 16) (count := 8) qR30_24 pR30_16

private noncomputable def vR30_8 : Nat :=
  sevenBlock! R 4419 36 3 0 8 8 vR30_16

private theorem pR30_8 :
    Dense.pack ((R.drop 8).take 8) 4419 36 3 0 vR30_16 = vR30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_8 : Dense.pack (R.drop 8) 4419 36 3 0 0 = vR30_8 :=
  Dense.suffix (start := 8) (count := 8) qR30_16 pR30_8

private theorem pR30_0 :
    Dense.pack (R.take 8) 4419 36 3 0 vR30_8 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR30_0 : Dense.pack R 4419 36 3 0 0 = result30 :=
  Dense.first (count := 8) qR30_8 pR30_0

private theorem check30 : Dense.widePack L 4419 36 3 0 0 = Dense.widePack R 4419 36 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL30_0,qR30_0]

private noncomputable def vL31_136 : Nat :=
  sevenBlock! L 4419 26 3 1 136 7 0

private theorem qL31_136 : Dense.pack (L.drop 136) 4419 26 3 1 0 = vL31_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL31_128 : Nat :=
  sevenBlock! L 4419 26 3 1 128 8 vL31_136

private theorem pL31_128 :
    Dense.pack ((L.drop 128).take 8) 4419 26 3 1 vL31_136 = vL31_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_128 : Dense.pack (L.drop 128) 4419 26 3 1 0 = vL31_128 :=
  Dense.suffix (start := 128) (count := 8) qL31_136 pL31_128

private noncomputable def vL31_120 : Nat :=
  sevenBlock! L 4419 26 3 1 120 8 vL31_128

private theorem pL31_120 :
    Dense.pack ((L.drop 120).take 8) 4419 26 3 1 vL31_128 = vL31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_120 : Dense.pack (L.drop 120) 4419 26 3 1 0 = vL31_120 :=
  Dense.suffix (start := 120) (count := 8) qL31_128 pL31_120

private noncomputable def vL31_112 : Nat :=
  sevenBlock! L 4419 26 3 1 112 8 vL31_120

private theorem pL31_112 :
    Dense.pack ((L.drop 112).take 8) 4419 26 3 1 vL31_120 = vL31_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_112 : Dense.pack (L.drop 112) 4419 26 3 1 0 = vL31_112 :=
  Dense.suffix (start := 112) (count := 8) qL31_120 pL31_112

private noncomputable def vL31_104 : Nat :=
  sevenBlock! L 4419 26 3 1 104 8 vL31_112

private theorem pL31_104 :
    Dense.pack ((L.drop 104).take 8) 4419 26 3 1 vL31_112 = vL31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_104 : Dense.pack (L.drop 104) 4419 26 3 1 0 = vL31_104 :=
  Dense.suffix (start := 104) (count := 8) qL31_112 pL31_104

private noncomputable def vL31_96 : Nat :=
  sevenBlock! L 4419 26 3 1 96 8 vL31_104

private theorem pL31_96 :
    Dense.pack ((L.drop 96).take 8) 4419 26 3 1 vL31_104 = vL31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_96 : Dense.pack (L.drop 96) 4419 26 3 1 0 = vL31_96 :=
  Dense.suffix (start := 96) (count := 8) qL31_104 pL31_96

private noncomputable def vL31_88 : Nat :=
  sevenBlock! L 4419 26 3 1 88 8 vL31_96

private theorem pL31_88 :
    Dense.pack ((L.drop 88).take 8) 4419 26 3 1 vL31_96 = vL31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_88 : Dense.pack (L.drop 88) 4419 26 3 1 0 = vL31_88 :=
  Dense.suffix (start := 88) (count := 8) qL31_96 pL31_88

private noncomputable def vL31_80 : Nat :=
  sevenBlock! L 4419 26 3 1 80 8 vL31_88

private theorem pL31_80 :
    Dense.pack ((L.drop 80).take 8) 4419 26 3 1 vL31_88 = vL31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_80 : Dense.pack (L.drop 80) 4419 26 3 1 0 = vL31_80 :=
  Dense.suffix (start := 80) (count := 8) qL31_88 pL31_80

private noncomputable def vL31_72 : Nat :=
  sevenBlock! L 4419 26 3 1 72 8 vL31_80

private theorem pL31_72 :
    Dense.pack ((L.drop 72).take 8) 4419 26 3 1 vL31_80 = vL31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_72 : Dense.pack (L.drop 72) 4419 26 3 1 0 = vL31_72 :=
  Dense.suffix (start := 72) (count := 8) qL31_80 pL31_72

private noncomputable def vL31_64 : Nat :=
  sevenBlock! L 4419 26 3 1 64 8 vL31_72

private theorem pL31_64 :
    Dense.pack ((L.drop 64).take 8) 4419 26 3 1 vL31_72 = vL31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_64 : Dense.pack (L.drop 64) 4419 26 3 1 0 = vL31_64 :=
  Dense.suffix (start := 64) (count := 8) qL31_72 pL31_64

private noncomputable def vL31_56 : Nat :=
  sevenBlock! L 4419 26 3 1 56 8 vL31_64

private theorem pL31_56 :
    Dense.pack ((L.drop 56).take 8) 4419 26 3 1 vL31_64 = vL31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_56 : Dense.pack (L.drop 56) 4419 26 3 1 0 = vL31_56 :=
  Dense.suffix (start := 56) (count := 8) qL31_64 pL31_56

private noncomputable def vL31_48 : Nat :=
  sevenBlock! L 4419 26 3 1 48 8 vL31_56

private theorem pL31_48 :
    Dense.pack ((L.drop 48).take 8) 4419 26 3 1 vL31_56 = vL31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_48 : Dense.pack (L.drop 48) 4419 26 3 1 0 = vL31_48 :=
  Dense.suffix (start := 48) (count := 8) qL31_56 pL31_48

private noncomputable def vL31_40 : Nat :=
  sevenBlock! L 4419 26 3 1 40 8 vL31_48

private theorem pL31_40 :
    Dense.pack ((L.drop 40).take 8) 4419 26 3 1 vL31_48 = vL31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_40 : Dense.pack (L.drop 40) 4419 26 3 1 0 = vL31_40 :=
  Dense.suffix (start := 40) (count := 8) qL31_48 pL31_40

private noncomputable def vL31_32 : Nat :=
  sevenBlock! L 4419 26 3 1 32 8 vL31_40

private theorem pL31_32 :
    Dense.pack ((L.drop 32).take 8) 4419 26 3 1 vL31_40 = vL31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_32 : Dense.pack (L.drop 32) 4419 26 3 1 0 = vL31_32 :=
  Dense.suffix (start := 32) (count := 8) qL31_40 pL31_32

private noncomputable def vL31_24 : Nat :=
  sevenBlock! L 4419 26 3 1 24 8 vL31_32

private theorem pL31_24 :
    Dense.pack ((L.drop 24).take 8) 4419 26 3 1 vL31_32 = vL31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_24 : Dense.pack (L.drop 24) 4419 26 3 1 0 = vL31_24 :=
  Dense.suffix (start := 24) (count := 8) qL31_32 pL31_24

private noncomputable def vL31_16 : Nat :=
  sevenBlock! L 4419 26 3 1 16 8 vL31_24

private theorem pL31_16 :
    Dense.pack ((L.drop 16).take 8) 4419 26 3 1 vL31_24 = vL31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_16 : Dense.pack (L.drop 16) 4419 26 3 1 0 = vL31_16 :=
  Dense.suffix (start := 16) (count := 8) qL31_24 pL31_16

private noncomputable def vL31_8 : Nat :=
  sevenBlock! L 4419 26 3 1 8 8 vL31_16

private theorem pL31_8 :
    Dense.pack ((L.drop 8).take 8) 4419 26 3 1 vL31_16 = vL31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_8 : Dense.pack (L.drop 8) 4419 26 3 1 0 = vL31_8 :=
  Dense.suffix (start := 8) (count := 8) qL31_16 pL31_8

private noncomputable def result31 : Nat :=
  sevenBlock! L 4419 26 3 1 0 8 vL31_8

private theorem pL31_0 :
    Dense.pack (L.take 8) 4419 26 3 1 vL31_8 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL31_0 : Dense.pack L 4419 26 3 1 0 = result31 :=
  Dense.first (count := 8) qL31_8 pL31_0

private noncomputable def vR31_136 : Nat :=
  sevenBlock! R 4419 26 3 1 136 7 0

private theorem qR31_136 : Dense.pack (R.drop 136) 4419 26 3 1 0 = vR31_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR31_128 : Nat :=
  sevenBlock! R 4419 26 3 1 128 8 vR31_136

private theorem pR31_128 :
    Dense.pack ((R.drop 128).take 8) 4419 26 3 1 vR31_136 = vR31_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_128 : Dense.pack (R.drop 128) 4419 26 3 1 0 = vR31_128 :=
  Dense.suffix (start := 128) (count := 8) qR31_136 pR31_128

private noncomputable def vR31_120 : Nat :=
  sevenBlock! R 4419 26 3 1 120 8 vR31_128

private theorem pR31_120 :
    Dense.pack ((R.drop 120).take 8) 4419 26 3 1 vR31_128 = vR31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_120 : Dense.pack (R.drop 120) 4419 26 3 1 0 = vR31_120 :=
  Dense.suffix (start := 120) (count := 8) qR31_128 pR31_120

private noncomputable def vR31_112 : Nat :=
  sevenBlock! R 4419 26 3 1 112 8 vR31_120

private theorem pR31_112 :
    Dense.pack ((R.drop 112).take 8) 4419 26 3 1 vR31_120 = vR31_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_112 : Dense.pack (R.drop 112) 4419 26 3 1 0 = vR31_112 :=
  Dense.suffix (start := 112) (count := 8) qR31_120 pR31_112

private noncomputable def vR31_104 : Nat :=
  sevenBlock! R 4419 26 3 1 104 8 vR31_112

private theorem pR31_104 :
    Dense.pack ((R.drop 104).take 8) 4419 26 3 1 vR31_112 = vR31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_104 : Dense.pack (R.drop 104) 4419 26 3 1 0 = vR31_104 :=
  Dense.suffix (start := 104) (count := 8) qR31_112 pR31_104

private noncomputable def vR31_96 : Nat :=
  sevenBlock! R 4419 26 3 1 96 8 vR31_104

private theorem pR31_96 :
    Dense.pack ((R.drop 96).take 8) 4419 26 3 1 vR31_104 = vR31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_96 : Dense.pack (R.drop 96) 4419 26 3 1 0 = vR31_96 :=
  Dense.suffix (start := 96) (count := 8) qR31_104 pR31_96

private noncomputable def vR31_88 : Nat :=
  sevenBlock! R 4419 26 3 1 88 8 vR31_96

private theorem pR31_88 :
    Dense.pack ((R.drop 88).take 8) 4419 26 3 1 vR31_96 = vR31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_88 : Dense.pack (R.drop 88) 4419 26 3 1 0 = vR31_88 :=
  Dense.suffix (start := 88) (count := 8) qR31_96 pR31_88

private noncomputable def vR31_80 : Nat :=
  sevenBlock! R 4419 26 3 1 80 8 vR31_88

private theorem pR31_80 :
    Dense.pack ((R.drop 80).take 8) 4419 26 3 1 vR31_88 = vR31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_80 : Dense.pack (R.drop 80) 4419 26 3 1 0 = vR31_80 :=
  Dense.suffix (start := 80) (count := 8) qR31_88 pR31_80

private noncomputable def vR31_72 : Nat :=
  sevenBlock! R 4419 26 3 1 72 8 vR31_80

private theorem pR31_72 :
    Dense.pack ((R.drop 72).take 8) 4419 26 3 1 vR31_80 = vR31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_72 : Dense.pack (R.drop 72) 4419 26 3 1 0 = vR31_72 :=
  Dense.suffix (start := 72) (count := 8) qR31_80 pR31_72

private noncomputable def vR31_64 : Nat :=
  sevenBlock! R 4419 26 3 1 64 8 vR31_72

private theorem pR31_64 :
    Dense.pack ((R.drop 64).take 8) 4419 26 3 1 vR31_72 = vR31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_64 : Dense.pack (R.drop 64) 4419 26 3 1 0 = vR31_64 :=
  Dense.suffix (start := 64) (count := 8) qR31_72 pR31_64

private noncomputable def vR31_56 : Nat :=
  sevenBlock! R 4419 26 3 1 56 8 vR31_64

private theorem pR31_56 :
    Dense.pack ((R.drop 56).take 8) 4419 26 3 1 vR31_64 = vR31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_56 : Dense.pack (R.drop 56) 4419 26 3 1 0 = vR31_56 :=
  Dense.suffix (start := 56) (count := 8) qR31_64 pR31_56

private noncomputable def vR31_48 : Nat :=
  sevenBlock! R 4419 26 3 1 48 8 vR31_56

private theorem pR31_48 :
    Dense.pack ((R.drop 48).take 8) 4419 26 3 1 vR31_56 = vR31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_48 : Dense.pack (R.drop 48) 4419 26 3 1 0 = vR31_48 :=
  Dense.suffix (start := 48) (count := 8) qR31_56 pR31_48

private noncomputable def vR31_40 : Nat :=
  sevenBlock! R 4419 26 3 1 40 8 vR31_48

private theorem pR31_40 :
    Dense.pack ((R.drop 40).take 8) 4419 26 3 1 vR31_48 = vR31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_40 : Dense.pack (R.drop 40) 4419 26 3 1 0 = vR31_40 :=
  Dense.suffix (start := 40) (count := 8) qR31_48 pR31_40

private noncomputable def vR31_32 : Nat :=
  sevenBlock! R 4419 26 3 1 32 8 vR31_40

private theorem pR31_32 :
    Dense.pack ((R.drop 32).take 8) 4419 26 3 1 vR31_40 = vR31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_32 : Dense.pack (R.drop 32) 4419 26 3 1 0 = vR31_32 :=
  Dense.suffix (start := 32) (count := 8) qR31_40 pR31_32

private noncomputable def vR31_24 : Nat :=
  sevenBlock! R 4419 26 3 1 24 8 vR31_32

private theorem pR31_24 :
    Dense.pack ((R.drop 24).take 8) 4419 26 3 1 vR31_32 = vR31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_24 : Dense.pack (R.drop 24) 4419 26 3 1 0 = vR31_24 :=
  Dense.suffix (start := 24) (count := 8) qR31_32 pR31_24

private noncomputable def vR31_16 : Nat :=
  sevenBlock! R 4419 26 3 1 16 8 vR31_24

private theorem pR31_16 :
    Dense.pack ((R.drop 16).take 8) 4419 26 3 1 vR31_24 = vR31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_16 : Dense.pack (R.drop 16) 4419 26 3 1 0 = vR31_16 :=
  Dense.suffix (start := 16) (count := 8) qR31_24 pR31_16

private noncomputable def vR31_8 : Nat :=
  sevenBlock! R 4419 26 3 1 8 8 vR31_16

private theorem pR31_8 :
    Dense.pack ((R.drop 8).take 8) 4419 26 3 1 vR31_16 = vR31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_8 : Dense.pack (R.drop 8) 4419 26 3 1 0 = vR31_8 :=
  Dense.suffix (start := 8) (count := 8) qR31_16 pR31_8

private theorem pR31_0 :
    Dense.pack (R.take 8) 4419 26 3 1 vR31_8 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR31_0 : Dense.pack R 4419 26 3 1 0 = result31 :=
  Dense.first (count := 8) qR31_8 pR31_0

private theorem check31 : Dense.widePack L 4419 26 3 1 0 = Dense.widePack R 4419 26 3 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL31_0,qR31_0]

private noncomputable def vL32_136 : Nat :=
  sevenBlock! L 4419 27 3 2 136 7 0

private theorem qL32_136 : Dense.pack (L.drop 136) 4419 27 3 2 0 = vL32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL32_128 : Nat :=
  sevenBlock! L 4419 27 3 2 128 8 vL32_136

private theorem pL32_128 :
    Dense.pack ((L.drop 128).take 8) 4419 27 3 2 vL32_136 = vL32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_128 : Dense.pack (L.drop 128) 4419 27 3 2 0 = vL32_128 :=
  Dense.suffix (start := 128) (count := 8) qL32_136 pL32_128

private noncomputable def vL32_120 : Nat :=
  sevenBlock! L 4419 27 3 2 120 8 vL32_128

private theorem pL32_120 :
    Dense.pack ((L.drop 120).take 8) 4419 27 3 2 vL32_128 = vL32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_120 : Dense.pack (L.drop 120) 4419 27 3 2 0 = vL32_120 :=
  Dense.suffix (start := 120) (count := 8) qL32_128 pL32_120

private noncomputable def vL32_112 : Nat :=
  sevenBlock! L 4419 27 3 2 112 8 vL32_120

private theorem pL32_112 :
    Dense.pack ((L.drop 112).take 8) 4419 27 3 2 vL32_120 = vL32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_112 : Dense.pack (L.drop 112) 4419 27 3 2 0 = vL32_112 :=
  Dense.suffix (start := 112) (count := 8) qL32_120 pL32_112

private noncomputable def vL32_104 : Nat :=
  sevenBlock! L 4419 27 3 2 104 8 vL32_112

private theorem pL32_104 :
    Dense.pack ((L.drop 104).take 8) 4419 27 3 2 vL32_112 = vL32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_104 : Dense.pack (L.drop 104) 4419 27 3 2 0 = vL32_104 :=
  Dense.suffix (start := 104) (count := 8) qL32_112 pL32_104

private noncomputable def vL32_96 : Nat :=
  sevenBlock! L 4419 27 3 2 96 8 vL32_104

private theorem pL32_96 :
    Dense.pack ((L.drop 96).take 8) 4419 27 3 2 vL32_104 = vL32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_96 : Dense.pack (L.drop 96) 4419 27 3 2 0 = vL32_96 :=
  Dense.suffix (start := 96) (count := 8) qL32_104 pL32_96

private noncomputable def vL32_88 : Nat :=
  sevenBlock! L 4419 27 3 2 88 8 vL32_96

private theorem pL32_88 :
    Dense.pack ((L.drop 88).take 8) 4419 27 3 2 vL32_96 = vL32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_88 : Dense.pack (L.drop 88) 4419 27 3 2 0 = vL32_88 :=
  Dense.suffix (start := 88) (count := 8) qL32_96 pL32_88

private noncomputable def vL32_80 : Nat :=
  sevenBlock! L 4419 27 3 2 80 8 vL32_88

private theorem pL32_80 :
    Dense.pack ((L.drop 80).take 8) 4419 27 3 2 vL32_88 = vL32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_80 : Dense.pack (L.drop 80) 4419 27 3 2 0 = vL32_80 :=
  Dense.suffix (start := 80) (count := 8) qL32_88 pL32_80

private noncomputable def vL32_72 : Nat :=
  sevenBlock! L 4419 27 3 2 72 8 vL32_80

private theorem pL32_72 :
    Dense.pack ((L.drop 72).take 8) 4419 27 3 2 vL32_80 = vL32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_72 : Dense.pack (L.drop 72) 4419 27 3 2 0 = vL32_72 :=
  Dense.suffix (start := 72) (count := 8) qL32_80 pL32_72

private noncomputable def vL32_64 : Nat :=
  sevenBlock! L 4419 27 3 2 64 8 vL32_72

private theorem pL32_64 :
    Dense.pack ((L.drop 64).take 8) 4419 27 3 2 vL32_72 = vL32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_64 : Dense.pack (L.drop 64) 4419 27 3 2 0 = vL32_64 :=
  Dense.suffix (start := 64) (count := 8) qL32_72 pL32_64

private noncomputable def vL32_56 : Nat :=
  sevenBlock! L 4419 27 3 2 56 8 vL32_64

private theorem pL32_56 :
    Dense.pack ((L.drop 56).take 8) 4419 27 3 2 vL32_64 = vL32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_56 : Dense.pack (L.drop 56) 4419 27 3 2 0 = vL32_56 :=
  Dense.suffix (start := 56) (count := 8) qL32_64 pL32_56

private noncomputable def vL32_48 : Nat :=
  sevenBlock! L 4419 27 3 2 48 8 vL32_56

private theorem pL32_48 :
    Dense.pack ((L.drop 48).take 8) 4419 27 3 2 vL32_56 = vL32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_48 : Dense.pack (L.drop 48) 4419 27 3 2 0 = vL32_48 :=
  Dense.suffix (start := 48) (count := 8) qL32_56 pL32_48

private noncomputable def vL32_40 : Nat :=
  sevenBlock! L 4419 27 3 2 40 8 vL32_48

private theorem pL32_40 :
    Dense.pack ((L.drop 40).take 8) 4419 27 3 2 vL32_48 = vL32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_40 : Dense.pack (L.drop 40) 4419 27 3 2 0 = vL32_40 :=
  Dense.suffix (start := 40) (count := 8) qL32_48 pL32_40

private noncomputable def vL32_32 : Nat :=
  sevenBlock! L 4419 27 3 2 32 8 vL32_40

private theorem pL32_32 :
    Dense.pack ((L.drop 32).take 8) 4419 27 3 2 vL32_40 = vL32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_32 : Dense.pack (L.drop 32) 4419 27 3 2 0 = vL32_32 :=
  Dense.suffix (start := 32) (count := 8) qL32_40 pL32_32

private noncomputable def vL32_24 : Nat :=
  sevenBlock! L 4419 27 3 2 24 8 vL32_32

private theorem pL32_24 :
    Dense.pack ((L.drop 24).take 8) 4419 27 3 2 vL32_32 = vL32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_24 : Dense.pack (L.drop 24) 4419 27 3 2 0 = vL32_24 :=
  Dense.suffix (start := 24) (count := 8) qL32_32 pL32_24

private noncomputable def vL32_16 : Nat :=
  sevenBlock! L 4419 27 3 2 16 8 vL32_24

private theorem pL32_16 :
    Dense.pack ((L.drop 16).take 8) 4419 27 3 2 vL32_24 = vL32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_16 : Dense.pack (L.drop 16) 4419 27 3 2 0 = vL32_16 :=
  Dense.suffix (start := 16) (count := 8) qL32_24 pL32_16

private noncomputable def vL32_8 : Nat :=
  sevenBlock! L 4419 27 3 2 8 8 vL32_16

private theorem pL32_8 :
    Dense.pack ((L.drop 8).take 8) 4419 27 3 2 vL32_16 = vL32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_8 : Dense.pack (L.drop 8) 4419 27 3 2 0 = vL32_8 :=
  Dense.suffix (start := 8) (count := 8) qL32_16 pL32_8

private noncomputable def result32 : Nat :=
  sevenBlock! L 4419 27 3 2 0 8 vL32_8

private theorem pL32_0 :
    Dense.pack (L.take 8) 4419 27 3 2 vL32_8 = result32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL32_0 : Dense.pack L 4419 27 3 2 0 = result32 :=
  Dense.first (count := 8) qL32_8 pL32_0

private noncomputable def vR32_136 : Nat :=
  sevenBlock! R 4419 27 3 2 136 7 0

private theorem qR32_136 : Dense.pack (R.drop 136) 4419 27 3 2 0 = vR32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR32_128 : Nat :=
  sevenBlock! R 4419 27 3 2 128 8 vR32_136

private theorem pR32_128 :
    Dense.pack ((R.drop 128).take 8) 4419 27 3 2 vR32_136 = vR32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_128 : Dense.pack (R.drop 128) 4419 27 3 2 0 = vR32_128 :=
  Dense.suffix (start := 128) (count := 8) qR32_136 pR32_128

private noncomputable def vR32_120 : Nat :=
  sevenBlock! R 4419 27 3 2 120 8 vR32_128

private theorem pR32_120 :
    Dense.pack ((R.drop 120).take 8) 4419 27 3 2 vR32_128 = vR32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_120 : Dense.pack (R.drop 120) 4419 27 3 2 0 = vR32_120 :=
  Dense.suffix (start := 120) (count := 8) qR32_128 pR32_120

private noncomputable def vR32_112 : Nat :=
  sevenBlock! R 4419 27 3 2 112 8 vR32_120

private theorem pR32_112 :
    Dense.pack ((R.drop 112).take 8) 4419 27 3 2 vR32_120 = vR32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_112 : Dense.pack (R.drop 112) 4419 27 3 2 0 = vR32_112 :=
  Dense.suffix (start := 112) (count := 8) qR32_120 pR32_112

private noncomputable def vR32_104 : Nat :=
  sevenBlock! R 4419 27 3 2 104 8 vR32_112

private theorem pR32_104 :
    Dense.pack ((R.drop 104).take 8) 4419 27 3 2 vR32_112 = vR32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_104 : Dense.pack (R.drop 104) 4419 27 3 2 0 = vR32_104 :=
  Dense.suffix (start := 104) (count := 8) qR32_112 pR32_104

private noncomputable def vR32_96 : Nat :=
  sevenBlock! R 4419 27 3 2 96 8 vR32_104

private theorem pR32_96 :
    Dense.pack ((R.drop 96).take 8) 4419 27 3 2 vR32_104 = vR32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_96 : Dense.pack (R.drop 96) 4419 27 3 2 0 = vR32_96 :=
  Dense.suffix (start := 96) (count := 8) qR32_104 pR32_96

private noncomputable def vR32_88 : Nat :=
  sevenBlock! R 4419 27 3 2 88 8 vR32_96

private theorem pR32_88 :
    Dense.pack ((R.drop 88).take 8) 4419 27 3 2 vR32_96 = vR32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_88 : Dense.pack (R.drop 88) 4419 27 3 2 0 = vR32_88 :=
  Dense.suffix (start := 88) (count := 8) qR32_96 pR32_88

private noncomputable def vR32_80 : Nat :=
  sevenBlock! R 4419 27 3 2 80 8 vR32_88

private theorem pR32_80 :
    Dense.pack ((R.drop 80).take 8) 4419 27 3 2 vR32_88 = vR32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_80 : Dense.pack (R.drop 80) 4419 27 3 2 0 = vR32_80 :=
  Dense.suffix (start := 80) (count := 8) qR32_88 pR32_80

private noncomputable def vR32_72 : Nat :=
  sevenBlock! R 4419 27 3 2 72 8 vR32_80

private theorem pR32_72 :
    Dense.pack ((R.drop 72).take 8) 4419 27 3 2 vR32_80 = vR32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_72 : Dense.pack (R.drop 72) 4419 27 3 2 0 = vR32_72 :=
  Dense.suffix (start := 72) (count := 8) qR32_80 pR32_72

private noncomputable def vR32_64 : Nat :=
  sevenBlock! R 4419 27 3 2 64 8 vR32_72

private theorem pR32_64 :
    Dense.pack ((R.drop 64).take 8) 4419 27 3 2 vR32_72 = vR32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_64 : Dense.pack (R.drop 64) 4419 27 3 2 0 = vR32_64 :=
  Dense.suffix (start := 64) (count := 8) qR32_72 pR32_64

private noncomputable def vR32_56 : Nat :=
  sevenBlock! R 4419 27 3 2 56 8 vR32_64

private theorem pR32_56 :
    Dense.pack ((R.drop 56).take 8) 4419 27 3 2 vR32_64 = vR32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_56 : Dense.pack (R.drop 56) 4419 27 3 2 0 = vR32_56 :=
  Dense.suffix (start := 56) (count := 8) qR32_64 pR32_56

private noncomputable def vR32_48 : Nat :=
  sevenBlock! R 4419 27 3 2 48 8 vR32_56

private theorem pR32_48 :
    Dense.pack ((R.drop 48).take 8) 4419 27 3 2 vR32_56 = vR32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_48 : Dense.pack (R.drop 48) 4419 27 3 2 0 = vR32_48 :=
  Dense.suffix (start := 48) (count := 8) qR32_56 pR32_48

private noncomputable def vR32_40 : Nat :=
  sevenBlock! R 4419 27 3 2 40 8 vR32_48

private theorem pR32_40 :
    Dense.pack ((R.drop 40).take 8) 4419 27 3 2 vR32_48 = vR32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_40 : Dense.pack (R.drop 40) 4419 27 3 2 0 = vR32_40 :=
  Dense.suffix (start := 40) (count := 8) qR32_48 pR32_40

private noncomputable def vR32_32 : Nat :=
  sevenBlock! R 4419 27 3 2 32 8 vR32_40

private theorem pR32_32 :
    Dense.pack ((R.drop 32).take 8) 4419 27 3 2 vR32_40 = vR32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_32 : Dense.pack (R.drop 32) 4419 27 3 2 0 = vR32_32 :=
  Dense.suffix (start := 32) (count := 8) qR32_40 pR32_32

private noncomputable def vR32_24 : Nat :=
  sevenBlock! R 4419 27 3 2 24 8 vR32_32

private theorem pR32_24 :
    Dense.pack ((R.drop 24).take 8) 4419 27 3 2 vR32_32 = vR32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_24 : Dense.pack (R.drop 24) 4419 27 3 2 0 = vR32_24 :=
  Dense.suffix (start := 24) (count := 8) qR32_32 pR32_24

private noncomputable def vR32_16 : Nat :=
  sevenBlock! R 4419 27 3 2 16 8 vR32_24

private theorem pR32_16 :
    Dense.pack ((R.drop 16).take 8) 4419 27 3 2 vR32_24 = vR32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_16 : Dense.pack (R.drop 16) 4419 27 3 2 0 = vR32_16 :=
  Dense.suffix (start := 16) (count := 8) qR32_24 pR32_16

private noncomputable def vR32_8 : Nat :=
  sevenBlock! R 4419 27 3 2 8 8 vR32_16

private theorem pR32_8 :
    Dense.pack ((R.drop 8).take 8) 4419 27 3 2 vR32_16 = vR32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_8 : Dense.pack (R.drop 8) 4419 27 3 2 0 = vR32_8 :=
  Dense.suffix (start := 8) (count := 8) qR32_16 pR32_8

private theorem pR32_0 :
    Dense.pack (R.take 8) 4419 27 3 2 vR32_8 = result32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR32_0 : Dense.pack R 4419 27 3 2 0 = result32 :=
  Dense.first (count := 8) qR32_8 pR32_0

private theorem check32 : Dense.widePack L 4419 27 3 2 0 = Dense.widePack R 4419 27 3 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL32_0,qR32_0]

private noncomputable def vL33_132 : Nat :=
  sevenBlock! L 4419 15 3 3 132 11 0

private theorem qL33_132 : Dense.pack (L.drop 132) 4419 15 3 3 0 = vL33_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL33_120 : Nat :=
  sevenBlock! L 4419 15 3 3 120 12 vL33_132

private theorem pL33_120 :
    Dense.pack ((L.drop 120).take 12) 4419 15 3 3 vL33_132 = vL33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_120 : Dense.pack (L.drop 120) 4419 15 3 3 0 = vL33_120 :=
  Dense.suffix (start := 120) (count := 12) qL33_132 pL33_120

private noncomputable def vL33_108 : Nat :=
  sevenBlock! L 4419 15 3 3 108 12 vL33_120

private theorem pL33_108 :
    Dense.pack ((L.drop 108).take 12) 4419 15 3 3 vL33_120 = vL33_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_108 : Dense.pack (L.drop 108) 4419 15 3 3 0 = vL33_108 :=
  Dense.suffix (start := 108) (count := 12) qL33_120 pL33_108

private noncomputable def vL33_96 : Nat :=
  sevenBlock! L 4419 15 3 3 96 12 vL33_108

private theorem pL33_96 :
    Dense.pack ((L.drop 96).take 12) 4419 15 3 3 vL33_108 = vL33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_96 : Dense.pack (L.drop 96) 4419 15 3 3 0 = vL33_96 :=
  Dense.suffix (start := 96) (count := 12) qL33_108 pL33_96

private noncomputable def vL33_84 : Nat :=
  sevenBlock! L 4419 15 3 3 84 12 vL33_96

private theorem pL33_84 :
    Dense.pack ((L.drop 84).take 12) 4419 15 3 3 vL33_96 = vL33_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_84 : Dense.pack (L.drop 84) 4419 15 3 3 0 = vL33_84 :=
  Dense.suffix (start := 84) (count := 12) qL33_96 pL33_84

private noncomputable def vL33_72 : Nat :=
  sevenBlock! L 4419 15 3 3 72 12 vL33_84

private theorem pL33_72 :
    Dense.pack ((L.drop 72).take 12) 4419 15 3 3 vL33_84 = vL33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_72 : Dense.pack (L.drop 72) 4419 15 3 3 0 = vL33_72 :=
  Dense.suffix (start := 72) (count := 12) qL33_84 pL33_72

private noncomputable def vL33_60 : Nat :=
  sevenBlock! L 4419 15 3 3 60 12 vL33_72

private theorem pL33_60 :
    Dense.pack ((L.drop 60).take 12) 4419 15 3 3 vL33_72 = vL33_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_60 : Dense.pack (L.drop 60) 4419 15 3 3 0 = vL33_60 :=
  Dense.suffix (start := 60) (count := 12) qL33_72 pL33_60

private noncomputable def vL33_48 : Nat :=
  sevenBlock! L 4419 15 3 3 48 12 vL33_60

private theorem pL33_48 :
    Dense.pack ((L.drop 48).take 12) 4419 15 3 3 vL33_60 = vL33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_48 : Dense.pack (L.drop 48) 4419 15 3 3 0 = vL33_48 :=
  Dense.suffix (start := 48) (count := 12) qL33_60 pL33_48

private noncomputable def vL33_36 : Nat :=
  sevenBlock! L 4419 15 3 3 36 12 vL33_48

private theorem pL33_36 :
    Dense.pack ((L.drop 36).take 12) 4419 15 3 3 vL33_48 = vL33_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_36 : Dense.pack (L.drop 36) 4419 15 3 3 0 = vL33_36 :=
  Dense.suffix (start := 36) (count := 12) qL33_48 pL33_36

private noncomputable def vL33_24 : Nat :=
  sevenBlock! L 4419 15 3 3 24 12 vL33_36

private theorem pL33_24 :
    Dense.pack ((L.drop 24).take 12) 4419 15 3 3 vL33_36 = vL33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_24 : Dense.pack (L.drop 24) 4419 15 3 3 0 = vL33_24 :=
  Dense.suffix (start := 24) (count := 12) qL33_36 pL33_24

private noncomputable def vL33_12 : Nat :=
  sevenBlock! L 4419 15 3 3 12 12 vL33_24

private theorem pL33_12 :
    Dense.pack ((L.drop 12).take 12) 4419 15 3 3 vL33_24 = vL33_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_12 : Dense.pack (L.drop 12) 4419 15 3 3 0 = vL33_12 :=
  Dense.suffix (start := 12) (count := 12) qL33_24 pL33_12

private noncomputable def result33 : Nat :=
  sevenBlock! L 4419 15 3 3 0 12 vL33_12

private theorem pL33_0 :
    Dense.pack (L.take 12) 4419 15 3 3 vL33_12 = result33 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL33_0 : Dense.pack L 4419 15 3 3 0 = result33 :=
  Dense.first (count := 12) qL33_12 pL33_0

private noncomputable def vR33_132 : Nat :=
  sevenBlock! R 4419 15 3 3 132 11 0

private theorem qR33_132 : Dense.pack (R.drop 132) 4419 15 3 3 0 = vR33_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR33_120 : Nat :=
  sevenBlock! R 4419 15 3 3 120 12 vR33_132

private theorem pR33_120 :
    Dense.pack ((R.drop 120).take 12) 4419 15 3 3 vR33_132 = vR33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_120 : Dense.pack (R.drop 120) 4419 15 3 3 0 = vR33_120 :=
  Dense.suffix (start := 120) (count := 12) qR33_132 pR33_120

private noncomputable def vR33_108 : Nat :=
  sevenBlock! R 4419 15 3 3 108 12 vR33_120

private theorem pR33_108 :
    Dense.pack ((R.drop 108).take 12) 4419 15 3 3 vR33_120 = vR33_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_108 : Dense.pack (R.drop 108) 4419 15 3 3 0 = vR33_108 :=
  Dense.suffix (start := 108) (count := 12) qR33_120 pR33_108

private noncomputable def vR33_96 : Nat :=
  sevenBlock! R 4419 15 3 3 96 12 vR33_108

private theorem pR33_96 :
    Dense.pack ((R.drop 96).take 12) 4419 15 3 3 vR33_108 = vR33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_96 : Dense.pack (R.drop 96) 4419 15 3 3 0 = vR33_96 :=
  Dense.suffix (start := 96) (count := 12) qR33_108 pR33_96

private noncomputable def vR33_84 : Nat :=
  sevenBlock! R 4419 15 3 3 84 12 vR33_96

private theorem pR33_84 :
    Dense.pack ((R.drop 84).take 12) 4419 15 3 3 vR33_96 = vR33_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_84 : Dense.pack (R.drop 84) 4419 15 3 3 0 = vR33_84 :=
  Dense.suffix (start := 84) (count := 12) qR33_96 pR33_84

private noncomputable def vR33_72 : Nat :=
  sevenBlock! R 4419 15 3 3 72 12 vR33_84

private theorem pR33_72 :
    Dense.pack ((R.drop 72).take 12) 4419 15 3 3 vR33_84 = vR33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_72 : Dense.pack (R.drop 72) 4419 15 3 3 0 = vR33_72 :=
  Dense.suffix (start := 72) (count := 12) qR33_84 pR33_72

private noncomputable def vR33_60 : Nat :=
  sevenBlock! R 4419 15 3 3 60 12 vR33_72

private theorem pR33_60 :
    Dense.pack ((R.drop 60).take 12) 4419 15 3 3 vR33_72 = vR33_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_60 : Dense.pack (R.drop 60) 4419 15 3 3 0 = vR33_60 :=
  Dense.suffix (start := 60) (count := 12) qR33_72 pR33_60

private noncomputable def vR33_48 : Nat :=
  sevenBlock! R 4419 15 3 3 48 12 vR33_60

private theorem pR33_48 :
    Dense.pack ((R.drop 48).take 12) 4419 15 3 3 vR33_60 = vR33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_48 : Dense.pack (R.drop 48) 4419 15 3 3 0 = vR33_48 :=
  Dense.suffix (start := 48) (count := 12) qR33_60 pR33_48

private noncomputable def vR33_36 : Nat :=
  sevenBlock! R 4419 15 3 3 36 12 vR33_48

private theorem pR33_36 :
    Dense.pack ((R.drop 36).take 12) 4419 15 3 3 vR33_48 = vR33_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_36 : Dense.pack (R.drop 36) 4419 15 3 3 0 = vR33_36 :=
  Dense.suffix (start := 36) (count := 12) qR33_48 pR33_36

private noncomputable def vR33_24 : Nat :=
  sevenBlock! R 4419 15 3 3 24 12 vR33_36

private theorem pR33_24 :
    Dense.pack ((R.drop 24).take 12) 4419 15 3 3 vR33_36 = vR33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_24 : Dense.pack (R.drop 24) 4419 15 3 3 0 = vR33_24 :=
  Dense.suffix (start := 24) (count := 12) qR33_36 pR33_24

private noncomputable def vR33_12 : Nat :=
  sevenBlock! R 4419 15 3 3 12 12 vR33_24

private theorem pR33_12 :
    Dense.pack ((R.drop 12).take 12) 4419 15 3 3 vR33_24 = vR33_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_12 : Dense.pack (R.drop 12) 4419 15 3 3 0 = vR33_12 :=
  Dense.suffix (start := 12) (count := 12) qR33_24 pR33_12

private theorem pR33_0 :
    Dense.pack (R.take 12) 4419 15 3 3 vR33_12 = result33 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR33_0 : Dense.pack R 4419 15 3 3 0 = result33 :=
  Dense.first (count := 12) qR33_12 pR33_0

private theorem check33 : Dense.widePack L 4419 15 3 3 0 = Dense.widePack R 4419 15 3 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL33_0,qR33_0]

private noncomputable def vL34_136 : Nat :=
  sevenBlock! L 4419 37 3 4 136 7 0

private theorem qL34_136 : Dense.pack (L.drop 136) 4419 37 3 4 0 = vL34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL34_128 : Nat :=
  sevenBlock! L 4419 37 3 4 128 8 vL34_136

private theorem pL34_128 :
    Dense.pack ((L.drop 128).take 8) 4419 37 3 4 vL34_136 = vL34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_128 : Dense.pack (L.drop 128) 4419 37 3 4 0 = vL34_128 :=
  Dense.suffix (start := 128) (count := 8) qL34_136 pL34_128

private noncomputable def vL34_120 : Nat :=
  sevenBlock! L 4419 37 3 4 120 8 vL34_128

private theorem pL34_120 :
    Dense.pack ((L.drop 120).take 8) 4419 37 3 4 vL34_128 = vL34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_120 : Dense.pack (L.drop 120) 4419 37 3 4 0 = vL34_120 :=
  Dense.suffix (start := 120) (count := 8) qL34_128 pL34_120

private noncomputable def vL34_112 : Nat :=
  sevenBlock! L 4419 37 3 4 112 8 vL34_120

private theorem pL34_112 :
    Dense.pack ((L.drop 112).take 8) 4419 37 3 4 vL34_120 = vL34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_112 : Dense.pack (L.drop 112) 4419 37 3 4 0 = vL34_112 :=
  Dense.suffix (start := 112) (count := 8) qL34_120 pL34_112

private noncomputable def vL34_104 : Nat :=
  sevenBlock! L 4419 37 3 4 104 8 vL34_112

private theorem pL34_104 :
    Dense.pack ((L.drop 104).take 8) 4419 37 3 4 vL34_112 = vL34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_104 : Dense.pack (L.drop 104) 4419 37 3 4 0 = vL34_104 :=
  Dense.suffix (start := 104) (count := 8) qL34_112 pL34_104

private noncomputable def vL34_96 : Nat :=
  sevenBlock! L 4419 37 3 4 96 8 vL34_104

private theorem pL34_96 :
    Dense.pack ((L.drop 96).take 8) 4419 37 3 4 vL34_104 = vL34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_96 : Dense.pack (L.drop 96) 4419 37 3 4 0 = vL34_96 :=
  Dense.suffix (start := 96) (count := 8) qL34_104 pL34_96

private noncomputable def vL34_88 : Nat :=
  sevenBlock! L 4419 37 3 4 88 8 vL34_96

private theorem pL34_88 :
    Dense.pack ((L.drop 88).take 8) 4419 37 3 4 vL34_96 = vL34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_88 : Dense.pack (L.drop 88) 4419 37 3 4 0 = vL34_88 :=
  Dense.suffix (start := 88) (count := 8) qL34_96 pL34_88

private noncomputable def vL34_80 : Nat :=
  sevenBlock! L 4419 37 3 4 80 8 vL34_88

private theorem pL34_80 :
    Dense.pack ((L.drop 80).take 8) 4419 37 3 4 vL34_88 = vL34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_80 : Dense.pack (L.drop 80) 4419 37 3 4 0 = vL34_80 :=
  Dense.suffix (start := 80) (count := 8) qL34_88 pL34_80

private noncomputable def vL34_72 : Nat :=
  sevenBlock! L 4419 37 3 4 72 8 vL34_80

private theorem pL34_72 :
    Dense.pack ((L.drop 72).take 8) 4419 37 3 4 vL34_80 = vL34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_72 : Dense.pack (L.drop 72) 4419 37 3 4 0 = vL34_72 :=
  Dense.suffix (start := 72) (count := 8) qL34_80 pL34_72

private noncomputable def vL34_64 : Nat :=
  sevenBlock! L 4419 37 3 4 64 8 vL34_72

private theorem pL34_64 :
    Dense.pack ((L.drop 64).take 8) 4419 37 3 4 vL34_72 = vL34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_64 : Dense.pack (L.drop 64) 4419 37 3 4 0 = vL34_64 :=
  Dense.suffix (start := 64) (count := 8) qL34_72 pL34_64

private noncomputable def vL34_56 : Nat :=
  sevenBlock! L 4419 37 3 4 56 8 vL34_64

private theorem pL34_56 :
    Dense.pack ((L.drop 56).take 8) 4419 37 3 4 vL34_64 = vL34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_56 : Dense.pack (L.drop 56) 4419 37 3 4 0 = vL34_56 :=
  Dense.suffix (start := 56) (count := 8) qL34_64 pL34_56

private noncomputable def vL34_48 : Nat :=
  sevenBlock! L 4419 37 3 4 48 8 vL34_56

private theorem pL34_48 :
    Dense.pack ((L.drop 48).take 8) 4419 37 3 4 vL34_56 = vL34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_48 : Dense.pack (L.drop 48) 4419 37 3 4 0 = vL34_48 :=
  Dense.suffix (start := 48) (count := 8) qL34_56 pL34_48

private noncomputable def vL34_40 : Nat :=
  sevenBlock! L 4419 37 3 4 40 8 vL34_48

private theorem pL34_40 :
    Dense.pack ((L.drop 40).take 8) 4419 37 3 4 vL34_48 = vL34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_40 : Dense.pack (L.drop 40) 4419 37 3 4 0 = vL34_40 :=
  Dense.suffix (start := 40) (count := 8) qL34_48 pL34_40

private noncomputable def vL34_32 : Nat :=
  sevenBlock! L 4419 37 3 4 32 8 vL34_40

private theorem pL34_32 :
    Dense.pack ((L.drop 32).take 8) 4419 37 3 4 vL34_40 = vL34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_32 : Dense.pack (L.drop 32) 4419 37 3 4 0 = vL34_32 :=
  Dense.suffix (start := 32) (count := 8) qL34_40 pL34_32

private noncomputable def vL34_24 : Nat :=
  sevenBlock! L 4419 37 3 4 24 8 vL34_32

private theorem pL34_24 :
    Dense.pack ((L.drop 24).take 8) 4419 37 3 4 vL34_32 = vL34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_24 : Dense.pack (L.drop 24) 4419 37 3 4 0 = vL34_24 :=
  Dense.suffix (start := 24) (count := 8) qL34_32 pL34_24

private noncomputable def vL34_16 : Nat :=
  sevenBlock! L 4419 37 3 4 16 8 vL34_24

private theorem pL34_16 :
    Dense.pack ((L.drop 16).take 8) 4419 37 3 4 vL34_24 = vL34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_16 : Dense.pack (L.drop 16) 4419 37 3 4 0 = vL34_16 :=
  Dense.suffix (start := 16) (count := 8) qL34_24 pL34_16

private noncomputable def vL34_8 : Nat :=
  sevenBlock! L 4419 37 3 4 8 8 vL34_16

private theorem pL34_8 :
    Dense.pack ((L.drop 8).take 8) 4419 37 3 4 vL34_16 = vL34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_8 : Dense.pack (L.drop 8) 4419 37 3 4 0 = vL34_8 :=
  Dense.suffix (start := 8) (count := 8) qL34_16 pL34_8

private noncomputable def result34 : Nat :=
  sevenBlock! L 4419 37 3 4 0 8 vL34_8

private theorem pL34_0 :
    Dense.pack (L.take 8) 4419 37 3 4 vL34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL34_0 : Dense.pack L 4419 37 3 4 0 = result34 :=
  Dense.first (count := 8) qL34_8 pL34_0

private noncomputable def vR34_136 : Nat :=
  sevenBlock! R 4419 37 3 4 136 7 0

private theorem qR34_136 : Dense.pack (R.drop 136) 4419 37 3 4 0 = vR34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR34_128 : Nat :=
  sevenBlock! R 4419 37 3 4 128 8 vR34_136

private theorem pR34_128 :
    Dense.pack ((R.drop 128).take 8) 4419 37 3 4 vR34_136 = vR34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_128 : Dense.pack (R.drop 128) 4419 37 3 4 0 = vR34_128 :=
  Dense.suffix (start := 128) (count := 8) qR34_136 pR34_128

private noncomputable def vR34_120 : Nat :=
  sevenBlock! R 4419 37 3 4 120 8 vR34_128

private theorem pR34_120 :
    Dense.pack ((R.drop 120).take 8) 4419 37 3 4 vR34_128 = vR34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_120 : Dense.pack (R.drop 120) 4419 37 3 4 0 = vR34_120 :=
  Dense.suffix (start := 120) (count := 8) qR34_128 pR34_120

private noncomputable def vR34_112 : Nat :=
  sevenBlock! R 4419 37 3 4 112 8 vR34_120

private theorem pR34_112 :
    Dense.pack ((R.drop 112).take 8) 4419 37 3 4 vR34_120 = vR34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_112 : Dense.pack (R.drop 112) 4419 37 3 4 0 = vR34_112 :=
  Dense.suffix (start := 112) (count := 8) qR34_120 pR34_112

private noncomputable def vR34_104 : Nat :=
  sevenBlock! R 4419 37 3 4 104 8 vR34_112

private theorem pR34_104 :
    Dense.pack ((R.drop 104).take 8) 4419 37 3 4 vR34_112 = vR34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_104 : Dense.pack (R.drop 104) 4419 37 3 4 0 = vR34_104 :=
  Dense.suffix (start := 104) (count := 8) qR34_112 pR34_104

private noncomputable def vR34_96 : Nat :=
  sevenBlock! R 4419 37 3 4 96 8 vR34_104

private theorem pR34_96 :
    Dense.pack ((R.drop 96).take 8) 4419 37 3 4 vR34_104 = vR34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_96 : Dense.pack (R.drop 96) 4419 37 3 4 0 = vR34_96 :=
  Dense.suffix (start := 96) (count := 8) qR34_104 pR34_96

private noncomputable def vR34_88 : Nat :=
  sevenBlock! R 4419 37 3 4 88 8 vR34_96

private theorem pR34_88 :
    Dense.pack ((R.drop 88).take 8) 4419 37 3 4 vR34_96 = vR34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_88 : Dense.pack (R.drop 88) 4419 37 3 4 0 = vR34_88 :=
  Dense.suffix (start := 88) (count := 8) qR34_96 pR34_88

private noncomputable def vR34_80 : Nat :=
  sevenBlock! R 4419 37 3 4 80 8 vR34_88

private theorem pR34_80 :
    Dense.pack ((R.drop 80).take 8) 4419 37 3 4 vR34_88 = vR34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_80 : Dense.pack (R.drop 80) 4419 37 3 4 0 = vR34_80 :=
  Dense.suffix (start := 80) (count := 8) qR34_88 pR34_80

private noncomputable def vR34_72 : Nat :=
  sevenBlock! R 4419 37 3 4 72 8 vR34_80

private theorem pR34_72 :
    Dense.pack ((R.drop 72).take 8) 4419 37 3 4 vR34_80 = vR34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_72 : Dense.pack (R.drop 72) 4419 37 3 4 0 = vR34_72 :=
  Dense.suffix (start := 72) (count := 8) qR34_80 pR34_72

private noncomputable def vR34_64 : Nat :=
  sevenBlock! R 4419 37 3 4 64 8 vR34_72

private theorem pR34_64 :
    Dense.pack ((R.drop 64).take 8) 4419 37 3 4 vR34_72 = vR34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_64 : Dense.pack (R.drop 64) 4419 37 3 4 0 = vR34_64 :=
  Dense.suffix (start := 64) (count := 8) qR34_72 pR34_64

private noncomputable def vR34_56 : Nat :=
  sevenBlock! R 4419 37 3 4 56 8 vR34_64

private theorem pR34_56 :
    Dense.pack ((R.drop 56).take 8) 4419 37 3 4 vR34_64 = vR34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_56 : Dense.pack (R.drop 56) 4419 37 3 4 0 = vR34_56 :=
  Dense.suffix (start := 56) (count := 8) qR34_64 pR34_56

private noncomputable def vR34_48 : Nat :=
  sevenBlock! R 4419 37 3 4 48 8 vR34_56

private theorem pR34_48 :
    Dense.pack ((R.drop 48).take 8) 4419 37 3 4 vR34_56 = vR34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_48 : Dense.pack (R.drop 48) 4419 37 3 4 0 = vR34_48 :=
  Dense.suffix (start := 48) (count := 8) qR34_56 pR34_48

private noncomputable def vR34_40 : Nat :=
  sevenBlock! R 4419 37 3 4 40 8 vR34_48

private theorem pR34_40 :
    Dense.pack ((R.drop 40).take 8) 4419 37 3 4 vR34_48 = vR34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_40 : Dense.pack (R.drop 40) 4419 37 3 4 0 = vR34_40 :=
  Dense.suffix (start := 40) (count := 8) qR34_48 pR34_40

private noncomputable def vR34_32 : Nat :=
  sevenBlock! R 4419 37 3 4 32 8 vR34_40

private theorem pR34_32 :
    Dense.pack ((R.drop 32).take 8) 4419 37 3 4 vR34_40 = vR34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_32 : Dense.pack (R.drop 32) 4419 37 3 4 0 = vR34_32 :=
  Dense.suffix (start := 32) (count := 8) qR34_40 pR34_32

private noncomputable def vR34_24 : Nat :=
  sevenBlock! R 4419 37 3 4 24 8 vR34_32

private theorem pR34_24 :
    Dense.pack ((R.drop 24).take 8) 4419 37 3 4 vR34_32 = vR34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_24 : Dense.pack (R.drop 24) 4419 37 3 4 0 = vR34_24 :=
  Dense.suffix (start := 24) (count := 8) qR34_32 pR34_24

private noncomputable def vR34_16 : Nat :=
  sevenBlock! R 4419 37 3 4 16 8 vR34_24

private theorem pR34_16 :
    Dense.pack ((R.drop 16).take 8) 4419 37 3 4 vR34_24 = vR34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_16 : Dense.pack (R.drop 16) 4419 37 3 4 0 = vR34_16 :=
  Dense.suffix (start := 16) (count := 8) qR34_24 pR34_16

private noncomputable def vR34_8 : Nat :=
  sevenBlock! R 4419 37 3 4 8 8 vR34_16

private theorem pR34_8 :
    Dense.pack ((R.drop 8).take 8) 4419 37 3 4 vR34_16 = vR34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_8 : Dense.pack (R.drop 8) 4419 37 3 4 0 = vR34_8 :=
  Dense.suffix (start := 8) (count := 8) qR34_16 pR34_8

private theorem pR34_0 :
    Dense.pack (R.take 8) 4419 37 3 4 vR34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR34_0 : Dense.pack R 4419 37 3 4 0 = result34 :=
  Dense.first (count := 8) qR34_8 pR34_0

private theorem check34 : Dense.widePack L 4419 37 3 4 0 = Dense.widePack R 4419 37 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL34_0,qR34_0]

theorem rowA3 : Signed.testRow L R 4419 m axis 3 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 5 := ht
  interval_cases t
  · exact Or.inr check30
  · exact Or.inr check31
  · exact Or.inr check32
  · exact Or.inr check33
  · exact Or.inr check34

end Erdos699.Peaks.Eight.Ord6210.P142
