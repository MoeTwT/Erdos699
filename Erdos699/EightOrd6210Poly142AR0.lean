module

public import Erdos699.EightOrd6210Poly142AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 0 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.P142
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL00_132 : Nat :=
  sevenBlock! L 4419 20 0 0 132 11 0

private theorem qL00_132 : Dense.pack (L.drop 132) 4419 20 0 0 0 = vL00_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL00_120 : Nat :=
  sevenBlock! L 4419 20 0 0 120 12 vL00_132

private theorem pL00_120 :
    Dense.pack ((L.drop 120).take 12) 4419 20 0 0 vL00_132 = vL00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_120 : Dense.pack (L.drop 120) 4419 20 0 0 0 = vL00_120 :=
  Dense.suffix (start := 120) (count := 12) qL00_132 pL00_120

private noncomputable def vL00_108 : Nat :=
  sevenBlock! L 4419 20 0 0 108 12 vL00_120

private theorem pL00_108 :
    Dense.pack ((L.drop 108).take 12) 4419 20 0 0 vL00_120 = vL00_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_108 : Dense.pack (L.drop 108) 4419 20 0 0 0 = vL00_108 :=
  Dense.suffix (start := 108) (count := 12) qL00_120 pL00_108

private noncomputable def vL00_96 : Nat :=
  sevenBlock! L 4419 20 0 0 96 12 vL00_108

private theorem pL00_96 :
    Dense.pack ((L.drop 96).take 12) 4419 20 0 0 vL00_108 = vL00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_96 : Dense.pack (L.drop 96) 4419 20 0 0 0 = vL00_96 :=
  Dense.suffix (start := 96) (count := 12) qL00_108 pL00_96

private noncomputable def vL00_84 : Nat :=
  sevenBlock! L 4419 20 0 0 84 12 vL00_96

private theorem pL00_84 :
    Dense.pack ((L.drop 84).take 12) 4419 20 0 0 vL00_96 = vL00_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_84 : Dense.pack (L.drop 84) 4419 20 0 0 0 = vL00_84 :=
  Dense.suffix (start := 84) (count := 12) qL00_96 pL00_84

private noncomputable def vL00_72 : Nat :=
  sevenBlock! L 4419 20 0 0 72 12 vL00_84

private theorem pL00_72 :
    Dense.pack ((L.drop 72).take 12) 4419 20 0 0 vL00_84 = vL00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_72 : Dense.pack (L.drop 72) 4419 20 0 0 0 = vL00_72 :=
  Dense.suffix (start := 72) (count := 12) qL00_84 pL00_72

private noncomputable def vL00_60 : Nat :=
  sevenBlock! L 4419 20 0 0 60 12 vL00_72

private theorem pL00_60 :
    Dense.pack ((L.drop 60).take 12) 4419 20 0 0 vL00_72 = vL00_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_60 : Dense.pack (L.drop 60) 4419 20 0 0 0 = vL00_60 :=
  Dense.suffix (start := 60) (count := 12) qL00_72 pL00_60

private noncomputable def vL00_48 : Nat :=
  sevenBlock! L 4419 20 0 0 48 12 vL00_60

private theorem pL00_48 :
    Dense.pack ((L.drop 48).take 12) 4419 20 0 0 vL00_60 = vL00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_48 : Dense.pack (L.drop 48) 4419 20 0 0 0 = vL00_48 :=
  Dense.suffix (start := 48) (count := 12) qL00_60 pL00_48

private noncomputable def vL00_36 : Nat :=
  sevenBlock! L 4419 20 0 0 36 12 vL00_48

private theorem pL00_36 :
    Dense.pack ((L.drop 36).take 12) 4419 20 0 0 vL00_48 = vL00_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_36 : Dense.pack (L.drop 36) 4419 20 0 0 0 = vL00_36 :=
  Dense.suffix (start := 36) (count := 12) qL00_48 pL00_36

private noncomputable def vL00_24 : Nat :=
  sevenBlock! L 4419 20 0 0 24 12 vL00_36

private theorem pL00_24 :
    Dense.pack ((L.drop 24).take 12) 4419 20 0 0 vL00_36 = vL00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_24 : Dense.pack (L.drop 24) 4419 20 0 0 0 = vL00_24 :=
  Dense.suffix (start := 24) (count := 12) qL00_36 pL00_24

private noncomputable def vL00_12 : Nat :=
  sevenBlock! L 4419 20 0 0 12 12 vL00_24

private theorem pL00_12 :
    Dense.pack ((L.drop 12).take 12) 4419 20 0 0 vL00_24 = vL00_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_12 : Dense.pack (L.drop 12) 4419 20 0 0 0 = vL00_12 :=
  Dense.suffix (start := 12) (count := 12) qL00_24 pL00_12

private noncomputable def result00 : Nat :=
  sevenBlock! L 4419 20 0 0 0 12 vL00_12

private theorem pL00_0 :
    Dense.pack (L.take 12) 4419 20 0 0 vL00_12 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_0 : Dense.pack L 4419 20 0 0 0 = result00 :=
  Dense.first (count := 12) qL00_12 pL00_0

private noncomputable def vR00_132 : Nat :=
  sevenBlock! R 4419 20 0 0 132 11 0

private theorem qR00_132 : Dense.pack (R.drop 132) 4419 20 0 0 0 = vR00_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR00_120 : Nat :=
  sevenBlock! R 4419 20 0 0 120 12 vR00_132

private theorem pR00_120 :
    Dense.pack ((R.drop 120).take 12) 4419 20 0 0 vR00_132 = vR00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_120 : Dense.pack (R.drop 120) 4419 20 0 0 0 = vR00_120 :=
  Dense.suffix (start := 120) (count := 12) qR00_132 pR00_120

private noncomputable def vR00_108 : Nat :=
  sevenBlock! R 4419 20 0 0 108 12 vR00_120

private theorem pR00_108 :
    Dense.pack ((R.drop 108).take 12) 4419 20 0 0 vR00_120 = vR00_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_108 : Dense.pack (R.drop 108) 4419 20 0 0 0 = vR00_108 :=
  Dense.suffix (start := 108) (count := 12) qR00_120 pR00_108

private noncomputable def vR00_96 : Nat :=
  sevenBlock! R 4419 20 0 0 96 12 vR00_108

private theorem pR00_96 :
    Dense.pack ((R.drop 96).take 12) 4419 20 0 0 vR00_108 = vR00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_96 : Dense.pack (R.drop 96) 4419 20 0 0 0 = vR00_96 :=
  Dense.suffix (start := 96) (count := 12) qR00_108 pR00_96

private noncomputable def vR00_84 : Nat :=
  sevenBlock! R 4419 20 0 0 84 12 vR00_96

private theorem pR00_84 :
    Dense.pack ((R.drop 84).take 12) 4419 20 0 0 vR00_96 = vR00_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_84 : Dense.pack (R.drop 84) 4419 20 0 0 0 = vR00_84 :=
  Dense.suffix (start := 84) (count := 12) qR00_96 pR00_84

private noncomputable def vR00_72 : Nat :=
  sevenBlock! R 4419 20 0 0 72 12 vR00_84

private theorem pR00_72 :
    Dense.pack ((R.drop 72).take 12) 4419 20 0 0 vR00_84 = vR00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_72 : Dense.pack (R.drop 72) 4419 20 0 0 0 = vR00_72 :=
  Dense.suffix (start := 72) (count := 12) qR00_84 pR00_72

private noncomputable def vR00_60 : Nat :=
  sevenBlock! R 4419 20 0 0 60 12 vR00_72

private theorem pR00_60 :
    Dense.pack ((R.drop 60).take 12) 4419 20 0 0 vR00_72 = vR00_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_60 : Dense.pack (R.drop 60) 4419 20 0 0 0 = vR00_60 :=
  Dense.suffix (start := 60) (count := 12) qR00_72 pR00_60

private noncomputable def vR00_48 : Nat :=
  sevenBlock! R 4419 20 0 0 48 12 vR00_60

private theorem pR00_48 :
    Dense.pack ((R.drop 48).take 12) 4419 20 0 0 vR00_60 = vR00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_48 : Dense.pack (R.drop 48) 4419 20 0 0 0 = vR00_48 :=
  Dense.suffix (start := 48) (count := 12) qR00_60 pR00_48

private noncomputable def vR00_36 : Nat :=
  sevenBlock! R 4419 20 0 0 36 12 vR00_48

private theorem pR00_36 :
    Dense.pack ((R.drop 36).take 12) 4419 20 0 0 vR00_48 = vR00_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_36 : Dense.pack (R.drop 36) 4419 20 0 0 0 = vR00_36 :=
  Dense.suffix (start := 36) (count := 12) qR00_48 pR00_36

private noncomputable def vR00_24 : Nat :=
  sevenBlock! R 4419 20 0 0 24 12 vR00_36

private theorem pR00_24 :
    Dense.pack ((R.drop 24).take 12) 4419 20 0 0 vR00_36 = vR00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_24 : Dense.pack (R.drop 24) 4419 20 0 0 0 = vR00_24 :=
  Dense.suffix (start := 24) (count := 12) qR00_36 pR00_24

private noncomputable def vR00_12 : Nat :=
  sevenBlock! R 4419 20 0 0 12 12 vR00_24

private theorem pR00_12 :
    Dense.pack ((R.drop 12).take 12) 4419 20 0 0 vR00_24 = vR00_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_12 : Dense.pack (R.drop 12) 4419 20 0 0 0 = vR00_12 :=
  Dense.suffix (start := 12) (count := 12) qR00_24 pR00_12

private theorem pR00_0 :
    Dense.pack (R.take 12) 4419 20 0 0 vR00_12 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_0 : Dense.pack R 4419 20 0 0 0 = result00 :=
  Dense.first (count := 12) qR00_12 pR00_0

private theorem check00 : Dense.widePack L 4419 20 0 0 0 = Dense.widePack R 4419 20 0 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL00_0,qR00_0]

private noncomputable def vL01_136 : Nat :=
  sevenBlock! L 4419 31 0 1 136 7 0

private theorem qL01_136 : Dense.pack (L.drop 136) 4419 31 0 1 0 = vL01_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL01_128 : Nat :=
  sevenBlock! L 4419 31 0 1 128 8 vL01_136

private theorem pL01_128 :
    Dense.pack ((L.drop 128).take 8) 4419 31 0 1 vL01_136 = vL01_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_128 : Dense.pack (L.drop 128) 4419 31 0 1 0 = vL01_128 :=
  Dense.suffix (start := 128) (count := 8) qL01_136 pL01_128

private noncomputable def vL01_120 : Nat :=
  sevenBlock! L 4419 31 0 1 120 8 vL01_128

private theorem pL01_120 :
    Dense.pack ((L.drop 120).take 8) 4419 31 0 1 vL01_128 = vL01_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_120 : Dense.pack (L.drop 120) 4419 31 0 1 0 = vL01_120 :=
  Dense.suffix (start := 120) (count := 8) qL01_128 pL01_120

private noncomputable def vL01_112 : Nat :=
  sevenBlock! L 4419 31 0 1 112 8 vL01_120

private theorem pL01_112 :
    Dense.pack ((L.drop 112).take 8) 4419 31 0 1 vL01_120 = vL01_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_112 : Dense.pack (L.drop 112) 4419 31 0 1 0 = vL01_112 :=
  Dense.suffix (start := 112) (count := 8) qL01_120 pL01_112

private noncomputable def vL01_104 : Nat :=
  sevenBlock! L 4419 31 0 1 104 8 vL01_112

private theorem pL01_104 :
    Dense.pack ((L.drop 104).take 8) 4419 31 0 1 vL01_112 = vL01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_104 : Dense.pack (L.drop 104) 4419 31 0 1 0 = vL01_104 :=
  Dense.suffix (start := 104) (count := 8) qL01_112 pL01_104

private noncomputable def vL01_96 : Nat :=
  sevenBlock! L 4419 31 0 1 96 8 vL01_104

private theorem pL01_96 :
    Dense.pack ((L.drop 96).take 8) 4419 31 0 1 vL01_104 = vL01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_96 : Dense.pack (L.drop 96) 4419 31 0 1 0 = vL01_96 :=
  Dense.suffix (start := 96) (count := 8) qL01_104 pL01_96

private noncomputable def vL01_88 : Nat :=
  sevenBlock! L 4419 31 0 1 88 8 vL01_96

private theorem pL01_88 :
    Dense.pack ((L.drop 88).take 8) 4419 31 0 1 vL01_96 = vL01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_88 : Dense.pack (L.drop 88) 4419 31 0 1 0 = vL01_88 :=
  Dense.suffix (start := 88) (count := 8) qL01_96 pL01_88

private noncomputable def vL01_80 : Nat :=
  sevenBlock! L 4419 31 0 1 80 8 vL01_88

private theorem pL01_80 :
    Dense.pack ((L.drop 80).take 8) 4419 31 0 1 vL01_88 = vL01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_80 : Dense.pack (L.drop 80) 4419 31 0 1 0 = vL01_80 :=
  Dense.suffix (start := 80) (count := 8) qL01_88 pL01_80

private noncomputable def vL01_72 : Nat :=
  sevenBlock! L 4419 31 0 1 72 8 vL01_80

private theorem pL01_72 :
    Dense.pack ((L.drop 72).take 8) 4419 31 0 1 vL01_80 = vL01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_72 : Dense.pack (L.drop 72) 4419 31 0 1 0 = vL01_72 :=
  Dense.suffix (start := 72) (count := 8) qL01_80 pL01_72

private noncomputable def vL01_64 : Nat :=
  sevenBlock! L 4419 31 0 1 64 8 vL01_72

private theorem pL01_64 :
    Dense.pack ((L.drop 64).take 8) 4419 31 0 1 vL01_72 = vL01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_64 : Dense.pack (L.drop 64) 4419 31 0 1 0 = vL01_64 :=
  Dense.suffix (start := 64) (count := 8) qL01_72 pL01_64

private noncomputable def vL01_56 : Nat :=
  sevenBlock! L 4419 31 0 1 56 8 vL01_64

private theorem pL01_56 :
    Dense.pack ((L.drop 56).take 8) 4419 31 0 1 vL01_64 = vL01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_56 : Dense.pack (L.drop 56) 4419 31 0 1 0 = vL01_56 :=
  Dense.suffix (start := 56) (count := 8) qL01_64 pL01_56

private noncomputable def vL01_48 : Nat :=
  sevenBlock! L 4419 31 0 1 48 8 vL01_56

private theorem pL01_48 :
    Dense.pack ((L.drop 48).take 8) 4419 31 0 1 vL01_56 = vL01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_48 : Dense.pack (L.drop 48) 4419 31 0 1 0 = vL01_48 :=
  Dense.suffix (start := 48) (count := 8) qL01_56 pL01_48

private noncomputable def vL01_40 : Nat :=
  sevenBlock! L 4419 31 0 1 40 8 vL01_48

private theorem pL01_40 :
    Dense.pack ((L.drop 40).take 8) 4419 31 0 1 vL01_48 = vL01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_40 : Dense.pack (L.drop 40) 4419 31 0 1 0 = vL01_40 :=
  Dense.suffix (start := 40) (count := 8) qL01_48 pL01_40

private noncomputable def vL01_32 : Nat :=
  sevenBlock! L 4419 31 0 1 32 8 vL01_40

private theorem pL01_32 :
    Dense.pack ((L.drop 32).take 8) 4419 31 0 1 vL01_40 = vL01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_32 : Dense.pack (L.drop 32) 4419 31 0 1 0 = vL01_32 :=
  Dense.suffix (start := 32) (count := 8) qL01_40 pL01_32

private noncomputable def vL01_24 : Nat :=
  sevenBlock! L 4419 31 0 1 24 8 vL01_32

private theorem pL01_24 :
    Dense.pack ((L.drop 24).take 8) 4419 31 0 1 vL01_32 = vL01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_24 : Dense.pack (L.drop 24) 4419 31 0 1 0 = vL01_24 :=
  Dense.suffix (start := 24) (count := 8) qL01_32 pL01_24

private noncomputable def vL01_16 : Nat :=
  sevenBlock! L 4419 31 0 1 16 8 vL01_24

private theorem pL01_16 :
    Dense.pack ((L.drop 16).take 8) 4419 31 0 1 vL01_24 = vL01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_16 : Dense.pack (L.drop 16) 4419 31 0 1 0 = vL01_16 :=
  Dense.suffix (start := 16) (count := 8) qL01_24 pL01_16

private noncomputable def vL01_8 : Nat :=
  sevenBlock! L 4419 31 0 1 8 8 vL01_16

private theorem pL01_8 :
    Dense.pack ((L.drop 8).take 8) 4419 31 0 1 vL01_16 = vL01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_8 : Dense.pack (L.drop 8) 4419 31 0 1 0 = vL01_8 :=
  Dense.suffix (start := 8) (count := 8) qL01_16 pL01_8

private noncomputable def result01 : Nat :=
  sevenBlock! L 4419 31 0 1 0 8 vL01_8

private theorem pL01_0 :
    Dense.pack (L.take 8) 4419 31 0 1 vL01_8 = result01 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_0 : Dense.pack L 4419 31 0 1 0 = result01 :=
  Dense.first (count := 8) qL01_8 pL01_0

private noncomputable def vR01_136 : Nat :=
  sevenBlock! R 4419 31 0 1 136 7 0

private theorem qR01_136 : Dense.pack (R.drop 136) 4419 31 0 1 0 = vR01_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR01_128 : Nat :=
  sevenBlock! R 4419 31 0 1 128 8 vR01_136

private theorem pR01_128 :
    Dense.pack ((R.drop 128).take 8) 4419 31 0 1 vR01_136 = vR01_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_128 : Dense.pack (R.drop 128) 4419 31 0 1 0 = vR01_128 :=
  Dense.suffix (start := 128) (count := 8) qR01_136 pR01_128

private noncomputable def vR01_120 : Nat :=
  sevenBlock! R 4419 31 0 1 120 8 vR01_128

private theorem pR01_120 :
    Dense.pack ((R.drop 120).take 8) 4419 31 0 1 vR01_128 = vR01_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_120 : Dense.pack (R.drop 120) 4419 31 0 1 0 = vR01_120 :=
  Dense.suffix (start := 120) (count := 8) qR01_128 pR01_120

private noncomputable def vR01_112 : Nat :=
  sevenBlock! R 4419 31 0 1 112 8 vR01_120

private theorem pR01_112 :
    Dense.pack ((R.drop 112).take 8) 4419 31 0 1 vR01_120 = vR01_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_112 : Dense.pack (R.drop 112) 4419 31 0 1 0 = vR01_112 :=
  Dense.suffix (start := 112) (count := 8) qR01_120 pR01_112

private noncomputable def vR01_104 : Nat :=
  sevenBlock! R 4419 31 0 1 104 8 vR01_112

private theorem pR01_104 :
    Dense.pack ((R.drop 104).take 8) 4419 31 0 1 vR01_112 = vR01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_104 : Dense.pack (R.drop 104) 4419 31 0 1 0 = vR01_104 :=
  Dense.suffix (start := 104) (count := 8) qR01_112 pR01_104

private noncomputable def vR01_96 : Nat :=
  sevenBlock! R 4419 31 0 1 96 8 vR01_104

private theorem pR01_96 :
    Dense.pack ((R.drop 96).take 8) 4419 31 0 1 vR01_104 = vR01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_96 : Dense.pack (R.drop 96) 4419 31 0 1 0 = vR01_96 :=
  Dense.suffix (start := 96) (count := 8) qR01_104 pR01_96

private noncomputable def vR01_88 : Nat :=
  sevenBlock! R 4419 31 0 1 88 8 vR01_96

private theorem pR01_88 :
    Dense.pack ((R.drop 88).take 8) 4419 31 0 1 vR01_96 = vR01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_88 : Dense.pack (R.drop 88) 4419 31 0 1 0 = vR01_88 :=
  Dense.suffix (start := 88) (count := 8) qR01_96 pR01_88

private noncomputable def vR01_80 : Nat :=
  sevenBlock! R 4419 31 0 1 80 8 vR01_88

private theorem pR01_80 :
    Dense.pack ((R.drop 80).take 8) 4419 31 0 1 vR01_88 = vR01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_80 : Dense.pack (R.drop 80) 4419 31 0 1 0 = vR01_80 :=
  Dense.suffix (start := 80) (count := 8) qR01_88 pR01_80

private noncomputable def vR01_72 : Nat :=
  sevenBlock! R 4419 31 0 1 72 8 vR01_80

private theorem pR01_72 :
    Dense.pack ((R.drop 72).take 8) 4419 31 0 1 vR01_80 = vR01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_72 : Dense.pack (R.drop 72) 4419 31 0 1 0 = vR01_72 :=
  Dense.suffix (start := 72) (count := 8) qR01_80 pR01_72

private noncomputable def vR01_64 : Nat :=
  sevenBlock! R 4419 31 0 1 64 8 vR01_72

private theorem pR01_64 :
    Dense.pack ((R.drop 64).take 8) 4419 31 0 1 vR01_72 = vR01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_64 : Dense.pack (R.drop 64) 4419 31 0 1 0 = vR01_64 :=
  Dense.suffix (start := 64) (count := 8) qR01_72 pR01_64

private noncomputable def vR01_56 : Nat :=
  sevenBlock! R 4419 31 0 1 56 8 vR01_64

private theorem pR01_56 :
    Dense.pack ((R.drop 56).take 8) 4419 31 0 1 vR01_64 = vR01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_56 : Dense.pack (R.drop 56) 4419 31 0 1 0 = vR01_56 :=
  Dense.suffix (start := 56) (count := 8) qR01_64 pR01_56

private noncomputable def vR01_48 : Nat :=
  sevenBlock! R 4419 31 0 1 48 8 vR01_56

private theorem pR01_48 :
    Dense.pack ((R.drop 48).take 8) 4419 31 0 1 vR01_56 = vR01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_48 : Dense.pack (R.drop 48) 4419 31 0 1 0 = vR01_48 :=
  Dense.suffix (start := 48) (count := 8) qR01_56 pR01_48

private noncomputable def vR01_40 : Nat :=
  sevenBlock! R 4419 31 0 1 40 8 vR01_48

private theorem pR01_40 :
    Dense.pack ((R.drop 40).take 8) 4419 31 0 1 vR01_48 = vR01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_40 : Dense.pack (R.drop 40) 4419 31 0 1 0 = vR01_40 :=
  Dense.suffix (start := 40) (count := 8) qR01_48 pR01_40

private noncomputable def vR01_32 : Nat :=
  sevenBlock! R 4419 31 0 1 32 8 vR01_40

private theorem pR01_32 :
    Dense.pack ((R.drop 32).take 8) 4419 31 0 1 vR01_40 = vR01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_32 : Dense.pack (R.drop 32) 4419 31 0 1 0 = vR01_32 :=
  Dense.suffix (start := 32) (count := 8) qR01_40 pR01_32

private noncomputable def vR01_24 : Nat :=
  sevenBlock! R 4419 31 0 1 24 8 vR01_32

private theorem pR01_24 :
    Dense.pack ((R.drop 24).take 8) 4419 31 0 1 vR01_32 = vR01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_24 : Dense.pack (R.drop 24) 4419 31 0 1 0 = vR01_24 :=
  Dense.suffix (start := 24) (count := 8) qR01_32 pR01_24

private noncomputable def vR01_16 : Nat :=
  sevenBlock! R 4419 31 0 1 16 8 vR01_24

private theorem pR01_16 :
    Dense.pack ((R.drop 16).take 8) 4419 31 0 1 vR01_24 = vR01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_16 : Dense.pack (R.drop 16) 4419 31 0 1 0 = vR01_16 :=
  Dense.suffix (start := 16) (count := 8) qR01_24 pR01_16

private noncomputable def vR01_8 : Nat :=
  sevenBlock! R 4419 31 0 1 8 8 vR01_16

private theorem pR01_8 :
    Dense.pack ((R.drop 8).take 8) 4419 31 0 1 vR01_16 = vR01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_8 : Dense.pack (R.drop 8) 4419 31 0 1 0 = vR01_8 :=
  Dense.suffix (start := 8) (count := 8) qR01_16 pR01_8

private theorem pR01_0 :
    Dense.pack (R.take 8) 4419 31 0 1 vR01_8 = result01 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_0 : Dense.pack R 4419 31 0 1 0 = result01 :=
  Dense.first (count := 8) qR01_8 pR01_0

private theorem check01 : Dense.widePack L 4419 31 0 1 0 = Dense.widePack R 4419 31 0 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL01_0,qR01_0]

private theorem check02 : Dense.widePack L 4419 8 0 2 0 = Dense.widePack R 4419 8 0 2 0 := by
  decide +kernel

private noncomputable def vL03_136 : Nat :=
  sevenBlock! L 4419 36 0 3 136 7 0

private theorem qL03_136 : Dense.pack (L.drop 136) 4419 36 0 3 0 = vL03_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL03_128 : Nat :=
  sevenBlock! L 4419 36 0 3 128 8 vL03_136

private theorem pL03_128 :
    Dense.pack ((L.drop 128).take 8) 4419 36 0 3 vL03_136 = vL03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_128 : Dense.pack (L.drop 128) 4419 36 0 3 0 = vL03_128 :=
  Dense.suffix (start := 128) (count := 8) qL03_136 pL03_128

private noncomputable def vL03_120 : Nat :=
  sevenBlock! L 4419 36 0 3 120 8 vL03_128

private theorem pL03_120 :
    Dense.pack ((L.drop 120).take 8) 4419 36 0 3 vL03_128 = vL03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_120 : Dense.pack (L.drop 120) 4419 36 0 3 0 = vL03_120 :=
  Dense.suffix (start := 120) (count := 8) qL03_128 pL03_120

private noncomputable def vL03_112 : Nat :=
  sevenBlock! L 4419 36 0 3 112 8 vL03_120

private theorem pL03_112 :
    Dense.pack ((L.drop 112).take 8) 4419 36 0 3 vL03_120 = vL03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_112 : Dense.pack (L.drop 112) 4419 36 0 3 0 = vL03_112 :=
  Dense.suffix (start := 112) (count := 8) qL03_120 pL03_112

private noncomputable def vL03_104 : Nat :=
  sevenBlock! L 4419 36 0 3 104 8 vL03_112

private theorem pL03_104 :
    Dense.pack ((L.drop 104).take 8) 4419 36 0 3 vL03_112 = vL03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_104 : Dense.pack (L.drop 104) 4419 36 0 3 0 = vL03_104 :=
  Dense.suffix (start := 104) (count := 8) qL03_112 pL03_104

private noncomputable def vL03_96 : Nat :=
  sevenBlock! L 4419 36 0 3 96 8 vL03_104

private theorem pL03_96 :
    Dense.pack ((L.drop 96).take 8) 4419 36 0 3 vL03_104 = vL03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_96 : Dense.pack (L.drop 96) 4419 36 0 3 0 = vL03_96 :=
  Dense.suffix (start := 96) (count := 8) qL03_104 pL03_96

private noncomputable def vL03_88 : Nat :=
  sevenBlock! L 4419 36 0 3 88 8 vL03_96

private theorem pL03_88 :
    Dense.pack ((L.drop 88).take 8) 4419 36 0 3 vL03_96 = vL03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_88 : Dense.pack (L.drop 88) 4419 36 0 3 0 = vL03_88 :=
  Dense.suffix (start := 88) (count := 8) qL03_96 pL03_88

private noncomputable def vL03_80 : Nat :=
  sevenBlock! L 4419 36 0 3 80 8 vL03_88

private theorem pL03_80 :
    Dense.pack ((L.drop 80).take 8) 4419 36 0 3 vL03_88 = vL03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_80 : Dense.pack (L.drop 80) 4419 36 0 3 0 = vL03_80 :=
  Dense.suffix (start := 80) (count := 8) qL03_88 pL03_80

private noncomputable def vL03_72 : Nat :=
  sevenBlock! L 4419 36 0 3 72 8 vL03_80

private theorem pL03_72 :
    Dense.pack ((L.drop 72).take 8) 4419 36 0 3 vL03_80 = vL03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_72 : Dense.pack (L.drop 72) 4419 36 0 3 0 = vL03_72 :=
  Dense.suffix (start := 72) (count := 8) qL03_80 pL03_72

private noncomputable def vL03_64 : Nat :=
  sevenBlock! L 4419 36 0 3 64 8 vL03_72

private theorem pL03_64 :
    Dense.pack ((L.drop 64).take 8) 4419 36 0 3 vL03_72 = vL03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_64 : Dense.pack (L.drop 64) 4419 36 0 3 0 = vL03_64 :=
  Dense.suffix (start := 64) (count := 8) qL03_72 pL03_64

private noncomputable def vL03_56 : Nat :=
  sevenBlock! L 4419 36 0 3 56 8 vL03_64

private theorem pL03_56 :
    Dense.pack ((L.drop 56).take 8) 4419 36 0 3 vL03_64 = vL03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_56 : Dense.pack (L.drop 56) 4419 36 0 3 0 = vL03_56 :=
  Dense.suffix (start := 56) (count := 8) qL03_64 pL03_56

private noncomputable def vL03_48 : Nat :=
  sevenBlock! L 4419 36 0 3 48 8 vL03_56

private theorem pL03_48 :
    Dense.pack ((L.drop 48).take 8) 4419 36 0 3 vL03_56 = vL03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_48 : Dense.pack (L.drop 48) 4419 36 0 3 0 = vL03_48 :=
  Dense.suffix (start := 48) (count := 8) qL03_56 pL03_48

private noncomputable def vL03_40 : Nat :=
  sevenBlock! L 4419 36 0 3 40 8 vL03_48

private theorem pL03_40 :
    Dense.pack ((L.drop 40).take 8) 4419 36 0 3 vL03_48 = vL03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_40 : Dense.pack (L.drop 40) 4419 36 0 3 0 = vL03_40 :=
  Dense.suffix (start := 40) (count := 8) qL03_48 pL03_40

private noncomputable def vL03_32 : Nat :=
  sevenBlock! L 4419 36 0 3 32 8 vL03_40

private theorem pL03_32 :
    Dense.pack ((L.drop 32).take 8) 4419 36 0 3 vL03_40 = vL03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_32 : Dense.pack (L.drop 32) 4419 36 0 3 0 = vL03_32 :=
  Dense.suffix (start := 32) (count := 8) qL03_40 pL03_32

private noncomputable def vL03_24 : Nat :=
  sevenBlock! L 4419 36 0 3 24 8 vL03_32

private theorem pL03_24 :
    Dense.pack ((L.drop 24).take 8) 4419 36 0 3 vL03_32 = vL03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_24 : Dense.pack (L.drop 24) 4419 36 0 3 0 = vL03_24 :=
  Dense.suffix (start := 24) (count := 8) qL03_32 pL03_24

private noncomputable def vL03_16 : Nat :=
  sevenBlock! L 4419 36 0 3 16 8 vL03_24

private theorem pL03_16 :
    Dense.pack ((L.drop 16).take 8) 4419 36 0 3 vL03_24 = vL03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_16 : Dense.pack (L.drop 16) 4419 36 0 3 0 = vL03_16 :=
  Dense.suffix (start := 16) (count := 8) qL03_24 pL03_16

private noncomputable def vL03_8 : Nat :=
  sevenBlock! L 4419 36 0 3 8 8 vL03_16

private theorem pL03_8 :
    Dense.pack ((L.drop 8).take 8) 4419 36 0 3 vL03_16 = vL03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_8 : Dense.pack (L.drop 8) 4419 36 0 3 0 = vL03_8 :=
  Dense.suffix (start := 8) (count := 8) qL03_16 pL03_8

private noncomputable def result03 : Nat :=
  sevenBlock! L 4419 36 0 3 0 8 vL03_8

private theorem pL03_0 :
    Dense.pack (L.take 8) 4419 36 0 3 vL03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_0 : Dense.pack L 4419 36 0 3 0 = result03 :=
  Dense.first (count := 8) qL03_8 pL03_0

private noncomputable def vR03_136 : Nat :=
  sevenBlock! R 4419 36 0 3 136 7 0

private theorem qR03_136 : Dense.pack (R.drop 136) 4419 36 0 3 0 = vR03_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR03_128 : Nat :=
  sevenBlock! R 4419 36 0 3 128 8 vR03_136

private theorem pR03_128 :
    Dense.pack ((R.drop 128).take 8) 4419 36 0 3 vR03_136 = vR03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_128 : Dense.pack (R.drop 128) 4419 36 0 3 0 = vR03_128 :=
  Dense.suffix (start := 128) (count := 8) qR03_136 pR03_128

private noncomputable def vR03_120 : Nat :=
  sevenBlock! R 4419 36 0 3 120 8 vR03_128

private theorem pR03_120 :
    Dense.pack ((R.drop 120).take 8) 4419 36 0 3 vR03_128 = vR03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_120 : Dense.pack (R.drop 120) 4419 36 0 3 0 = vR03_120 :=
  Dense.suffix (start := 120) (count := 8) qR03_128 pR03_120

private noncomputable def vR03_112 : Nat :=
  sevenBlock! R 4419 36 0 3 112 8 vR03_120

private theorem pR03_112 :
    Dense.pack ((R.drop 112).take 8) 4419 36 0 3 vR03_120 = vR03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_112 : Dense.pack (R.drop 112) 4419 36 0 3 0 = vR03_112 :=
  Dense.suffix (start := 112) (count := 8) qR03_120 pR03_112

private noncomputable def vR03_104 : Nat :=
  sevenBlock! R 4419 36 0 3 104 8 vR03_112

private theorem pR03_104 :
    Dense.pack ((R.drop 104).take 8) 4419 36 0 3 vR03_112 = vR03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_104 : Dense.pack (R.drop 104) 4419 36 0 3 0 = vR03_104 :=
  Dense.suffix (start := 104) (count := 8) qR03_112 pR03_104

private noncomputable def vR03_96 : Nat :=
  sevenBlock! R 4419 36 0 3 96 8 vR03_104

private theorem pR03_96 :
    Dense.pack ((R.drop 96).take 8) 4419 36 0 3 vR03_104 = vR03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_96 : Dense.pack (R.drop 96) 4419 36 0 3 0 = vR03_96 :=
  Dense.suffix (start := 96) (count := 8) qR03_104 pR03_96

private noncomputable def vR03_88 : Nat :=
  sevenBlock! R 4419 36 0 3 88 8 vR03_96

private theorem pR03_88 :
    Dense.pack ((R.drop 88).take 8) 4419 36 0 3 vR03_96 = vR03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_88 : Dense.pack (R.drop 88) 4419 36 0 3 0 = vR03_88 :=
  Dense.suffix (start := 88) (count := 8) qR03_96 pR03_88

private noncomputable def vR03_80 : Nat :=
  sevenBlock! R 4419 36 0 3 80 8 vR03_88

private theorem pR03_80 :
    Dense.pack ((R.drop 80).take 8) 4419 36 0 3 vR03_88 = vR03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_80 : Dense.pack (R.drop 80) 4419 36 0 3 0 = vR03_80 :=
  Dense.suffix (start := 80) (count := 8) qR03_88 pR03_80

private noncomputable def vR03_72 : Nat :=
  sevenBlock! R 4419 36 0 3 72 8 vR03_80

private theorem pR03_72 :
    Dense.pack ((R.drop 72).take 8) 4419 36 0 3 vR03_80 = vR03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_72 : Dense.pack (R.drop 72) 4419 36 0 3 0 = vR03_72 :=
  Dense.suffix (start := 72) (count := 8) qR03_80 pR03_72

private noncomputable def vR03_64 : Nat :=
  sevenBlock! R 4419 36 0 3 64 8 vR03_72

private theorem pR03_64 :
    Dense.pack ((R.drop 64).take 8) 4419 36 0 3 vR03_72 = vR03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_64 : Dense.pack (R.drop 64) 4419 36 0 3 0 = vR03_64 :=
  Dense.suffix (start := 64) (count := 8) qR03_72 pR03_64

private noncomputable def vR03_56 : Nat :=
  sevenBlock! R 4419 36 0 3 56 8 vR03_64

private theorem pR03_56 :
    Dense.pack ((R.drop 56).take 8) 4419 36 0 3 vR03_64 = vR03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_56 : Dense.pack (R.drop 56) 4419 36 0 3 0 = vR03_56 :=
  Dense.suffix (start := 56) (count := 8) qR03_64 pR03_56

private noncomputable def vR03_48 : Nat :=
  sevenBlock! R 4419 36 0 3 48 8 vR03_56

private theorem pR03_48 :
    Dense.pack ((R.drop 48).take 8) 4419 36 0 3 vR03_56 = vR03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_48 : Dense.pack (R.drop 48) 4419 36 0 3 0 = vR03_48 :=
  Dense.suffix (start := 48) (count := 8) qR03_56 pR03_48

private noncomputable def vR03_40 : Nat :=
  sevenBlock! R 4419 36 0 3 40 8 vR03_48

private theorem pR03_40 :
    Dense.pack ((R.drop 40).take 8) 4419 36 0 3 vR03_48 = vR03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_40 : Dense.pack (R.drop 40) 4419 36 0 3 0 = vR03_40 :=
  Dense.suffix (start := 40) (count := 8) qR03_48 pR03_40

private noncomputable def vR03_32 : Nat :=
  sevenBlock! R 4419 36 0 3 32 8 vR03_40

private theorem pR03_32 :
    Dense.pack ((R.drop 32).take 8) 4419 36 0 3 vR03_40 = vR03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_32 : Dense.pack (R.drop 32) 4419 36 0 3 0 = vR03_32 :=
  Dense.suffix (start := 32) (count := 8) qR03_40 pR03_32

private noncomputable def vR03_24 : Nat :=
  sevenBlock! R 4419 36 0 3 24 8 vR03_32

private theorem pR03_24 :
    Dense.pack ((R.drop 24).take 8) 4419 36 0 3 vR03_32 = vR03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_24 : Dense.pack (R.drop 24) 4419 36 0 3 0 = vR03_24 :=
  Dense.suffix (start := 24) (count := 8) qR03_32 pR03_24

private noncomputable def vR03_16 : Nat :=
  sevenBlock! R 4419 36 0 3 16 8 vR03_24

private theorem pR03_16 :
    Dense.pack ((R.drop 16).take 8) 4419 36 0 3 vR03_24 = vR03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_16 : Dense.pack (R.drop 16) 4419 36 0 3 0 = vR03_16 :=
  Dense.suffix (start := 16) (count := 8) qR03_24 pR03_16

private noncomputable def vR03_8 : Nat :=
  sevenBlock! R 4419 36 0 3 8 8 vR03_16

private theorem pR03_8 :
    Dense.pack ((R.drop 8).take 8) 4419 36 0 3 vR03_16 = vR03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_8 : Dense.pack (R.drop 8) 4419 36 0 3 0 = vR03_8 :=
  Dense.suffix (start := 8) (count := 8) qR03_16 pR03_8

private theorem pR03_0 :
    Dense.pack (R.take 8) 4419 36 0 3 vR03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_0 : Dense.pack R 4419 36 0 3 0 = result03 :=
  Dense.first (count := 8) qR03_8 pR03_0

private theorem check03 : Dense.widePack L 4419 36 0 3 0 = Dense.widePack R 4419 36 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL03_0,qR03_0]

private noncomputable def vL04_136 : Nat :=
  sevenBlock! L 4419 30 0 4 136 7 0

private theorem qL04_136 : Dense.pack (L.drop 136) 4419 30 0 4 0 = vL04_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL04_128 : Nat :=
  sevenBlock! L 4419 30 0 4 128 8 vL04_136

private theorem pL04_128 :
    Dense.pack ((L.drop 128).take 8) 4419 30 0 4 vL04_136 = vL04_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_128 : Dense.pack (L.drop 128) 4419 30 0 4 0 = vL04_128 :=
  Dense.suffix (start := 128) (count := 8) qL04_136 pL04_128

private noncomputable def vL04_120 : Nat :=
  sevenBlock! L 4419 30 0 4 120 8 vL04_128

private theorem pL04_120 :
    Dense.pack ((L.drop 120).take 8) 4419 30 0 4 vL04_128 = vL04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_120 : Dense.pack (L.drop 120) 4419 30 0 4 0 = vL04_120 :=
  Dense.suffix (start := 120) (count := 8) qL04_128 pL04_120

private noncomputable def vL04_112 : Nat :=
  sevenBlock! L 4419 30 0 4 112 8 vL04_120

private theorem pL04_112 :
    Dense.pack ((L.drop 112).take 8) 4419 30 0 4 vL04_120 = vL04_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_112 : Dense.pack (L.drop 112) 4419 30 0 4 0 = vL04_112 :=
  Dense.suffix (start := 112) (count := 8) qL04_120 pL04_112

private noncomputable def vL04_104 : Nat :=
  sevenBlock! L 4419 30 0 4 104 8 vL04_112

private theorem pL04_104 :
    Dense.pack ((L.drop 104).take 8) 4419 30 0 4 vL04_112 = vL04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_104 : Dense.pack (L.drop 104) 4419 30 0 4 0 = vL04_104 :=
  Dense.suffix (start := 104) (count := 8) qL04_112 pL04_104

private noncomputable def vL04_96 : Nat :=
  sevenBlock! L 4419 30 0 4 96 8 vL04_104

private theorem pL04_96 :
    Dense.pack ((L.drop 96).take 8) 4419 30 0 4 vL04_104 = vL04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_96 : Dense.pack (L.drop 96) 4419 30 0 4 0 = vL04_96 :=
  Dense.suffix (start := 96) (count := 8) qL04_104 pL04_96

private noncomputable def vL04_88 : Nat :=
  sevenBlock! L 4419 30 0 4 88 8 vL04_96

private theorem pL04_88 :
    Dense.pack ((L.drop 88).take 8) 4419 30 0 4 vL04_96 = vL04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_88 : Dense.pack (L.drop 88) 4419 30 0 4 0 = vL04_88 :=
  Dense.suffix (start := 88) (count := 8) qL04_96 pL04_88

private noncomputable def vL04_80 : Nat :=
  sevenBlock! L 4419 30 0 4 80 8 vL04_88

private theorem pL04_80 :
    Dense.pack ((L.drop 80).take 8) 4419 30 0 4 vL04_88 = vL04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_80 : Dense.pack (L.drop 80) 4419 30 0 4 0 = vL04_80 :=
  Dense.suffix (start := 80) (count := 8) qL04_88 pL04_80

private noncomputable def vL04_72 : Nat :=
  sevenBlock! L 4419 30 0 4 72 8 vL04_80

private theorem pL04_72 :
    Dense.pack ((L.drop 72).take 8) 4419 30 0 4 vL04_80 = vL04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_72 : Dense.pack (L.drop 72) 4419 30 0 4 0 = vL04_72 :=
  Dense.suffix (start := 72) (count := 8) qL04_80 pL04_72

private noncomputable def vL04_64 : Nat :=
  sevenBlock! L 4419 30 0 4 64 8 vL04_72

private theorem pL04_64 :
    Dense.pack ((L.drop 64).take 8) 4419 30 0 4 vL04_72 = vL04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_64 : Dense.pack (L.drop 64) 4419 30 0 4 0 = vL04_64 :=
  Dense.suffix (start := 64) (count := 8) qL04_72 pL04_64

private noncomputable def vL04_56 : Nat :=
  sevenBlock! L 4419 30 0 4 56 8 vL04_64

private theorem pL04_56 :
    Dense.pack ((L.drop 56).take 8) 4419 30 0 4 vL04_64 = vL04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_56 : Dense.pack (L.drop 56) 4419 30 0 4 0 = vL04_56 :=
  Dense.suffix (start := 56) (count := 8) qL04_64 pL04_56

private noncomputable def vL04_48 : Nat :=
  sevenBlock! L 4419 30 0 4 48 8 vL04_56

private theorem pL04_48 :
    Dense.pack ((L.drop 48).take 8) 4419 30 0 4 vL04_56 = vL04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_48 : Dense.pack (L.drop 48) 4419 30 0 4 0 = vL04_48 :=
  Dense.suffix (start := 48) (count := 8) qL04_56 pL04_48

private noncomputable def vL04_40 : Nat :=
  sevenBlock! L 4419 30 0 4 40 8 vL04_48

private theorem pL04_40 :
    Dense.pack ((L.drop 40).take 8) 4419 30 0 4 vL04_48 = vL04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_40 : Dense.pack (L.drop 40) 4419 30 0 4 0 = vL04_40 :=
  Dense.suffix (start := 40) (count := 8) qL04_48 pL04_40

private noncomputable def vL04_32 : Nat :=
  sevenBlock! L 4419 30 0 4 32 8 vL04_40

private theorem pL04_32 :
    Dense.pack ((L.drop 32).take 8) 4419 30 0 4 vL04_40 = vL04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_32 : Dense.pack (L.drop 32) 4419 30 0 4 0 = vL04_32 :=
  Dense.suffix (start := 32) (count := 8) qL04_40 pL04_32

private noncomputable def vL04_24 : Nat :=
  sevenBlock! L 4419 30 0 4 24 8 vL04_32

private theorem pL04_24 :
    Dense.pack ((L.drop 24).take 8) 4419 30 0 4 vL04_32 = vL04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_24 : Dense.pack (L.drop 24) 4419 30 0 4 0 = vL04_24 :=
  Dense.suffix (start := 24) (count := 8) qL04_32 pL04_24

private noncomputable def vL04_16 : Nat :=
  sevenBlock! L 4419 30 0 4 16 8 vL04_24

private theorem pL04_16 :
    Dense.pack ((L.drop 16).take 8) 4419 30 0 4 vL04_24 = vL04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_16 : Dense.pack (L.drop 16) 4419 30 0 4 0 = vL04_16 :=
  Dense.suffix (start := 16) (count := 8) qL04_24 pL04_16

private noncomputable def vL04_8 : Nat :=
  sevenBlock! L 4419 30 0 4 8 8 vL04_16

private theorem pL04_8 :
    Dense.pack ((L.drop 8).take 8) 4419 30 0 4 vL04_16 = vL04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_8 : Dense.pack (L.drop 8) 4419 30 0 4 0 = vL04_8 :=
  Dense.suffix (start := 8) (count := 8) qL04_16 pL04_8

private noncomputable def result04 : Nat :=
  sevenBlock! L 4419 30 0 4 0 8 vL04_8

private theorem pL04_0 :
    Dense.pack (L.take 8) 4419 30 0 4 vL04_8 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_0 : Dense.pack L 4419 30 0 4 0 = result04 :=
  Dense.first (count := 8) qL04_8 pL04_0

private noncomputable def vR04_136 : Nat :=
  sevenBlock! R 4419 30 0 4 136 7 0

private theorem qR04_136 : Dense.pack (R.drop 136) 4419 30 0 4 0 = vR04_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR04_128 : Nat :=
  sevenBlock! R 4419 30 0 4 128 8 vR04_136

private theorem pR04_128 :
    Dense.pack ((R.drop 128).take 8) 4419 30 0 4 vR04_136 = vR04_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_128 : Dense.pack (R.drop 128) 4419 30 0 4 0 = vR04_128 :=
  Dense.suffix (start := 128) (count := 8) qR04_136 pR04_128

private noncomputable def vR04_120 : Nat :=
  sevenBlock! R 4419 30 0 4 120 8 vR04_128

private theorem pR04_120 :
    Dense.pack ((R.drop 120).take 8) 4419 30 0 4 vR04_128 = vR04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_120 : Dense.pack (R.drop 120) 4419 30 0 4 0 = vR04_120 :=
  Dense.suffix (start := 120) (count := 8) qR04_128 pR04_120

private noncomputable def vR04_112 : Nat :=
  sevenBlock! R 4419 30 0 4 112 8 vR04_120

private theorem pR04_112 :
    Dense.pack ((R.drop 112).take 8) 4419 30 0 4 vR04_120 = vR04_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_112 : Dense.pack (R.drop 112) 4419 30 0 4 0 = vR04_112 :=
  Dense.suffix (start := 112) (count := 8) qR04_120 pR04_112

private noncomputable def vR04_104 : Nat :=
  sevenBlock! R 4419 30 0 4 104 8 vR04_112

private theorem pR04_104 :
    Dense.pack ((R.drop 104).take 8) 4419 30 0 4 vR04_112 = vR04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_104 : Dense.pack (R.drop 104) 4419 30 0 4 0 = vR04_104 :=
  Dense.suffix (start := 104) (count := 8) qR04_112 pR04_104

private noncomputable def vR04_96 : Nat :=
  sevenBlock! R 4419 30 0 4 96 8 vR04_104

private theorem pR04_96 :
    Dense.pack ((R.drop 96).take 8) 4419 30 0 4 vR04_104 = vR04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_96 : Dense.pack (R.drop 96) 4419 30 0 4 0 = vR04_96 :=
  Dense.suffix (start := 96) (count := 8) qR04_104 pR04_96

private noncomputable def vR04_88 : Nat :=
  sevenBlock! R 4419 30 0 4 88 8 vR04_96

private theorem pR04_88 :
    Dense.pack ((R.drop 88).take 8) 4419 30 0 4 vR04_96 = vR04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_88 : Dense.pack (R.drop 88) 4419 30 0 4 0 = vR04_88 :=
  Dense.suffix (start := 88) (count := 8) qR04_96 pR04_88

private noncomputable def vR04_80 : Nat :=
  sevenBlock! R 4419 30 0 4 80 8 vR04_88

private theorem pR04_80 :
    Dense.pack ((R.drop 80).take 8) 4419 30 0 4 vR04_88 = vR04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_80 : Dense.pack (R.drop 80) 4419 30 0 4 0 = vR04_80 :=
  Dense.suffix (start := 80) (count := 8) qR04_88 pR04_80

private noncomputable def vR04_72 : Nat :=
  sevenBlock! R 4419 30 0 4 72 8 vR04_80

private theorem pR04_72 :
    Dense.pack ((R.drop 72).take 8) 4419 30 0 4 vR04_80 = vR04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_72 : Dense.pack (R.drop 72) 4419 30 0 4 0 = vR04_72 :=
  Dense.suffix (start := 72) (count := 8) qR04_80 pR04_72

private noncomputable def vR04_64 : Nat :=
  sevenBlock! R 4419 30 0 4 64 8 vR04_72

private theorem pR04_64 :
    Dense.pack ((R.drop 64).take 8) 4419 30 0 4 vR04_72 = vR04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_64 : Dense.pack (R.drop 64) 4419 30 0 4 0 = vR04_64 :=
  Dense.suffix (start := 64) (count := 8) qR04_72 pR04_64

private noncomputable def vR04_56 : Nat :=
  sevenBlock! R 4419 30 0 4 56 8 vR04_64

private theorem pR04_56 :
    Dense.pack ((R.drop 56).take 8) 4419 30 0 4 vR04_64 = vR04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_56 : Dense.pack (R.drop 56) 4419 30 0 4 0 = vR04_56 :=
  Dense.suffix (start := 56) (count := 8) qR04_64 pR04_56

private noncomputable def vR04_48 : Nat :=
  sevenBlock! R 4419 30 0 4 48 8 vR04_56

private theorem pR04_48 :
    Dense.pack ((R.drop 48).take 8) 4419 30 0 4 vR04_56 = vR04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_48 : Dense.pack (R.drop 48) 4419 30 0 4 0 = vR04_48 :=
  Dense.suffix (start := 48) (count := 8) qR04_56 pR04_48

private noncomputable def vR04_40 : Nat :=
  sevenBlock! R 4419 30 0 4 40 8 vR04_48

private theorem pR04_40 :
    Dense.pack ((R.drop 40).take 8) 4419 30 0 4 vR04_48 = vR04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_40 : Dense.pack (R.drop 40) 4419 30 0 4 0 = vR04_40 :=
  Dense.suffix (start := 40) (count := 8) qR04_48 pR04_40

private noncomputable def vR04_32 : Nat :=
  sevenBlock! R 4419 30 0 4 32 8 vR04_40

private theorem pR04_32 :
    Dense.pack ((R.drop 32).take 8) 4419 30 0 4 vR04_40 = vR04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_32 : Dense.pack (R.drop 32) 4419 30 0 4 0 = vR04_32 :=
  Dense.suffix (start := 32) (count := 8) qR04_40 pR04_32

private noncomputable def vR04_24 : Nat :=
  sevenBlock! R 4419 30 0 4 24 8 vR04_32

private theorem pR04_24 :
    Dense.pack ((R.drop 24).take 8) 4419 30 0 4 vR04_32 = vR04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_24 : Dense.pack (R.drop 24) 4419 30 0 4 0 = vR04_24 :=
  Dense.suffix (start := 24) (count := 8) qR04_32 pR04_24

private noncomputable def vR04_16 : Nat :=
  sevenBlock! R 4419 30 0 4 16 8 vR04_24

private theorem pR04_16 :
    Dense.pack ((R.drop 16).take 8) 4419 30 0 4 vR04_24 = vR04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_16 : Dense.pack (R.drop 16) 4419 30 0 4 0 = vR04_16 :=
  Dense.suffix (start := 16) (count := 8) qR04_24 pR04_16

private noncomputable def vR04_8 : Nat :=
  sevenBlock! R 4419 30 0 4 8 8 vR04_16

private theorem pR04_8 :
    Dense.pack ((R.drop 8).take 8) 4419 30 0 4 vR04_16 = vR04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_8 : Dense.pack (R.drop 8) 4419 30 0 4 0 = vR04_8 :=
  Dense.suffix (start := 8) (count := 8) qR04_16 pR04_8

private theorem pR04_0 :
    Dense.pack (R.take 8) 4419 30 0 4 vR04_8 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_0 : Dense.pack R 4419 30 0 4 0 = result04 :=
  Dense.first (count := 8) qR04_8 pR04_0

private theorem check04 : Dense.widePack L 4419 30 0 4 0 = Dense.widePack R 4419 30 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL04_0,qR04_0]

private noncomputable def vL05_132 : Nat :=
  sevenBlock! L 4419 16 0 5 132 11 0

private theorem qL05_132 : Dense.pack (L.drop 132) 4419 16 0 5 0 = vL05_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL05_120 : Nat :=
  sevenBlock! L 4419 16 0 5 120 12 vL05_132

private theorem pL05_120 :
    Dense.pack ((L.drop 120).take 12) 4419 16 0 5 vL05_132 = vL05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_120 : Dense.pack (L.drop 120) 4419 16 0 5 0 = vL05_120 :=
  Dense.suffix (start := 120) (count := 12) qL05_132 pL05_120

private noncomputable def vL05_108 : Nat :=
  sevenBlock! L 4419 16 0 5 108 12 vL05_120

private theorem pL05_108 :
    Dense.pack ((L.drop 108).take 12) 4419 16 0 5 vL05_120 = vL05_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_108 : Dense.pack (L.drop 108) 4419 16 0 5 0 = vL05_108 :=
  Dense.suffix (start := 108) (count := 12) qL05_120 pL05_108

private noncomputable def vL05_96 : Nat :=
  sevenBlock! L 4419 16 0 5 96 12 vL05_108

private theorem pL05_96 :
    Dense.pack ((L.drop 96).take 12) 4419 16 0 5 vL05_108 = vL05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_96 : Dense.pack (L.drop 96) 4419 16 0 5 0 = vL05_96 :=
  Dense.suffix (start := 96) (count := 12) qL05_108 pL05_96

private noncomputable def vL05_84 : Nat :=
  sevenBlock! L 4419 16 0 5 84 12 vL05_96

private theorem pL05_84 :
    Dense.pack ((L.drop 84).take 12) 4419 16 0 5 vL05_96 = vL05_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_84 : Dense.pack (L.drop 84) 4419 16 0 5 0 = vL05_84 :=
  Dense.suffix (start := 84) (count := 12) qL05_96 pL05_84

private noncomputable def vL05_72 : Nat :=
  sevenBlock! L 4419 16 0 5 72 12 vL05_84

private theorem pL05_72 :
    Dense.pack ((L.drop 72).take 12) 4419 16 0 5 vL05_84 = vL05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_72 : Dense.pack (L.drop 72) 4419 16 0 5 0 = vL05_72 :=
  Dense.suffix (start := 72) (count := 12) qL05_84 pL05_72

private noncomputable def vL05_60 : Nat :=
  sevenBlock! L 4419 16 0 5 60 12 vL05_72

private theorem pL05_60 :
    Dense.pack ((L.drop 60).take 12) 4419 16 0 5 vL05_72 = vL05_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_60 : Dense.pack (L.drop 60) 4419 16 0 5 0 = vL05_60 :=
  Dense.suffix (start := 60) (count := 12) qL05_72 pL05_60

private noncomputable def vL05_48 : Nat :=
  sevenBlock! L 4419 16 0 5 48 12 vL05_60

private theorem pL05_48 :
    Dense.pack ((L.drop 48).take 12) 4419 16 0 5 vL05_60 = vL05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_48 : Dense.pack (L.drop 48) 4419 16 0 5 0 = vL05_48 :=
  Dense.suffix (start := 48) (count := 12) qL05_60 pL05_48

private noncomputable def vL05_36 : Nat :=
  sevenBlock! L 4419 16 0 5 36 12 vL05_48

private theorem pL05_36 :
    Dense.pack ((L.drop 36).take 12) 4419 16 0 5 vL05_48 = vL05_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_36 : Dense.pack (L.drop 36) 4419 16 0 5 0 = vL05_36 :=
  Dense.suffix (start := 36) (count := 12) qL05_48 pL05_36

private noncomputable def vL05_24 : Nat :=
  sevenBlock! L 4419 16 0 5 24 12 vL05_36

private theorem pL05_24 :
    Dense.pack ((L.drop 24).take 12) 4419 16 0 5 vL05_36 = vL05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_24 : Dense.pack (L.drop 24) 4419 16 0 5 0 = vL05_24 :=
  Dense.suffix (start := 24) (count := 12) qL05_36 pL05_24

private noncomputable def vL05_12 : Nat :=
  sevenBlock! L 4419 16 0 5 12 12 vL05_24

private theorem pL05_12 :
    Dense.pack ((L.drop 12).take 12) 4419 16 0 5 vL05_24 = vL05_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_12 : Dense.pack (L.drop 12) 4419 16 0 5 0 = vL05_12 :=
  Dense.suffix (start := 12) (count := 12) qL05_24 pL05_12

private noncomputable def result05 : Nat :=
  sevenBlock! L 4419 16 0 5 0 12 vL05_12

private theorem pL05_0 :
    Dense.pack (L.take 12) 4419 16 0 5 vL05_12 = result05 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_0 : Dense.pack L 4419 16 0 5 0 = result05 :=
  Dense.first (count := 12) qL05_12 pL05_0

private noncomputable def vR05_132 : Nat :=
  sevenBlock! R 4419 16 0 5 132 11 0

private theorem qR05_132 : Dense.pack (R.drop 132) 4419 16 0 5 0 = vR05_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR05_120 : Nat :=
  sevenBlock! R 4419 16 0 5 120 12 vR05_132

private theorem pR05_120 :
    Dense.pack ((R.drop 120).take 12) 4419 16 0 5 vR05_132 = vR05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_120 : Dense.pack (R.drop 120) 4419 16 0 5 0 = vR05_120 :=
  Dense.suffix (start := 120) (count := 12) qR05_132 pR05_120

private noncomputable def vR05_108 : Nat :=
  sevenBlock! R 4419 16 0 5 108 12 vR05_120

private theorem pR05_108 :
    Dense.pack ((R.drop 108).take 12) 4419 16 0 5 vR05_120 = vR05_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_108 : Dense.pack (R.drop 108) 4419 16 0 5 0 = vR05_108 :=
  Dense.suffix (start := 108) (count := 12) qR05_120 pR05_108

private noncomputable def vR05_96 : Nat :=
  sevenBlock! R 4419 16 0 5 96 12 vR05_108

private theorem pR05_96 :
    Dense.pack ((R.drop 96).take 12) 4419 16 0 5 vR05_108 = vR05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_96 : Dense.pack (R.drop 96) 4419 16 0 5 0 = vR05_96 :=
  Dense.suffix (start := 96) (count := 12) qR05_108 pR05_96

private noncomputable def vR05_84 : Nat :=
  sevenBlock! R 4419 16 0 5 84 12 vR05_96

private theorem pR05_84 :
    Dense.pack ((R.drop 84).take 12) 4419 16 0 5 vR05_96 = vR05_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_84 : Dense.pack (R.drop 84) 4419 16 0 5 0 = vR05_84 :=
  Dense.suffix (start := 84) (count := 12) qR05_96 pR05_84

private noncomputable def vR05_72 : Nat :=
  sevenBlock! R 4419 16 0 5 72 12 vR05_84

private theorem pR05_72 :
    Dense.pack ((R.drop 72).take 12) 4419 16 0 5 vR05_84 = vR05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_72 : Dense.pack (R.drop 72) 4419 16 0 5 0 = vR05_72 :=
  Dense.suffix (start := 72) (count := 12) qR05_84 pR05_72

private noncomputable def vR05_60 : Nat :=
  sevenBlock! R 4419 16 0 5 60 12 vR05_72

private theorem pR05_60 :
    Dense.pack ((R.drop 60).take 12) 4419 16 0 5 vR05_72 = vR05_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_60 : Dense.pack (R.drop 60) 4419 16 0 5 0 = vR05_60 :=
  Dense.suffix (start := 60) (count := 12) qR05_72 pR05_60

private noncomputable def vR05_48 : Nat :=
  sevenBlock! R 4419 16 0 5 48 12 vR05_60

private theorem pR05_48 :
    Dense.pack ((R.drop 48).take 12) 4419 16 0 5 vR05_60 = vR05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_48 : Dense.pack (R.drop 48) 4419 16 0 5 0 = vR05_48 :=
  Dense.suffix (start := 48) (count := 12) qR05_60 pR05_48

private noncomputable def vR05_36 : Nat :=
  sevenBlock! R 4419 16 0 5 36 12 vR05_48

private theorem pR05_36 :
    Dense.pack ((R.drop 36).take 12) 4419 16 0 5 vR05_48 = vR05_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_36 : Dense.pack (R.drop 36) 4419 16 0 5 0 = vR05_36 :=
  Dense.suffix (start := 36) (count := 12) qR05_48 pR05_36

private noncomputable def vR05_24 : Nat :=
  sevenBlock! R 4419 16 0 5 24 12 vR05_36

private theorem pR05_24 :
    Dense.pack ((R.drop 24).take 12) 4419 16 0 5 vR05_36 = vR05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_24 : Dense.pack (R.drop 24) 4419 16 0 5 0 = vR05_24 :=
  Dense.suffix (start := 24) (count := 12) qR05_36 pR05_24

private noncomputable def vR05_12 : Nat :=
  sevenBlock! R 4419 16 0 5 12 12 vR05_24

private theorem pR05_12 :
    Dense.pack ((R.drop 12).take 12) 4419 16 0 5 vR05_24 = vR05_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_12 : Dense.pack (R.drop 12) 4419 16 0 5 0 = vR05_12 :=
  Dense.suffix (start := 12) (count := 12) qR05_24 pR05_12

private theorem pR05_0 :
    Dense.pack (R.take 12) 4419 16 0 5 vR05_12 = result05 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_0 : Dense.pack R 4419 16 0 5 0 = result05 :=
  Dense.first (count := 12) qR05_12 pR05_0

private theorem check05 : Dense.widePack L 4419 16 0 5 0 = Dense.widePack R 4419 16 0 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL05_0,qR05_0]

theorem rowA0 : Signed.testRow L R 4419 m axis 0 = true := by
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

end Erdos699.Peaks.Eight.Ord6210.P142
