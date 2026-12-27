module

public import Erdos699.EightSix2061Poly132AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P132
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL20_128 : Nat :=
  sevenBlock! L 2230 23 2 0 128 5 0

private theorem qL20_128 : Dense.pack (L.drop 128) 2230 23 2 0 0 = vL20_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL20_120 : Nat :=
  sevenBlock! L 2230 23 2 0 120 8 vL20_128

private theorem pL20_120 :
    Dense.pack ((L.drop 120).take 8) 2230 23 2 0 vL20_128 = vL20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_120 : Dense.pack (L.drop 120) 2230 23 2 0 0 = vL20_120 :=
  Dense.suffix (start := 120) (count := 8) qL20_128 pL20_120

private noncomputable def vL20_112 : Nat :=
  sevenBlock! L 2230 23 2 0 112 8 vL20_120

private theorem pL20_112 :
    Dense.pack ((L.drop 112).take 8) 2230 23 2 0 vL20_120 = vL20_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_112 : Dense.pack (L.drop 112) 2230 23 2 0 0 = vL20_112 :=
  Dense.suffix (start := 112) (count := 8) qL20_120 pL20_112

private noncomputable def vL20_104 : Nat :=
  sevenBlock! L 2230 23 2 0 104 8 vL20_112

private theorem pL20_104 :
    Dense.pack ((L.drop 104).take 8) 2230 23 2 0 vL20_112 = vL20_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_104 : Dense.pack (L.drop 104) 2230 23 2 0 0 = vL20_104 :=
  Dense.suffix (start := 104) (count := 8) qL20_112 pL20_104

private noncomputable def vL20_96 : Nat :=
  sevenBlock! L 2230 23 2 0 96 8 vL20_104

private theorem pL20_96 :
    Dense.pack ((L.drop 96).take 8) 2230 23 2 0 vL20_104 = vL20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_96 : Dense.pack (L.drop 96) 2230 23 2 0 0 = vL20_96 :=
  Dense.suffix (start := 96) (count := 8) qL20_104 pL20_96

private noncomputable def vL20_88 : Nat :=
  sevenBlock! L 2230 23 2 0 88 8 vL20_96

private theorem pL20_88 :
    Dense.pack ((L.drop 88).take 8) 2230 23 2 0 vL20_96 = vL20_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_88 : Dense.pack (L.drop 88) 2230 23 2 0 0 = vL20_88 :=
  Dense.suffix (start := 88) (count := 8) qL20_96 pL20_88

private noncomputable def vL20_80 : Nat :=
  sevenBlock! L 2230 23 2 0 80 8 vL20_88

private theorem pL20_80 :
    Dense.pack ((L.drop 80).take 8) 2230 23 2 0 vL20_88 = vL20_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_80 : Dense.pack (L.drop 80) 2230 23 2 0 0 = vL20_80 :=
  Dense.suffix (start := 80) (count := 8) qL20_88 pL20_80

private noncomputable def vL20_72 : Nat :=
  sevenBlock! L 2230 23 2 0 72 8 vL20_80

private theorem pL20_72 :
    Dense.pack ((L.drop 72).take 8) 2230 23 2 0 vL20_80 = vL20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_72 : Dense.pack (L.drop 72) 2230 23 2 0 0 = vL20_72 :=
  Dense.suffix (start := 72) (count := 8) qL20_80 pL20_72

private noncomputable def vL20_64 : Nat :=
  sevenBlock! L 2230 23 2 0 64 8 vL20_72

private theorem pL20_64 :
    Dense.pack ((L.drop 64).take 8) 2230 23 2 0 vL20_72 = vL20_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_64 : Dense.pack (L.drop 64) 2230 23 2 0 0 = vL20_64 :=
  Dense.suffix (start := 64) (count := 8) qL20_72 pL20_64

private noncomputable def vL20_56 : Nat :=
  sevenBlock! L 2230 23 2 0 56 8 vL20_64

private theorem pL20_56 :
    Dense.pack ((L.drop 56).take 8) 2230 23 2 0 vL20_64 = vL20_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_56 : Dense.pack (L.drop 56) 2230 23 2 0 0 = vL20_56 :=
  Dense.suffix (start := 56) (count := 8) qL20_64 pL20_56

private noncomputable def vL20_48 : Nat :=
  sevenBlock! L 2230 23 2 0 48 8 vL20_56

private theorem pL20_48 :
    Dense.pack ((L.drop 48).take 8) 2230 23 2 0 vL20_56 = vL20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_48 : Dense.pack (L.drop 48) 2230 23 2 0 0 = vL20_48 :=
  Dense.suffix (start := 48) (count := 8) qL20_56 pL20_48

private noncomputable def vL20_40 : Nat :=
  sevenBlock! L 2230 23 2 0 40 8 vL20_48

private theorem pL20_40 :
    Dense.pack ((L.drop 40).take 8) 2230 23 2 0 vL20_48 = vL20_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_40 : Dense.pack (L.drop 40) 2230 23 2 0 0 = vL20_40 :=
  Dense.suffix (start := 40) (count := 8) qL20_48 pL20_40

private noncomputable def vL20_32 : Nat :=
  sevenBlock! L 2230 23 2 0 32 8 vL20_40

private theorem pL20_32 :
    Dense.pack ((L.drop 32).take 8) 2230 23 2 0 vL20_40 = vL20_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_32 : Dense.pack (L.drop 32) 2230 23 2 0 0 = vL20_32 :=
  Dense.suffix (start := 32) (count := 8) qL20_40 pL20_32

private noncomputable def vL20_24 : Nat :=
  sevenBlock! L 2230 23 2 0 24 8 vL20_32

private theorem pL20_24 :
    Dense.pack ((L.drop 24).take 8) 2230 23 2 0 vL20_32 = vL20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_24 : Dense.pack (L.drop 24) 2230 23 2 0 0 = vL20_24 :=
  Dense.suffix (start := 24) (count := 8) qL20_32 pL20_24

private noncomputable def vL20_16 : Nat :=
  sevenBlock! L 2230 23 2 0 16 8 vL20_24

private theorem pL20_16 :
    Dense.pack ((L.drop 16).take 8) 2230 23 2 0 vL20_24 = vL20_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_16 : Dense.pack (L.drop 16) 2230 23 2 0 0 = vL20_16 :=
  Dense.suffix (start := 16) (count := 8) qL20_24 pL20_16

private noncomputable def vL20_8 : Nat :=
  sevenBlock! L 2230 23 2 0 8 8 vL20_16

private theorem pL20_8 :
    Dense.pack ((L.drop 8).take 8) 2230 23 2 0 vL20_16 = vL20_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_8 : Dense.pack (L.drop 8) 2230 23 2 0 0 = vL20_8 :=
  Dense.suffix (start := 8) (count := 8) qL20_16 pL20_8

private noncomputable def result20 : Nat :=
  sevenBlock! L 2230 23 2 0 0 8 vL20_8

private theorem pL20_0 :
    Dense.pack (L.take 8) 2230 23 2 0 vL20_8 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL20_0 : Dense.pack L 2230 23 2 0 0 = result20 :=
  Dense.first (count := 8) qL20_8 pL20_0

private noncomputable def vR20_128 : Nat :=
  sevenBlock! R 2230 23 2 0 128 5 0

private theorem qR20_128 : Dense.pack (R.drop 128) 2230 23 2 0 0 = vR20_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR20_120 : Nat :=
  sevenBlock! R 2230 23 2 0 120 8 vR20_128

private theorem pR20_120 :
    Dense.pack ((R.drop 120).take 8) 2230 23 2 0 vR20_128 = vR20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_120 : Dense.pack (R.drop 120) 2230 23 2 0 0 = vR20_120 :=
  Dense.suffix (start := 120) (count := 8) qR20_128 pR20_120

private noncomputable def vR20_112 : Nat :=
  sevenBlock! R 2230 23 2 0 112 8 vR20_120

private theorem pR20_112 :
    Dense.pack ((R.drop 112).take 8) 2230 23 2 0 vR20_120 = vR20_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_112 : Dense.pack (R.drop 112) 2230 23 2 0 0 = vR20_112 :=
  Dense.suffix (start := 112) (count := 8) qR20_120 pR20_112

private noncomputable def vR20_104 : Nat :=
  sevenBlock! R 2230 23 2 0 104 8 vR20_112

private theorem pR20_104 :
    Dense.pack ((R.drop 104).take 8) 2230 23 2 0 vR20_112 = vR20_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_104 : Dense.pack (R.drop 104) 2230 23 2 0 0 = vR20_104 :=
  Dense.suffix (start := 104) (count := 8) qR20_112 pR20_104

private noncomputable def vR20_96 : Nat :=
  sevenBlock! R 2230 23 2 0 96 8 vR20_104

private theorem pR20_96 :
    Dense.pack ((R.drop 96).take 8) 2230 23 2 0 vR20_104 = vR20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_96 : Dense.pack (R.drop 96) 2230 23 2 0 0 = vR20_96 :=
  Dense.suffix (start := 96) (count := 8) qR20_104 pR20_96

private noncomputable def vR20_88 : Nat :=
  sevenBlock! R 2230 23 2 0 88 8 vR20_96

private theorem pR20_88 :
    Dense.pack ((R.drop 88).take 8) 2230 23 2 0 vR20_96 = vR20_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_88 : Dense.pack (R.drop 88) 2230 23 2 0 0 = vR20_88 :=
  Dense.suffix (start := 88) (count := 8) qR20_96 pR20_88

private noncomputable def vR20_80 : Nat :=
  sevenBlock! R 2230 23 2 0 80 8 vR20_88

private theorem pR20_80 :
    Dense.pack ((R.drop 80).take 8) 2230 23 2 0 vR20_88 = vR20_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_80 : Dense.pack (R.drop 80) 2230 23 2 0 0 = vR20_80 :=
  Dense.suffix (start := 80) (count := 8) qR20_88 pR20_80

private noncomputable def vR20_72 : Nat :=
  sevenBlock! R 2230 23 2 0 72 8 vR20_80

private theorem pR20_72 :
    Dense.pack ((R.drop 72).take 8) 2230 23 2 0 vR20_80 = vR20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_72 : Dense.pack (R.drop 72) 2230 23 2 0 0 = vR20_72 :=
  Dense.suffix (start := 72) (count := 8) qR20_80 pR20_72

private noncomputable def vR20_64 : Nat :=
  sevenBlock! R 2230 23 2 0 64 8 vR20_72

private theorem pR20_64 :
    Dense.pack ((R.drop 64).take 8) 2230 23 2 0 vR20_72 = vR20_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_64 : Dense.pack (R.drop 64) 2230 23 2 0 0 = vR20_64 :=
  Dense.suffix (start := 64) (count := 8) qR20_72 pR20_64

private noncomputable def vR20_56 : Nat :=
  sevenBlock! R 2230 23 2 0 56 8 vR20_64

private theorem pR20_56 :
    Dense.pack ((R.drop 56).take 8) 2230 23 2 0 vR20_64 = vR20_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_56 : Dense.pack (R.drop 56) 2230 23 2 0 0 = vR20_56 :=
  Dense.suffix (start := 56) (count := 8) qR20_64 pR20_56

private noncomputable def vR20_48 : Nat :=
  sevenBlock! R 2230 23 2 0 48 8 vR20_56

private theorem pR20_48 :
    Dense.pack ((R.drop 48).take 8) 2230 23 2 0 vR20_56 = vR20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_48 : Dense.pack (R.drop 48) 2230 23 2 0 0 = vR20_48 :=
  Dense.suffix (start := 48) (count := 8) qR20_56 pR20_48

private noncomputable def vR20_40 : Nat :=
  sevenBlock! R 2230 23 2 0 40 8 vR20_48

private theorem pR20_40 :
    Dense.pack ((R.drop 40).take 8) 2230 23 2 0 vR20_48 = vR20_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_40 : Dense.pack (R.drop 40) 2230 23 2 0 0 = vR20_40 :=
  Dense.suffix (start := 40) (count := 8) qR20_48 pR20_40

private noncomputable def vR20_32 : Nat :=
  sevenBlock! R 2230 23 2 0 32 8 vR20_40

private theorem pR20_32 :
    Dense.pack ((R.drop 32).take 8) 2230 23 2 0 vR20_40 = vR20_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_32 : Dense.pack (R.drop 32) 2230 23 2 0 0 = vR20_32 :=
  Dense.suffix (start := 32) (count := 8) qR20_40 pR20_32

private noncomputable def vR20_24 : Nat :=
  sevenBlock! R 2230 23 2 0 24 8 vR20_32

private theorem pR20_24 :
    Dense.pack ((R.drop 24).take 8) 2230 23 2 0 vR20_32 = vR20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_24 : Dense.pack (R.drop 24) 2230 23 2 0 0 = vR20_24 :=
  Dense.suffix (start := 24) (count := 8) qR20_32 pR20_24

private noncomputable def vR20_16 : Nat :=
  sevenBlock! R 2230 23 2 0 16 8 vR20_24

private theorem pR20_16 :
    Dense.pack ((R.drop 16).take 8) 2230 23 2 0 vR20_24 = vR20_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_16 : Dense.pack (R.drop 16) 2230 23 2 0 0 = vR20_16 :=
  Dense.suffix (start := 16) (count := 8) qR20_24 pR20_16

private noncomputable def vR20_8 : Nat :=
  sevenBlock! R 2230 23 2 0 8 8 vR20_16

private theorem pR20_8 :
    Dense.pack ((R.drop 8).take 8) 2230 23 2 0 vR20_16 = vR20_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_8 : Dense.pack (R.drop 8) 2230 23 2 0 0 = vR20_8 :=
  Dense.suffix (start := 8) (count := 8) qR20_16 pR20_8

private theorem pR20_0 :
    Dense.pack (R.take 8) 2230 23 2 0 vR20_8 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR20_0 : Dense.pack R 2230 23 2 0 0 = result20 :=
  Dense.first (count := 8) qR20_8 pR20_0

private theorem check20 : Dense.widePack L 2230 23 2 0 0 = Dense.widePack R 2230 23 2 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL20_0,qR20_0]

private noncomputable def vL21_128 : Nat :=
  sevenBlock! L 2230 30 2 1 128 5 0

private theorem qL21_128 : Dense.pack (L.drop 128) 2230 30 2 1 0 = vL21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL21_120 : Nat :=
  sevenBlock! L 2230 30 2 1 120 8 vL21_128

private theorem pL21_120 :
    Dense.pack ((L.drop 120).take 8) 2230 30 2 1 vL21_128 = vL21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_120 : Dense.pack (L.drop 120) 2230 30 2 1 0 = vL21_120 :=
  Dense.suffix (start := 120) (count := 8) qL21_128 pL21_120

private noncomputable def vL21_112 : Nat :=
  sevenBlock! L 2230 30 2 1 112 8 vL21_120

private theorem pL21_112 :
    Dense.pack ((L.drop 112).take 8) 2230 30 2 1 vL21_120 = vL21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_112 : Dense.pack (L.drop 112) 2230 30 2 1 0 = vL21_112 :=
  Dense.suffix (start := 112) (count := 8) qL21_120 pL21_112

private noncomputable def vL21_104 : Nat :=
  sevenBlock! L 2230 30 2 1 104 8 vL21_112

private theorem pL21_104 :
    Dense.pack ((L.drop 104).take 8) 2230 30 2 1 vL21_112 = vL21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_104 : Dense.pack (L.drop 104) 2230 30 2 1 0 = vL21_104 :=
  Dense.suffix (start := 104) (count := 8) qL21_112 pL21_104

private noncomputable def vL21_96 : Nat :=
  sevenBlock! L 2230 30 2 1 96 8 vL21_104

private theorem pL21_96 :
    Dense.pack ((L.drop 96).take 8) 2230 30 2 1 vL21_104 = vL21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_96 : Dense.pack (L.drop 96) 2230 30 2 1 0 = vL21_96 :=
  Dense.suffix (start := 96) (count := 8) qL21_104 pL21_96

private noncomputable def vL21_88 : Nat :=
  sevenBlock! L 2230 30 2 1 88 8 vL21_96

private theorem pL21_88 :
    Dense.pack ((L.drop 88).take 8) 2230 30 2 1 vL21_96 = vL21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_88 : Dense.pack (L.drop 88) 2230 30 2 1 0 = vL21_88 :=
  Dense.suffix (start := 88) (count := 8) qL21_96 pL21_88

private noncomputable def vL21_80 : Nat :=
  sevenBlock! L 2230 30 2 1 80 8 vL21_88

private theorem pL21_80 :
    Dense.pack ((L.drop 80).take 8) 2230 30 2 1 vL21_88 = vL21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_80 : Dense.pack (L.drop 80) 2230 30 2 1 0 = vL21_80 :=
  Dense.suffix (start := 80) (count := 8) qL21_88 pL21_80

private noncomputable def vL21_72 : Nat :=
  sevenBlock! L 2230 30 2 1 72 8 vL21_80

private theorem pL21_72 :
    Dense.pack ((L.drop 72).take 8) 2230 30 2 1 vL21_80 = vL21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_72 : Dense.pack (L.drop 72) 2230 30 2 1 0 = vL21_72 :=
  Dense.suffix (start := 72) (count := 8) qL21_80 pL21_72

private noncomputable def vL21_64 : Nat :=
  sevenBlock! L 2230 30 2 1 64 8 vL21_72

private theorem pL21_64 :
    Dense.pack ((L.drop 64).take 8) 2230 30 2 1 vL21_72 = vL21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_64 : Dense.pack (L.drop 64) 2230 30 2 1 0 = vL21_64 :=
  Dense.suffix (start := 64) (count := 8) qL21_72 pL21_64

private noncomputable def vL21_56 : Nat :=
  sevenBlock! L 2230 30 2 1 56 8 vL21_64

private theorem pL21_56 :
    Dense.pack ((L.drop 56).take 8) 2230 30 2 1 vL21_64 = vL21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_56 : Dense.pack (L.drop 56) 2230 30 2 1 0 = vL21_56 :=
  Dense.suffix (start := 56) (count := 8) qL21_64 pL21_56

private noncomputable def vL21_48 : Nat :=
  sevenBlock! L 2230 30 2 1 48 8 vL21_56

private theorem pL21_48 :
    Dense.pack ((L.drop 48).take 8) 2230 30 2 1 vL21_56 = vL21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_48 : Dense.pack (L.drop 48) 2230 30 2 1 0 = vL21_48 :=
  Dense.suffix (start := 48) (count := 8) qL21_56 pL21_48

private noncomputable def vL21_40 : Nat :=
  sevenBlock! L 2230 30 2 1 40 8 vL21_48

private theorem pL21_40 :
    Dense.pack ((L.drop 40).take 8) 2230 30 2 1 vL21_48 = vL21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_40 : Dense.pack (L.drop 40) 2230 30 2 1 0 = vL21_40 :=
  Dense.suffix (start := 40) (count := 8) qL21_48 pL21_40

private noncomputable def vL21_32 : Nat :=
  sevenBlock! L 2230 30 2 1 32 8 vL21_40

private theorem pL21_32 :
    Dense.pack ((L.drop 32).take 8) 2230 30 2 1 vL21_40 = vL21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_32 : Dense.pack (L.drop 32) 2230 30 2 1 0 = vL21_32 :=
  Dense.suffix (start := 32) (count := 8) qL21_40 pL21_32

private noncomputable def vL21_24 : Nat :=
  sevenBlock! L 2230 30 2 1 24 8 vL21_32

private theorem pL21_24 :
    Dense.pack ((L.drop 24).take 8) 2230 30 2 1 vL21_32 = vL21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_24 : Dense.pack (L.drop 24) 2230 30 2 1 0 = vL21_24 :=
  Dense.suffix (start := 24) (count := 8) qL21_32 pL21_24

private noncomputable def vL21_16 : Nat :=
  sevenBlock! L 2230 30 2 1 16 8 vL21_24

private theorem pL21_16 :
    Dense.pack ((L.drop 16).take 8) 2230 30 2 1 vL21_24 = vL21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_16 : Dense.pack (L.drop 16) 2230 30 2 1 0 = vL21_16 :=
  Dense.suffix (start := 16) (count := 8) qL21_24 pL21_16

private noncomputable def vL21_8 : Nat :=
  sevenBlock! L 2230 30 2 1 8 8 vL21_16

private theorem pL21_8 :
    Dense.pack ((L.drop 8).take 8) 2230 30 2 1 vL21_16 = vL21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_8 : Dense.pack (L.drop 8) 2230 30 2 1 0 = vL21_8 :=
  Dense.suffix (start := 8) (count := 8) qL21_16 pL21_8

private noncomputable def result21 : Nat :=
  sevenBlock! L 2230 30 2 1 0 8 vL21_8

private theorem pL21_0 :
    Dense.pack (L.take 8) 2230 30 2 1 vL21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL21_0 : Dense.pack L 2230 30 2 1 0 = result21 :=
  Dense.first (count := 8) qL21_8 pL21_0

private noncomputable def vR21_128 : Nat :=
  sevenBlock! R 2230 30 2 1 128 5 0

private theorem qR21_128 : Dense.pack (R.drop 128) 2230 30 2 1 0 = vR21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR21_120 : Nat :=
  sevenBlock! R 2230 30 2 1 120 8 vR21_128

private theorem pR21_120 :
    Dense.pack ((R.drop 120).take 8) 2230 30 2 1 vR21_128 = vR21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_120 : Dense.pack (R.drop 120) 2230 30 2 1 0 = vR21_120 :=
  Dense.suffix (start := 120) (count := 8) qR21_128 pR21_120

private noncomputable def vR21_112 : Nat :=
  sevenBlock! R 2230 30 2 1 112 8 vR21_120

private theorem pR21_112 :
    Dense.pack ((R.drop 112).take 8) 2230 30 2 1 vR21_120 = vR21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_112 : Dense.pack (R.drop 112) 2230 30 2 1 0 = vR21_112 :=
  Dense.suffix (start := 112) (count := 8) qR21_120 pR21_112

private noncomputable def vR21_104 : Nat :=
  sevenBlock! R 2230 30 2 1 104 8 vR21_112

private theorem pR21_104 :
    Dense.pack ((R.drop 104).take 8) 2230 30 2 1 vR21_112 = vR21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_104 : Dense.pack (R.drop 104) 2230 30 2 1 0 = vR21_104 :=
  Dense.suffix (start := 104) (count := 8) qR21_112 pR21_104

private noncomputable def vR21_96 : Nat :=
  sevenBlock! R 2230 30 2 1 96 8 vR21_104

private theorem pR21_96 :
    Dense.pack ((R.drop 96).take 8) 2230 30 2 1 vR21_104 = vR21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_96 : Dense.pack (R.drop 96) 2230 30 2 1 0 = vR21_96 :=
  Dense.suffix (start := 96) (count := 8) qR21_104 pR21_96

private noncomputable def vR21_88 : Nat :=
  sevenBlock! R 2230 30 2 1 88 8 vR21_96

private theorem pR21_88 :
    Dense.pack ((R.drop 88).take 8) 2230 30 2 1 vR21_96 = vR21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_88 : Dense.pack (R.drop 88) 2230 30 2 1 0 = vR21_88 :=
  Dense.suffix (start := 88) (count := 8) qR21_96 pR21_88

private noncomputable def vR21_80 : Nat :=
  sevenBlock! R 2230 30 2 1 80 8 vR21_88

private theorem pR21_80 :
    Dense.pack ((R.drop 80).take 8) 2230 30 2 1 vR21_88 = vR21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_80 : Dense.pack (R.drop 80) 2230 30 2 1 0 = vR21_80 :=
  Dense.suffix (start := 80) (count := 8) qR21_88 pR21_80

private noncomputable def vR21_72 : Nat :=
  sevenBlock! R 2230 30 2 1 72 8 vR21_80

private theorem pR21_72 :
    Dense.pack ((R.drop 72).take 8) 2230 30 2 1 vR21_80 = vR21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_72 : Dense.pack (R.drop 72) 2230 30 2 1 0 = vR21_72 :=
  Dense.suffix (start := 72) (count := 8) qR21_80 pR21_72

private noncomputable def vR21_64 : Nat :=
  sevenBlock! R 2230 30 2 1 64 8 vR21_72

private theorem pR21_64 :
    Dense.pack ((R.drop 64).take 8) 2230 30 2 1 vR21_72 = vR21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_64 : Dense.pack (R.drop 64) 2230 30 2 1 0 = vR21_64 :=
  Dense.suffix (start := 64) (count := 8) qR21_72 pR21_64

private noncomputable def vR21_56 : Nat :=
  sevenBlock! R 2230 30 2 1 56 8 vR21_64

private theorem pR21_56 :
    Dense.pack ((R.drop 56).take 8) 2230 30 2 1 vR21_64 = vR21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_56 : Dense.pack (R.drop 56) 2230 30 2 1 0 = vR21_56 :=
  Dense.suffix (start := 56) (count := 8) qR21_64 pR21_56

private noncomputable def vR21_48 : Nat :=
  sevenBlock! R 2230 30 2 1 48 8 vR21_56

private theorem pR21_48 :
    Dense.pack ((R.drop 48).take 8) 2230 30 2 1 vR21_56 = vR21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_48 : Dense.pack (R.drop 48) 2230 30 2 1 0 = vR21_48 :=
  Dense.suffix (start := 48) (count := 8) qR21_56 pR21_48

private noncomputable def vR21_40 : Nat :=
  sevenBlock! R 2230 30 2 1 40 8 vR21_48

private theorem pR21_40 :
    Dense.pack ((R.drop 40).take 8) 2230 30 2 1 vR21_48 = vR21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_40 : Dense.pack (R.drop 40) 2230 30 2 1 0 = vR21_40 :=
  Dense.suffix (start := 40) (count := 8) qR21_48 pR21_40

private noncomputable def vR21_32 : Nat :=
  sevenBlock! R 2230 30 2 1 32 8 vR21_40

private theorem pR21_32 :
    Dense.pack ((R.drop 32).take 8) 2230 30 2 1 vR21_40 = vR21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_32 : Dense.pack (R.drop 32) 2230 30 2 1 0 = vR21_32 :=
  Dense.suffix (start := 32) (count := 8) qR21_40 pR21_32

private noncomputable def vR21_24 : Nat :=
  sevenBlock! R 2230 30 2 1 24 8 vR21_32

private theorem pR21_24 :
    Dense.pack ((R.drop 24).take 8) 2230 30 2 1 vR21_32 = vR21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_24 : Dense.pack (R.drop 24) 2230 30 2 1 0 = vR21_24 :=
  Dense.suffix (start := 24) (count := 8) qR21_32 pR21_24

private noncomputable def vR21_16 : Nat :=
  sevenBlock! R 2230 30 2 1 16 8 vR21_24

private theorem pR21_16 :
    Dense.pack ((R.drop 16).take 8) 2230 30 2 1 vR21_24 = vR21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_16 : Dense.pack (R.drop 16) 2230 30 2 1 0 = vR21_16 :=
  Dense.suffix (start := 16) (count := 8) qR21_24 pR21_16

private noncomputable def vR21_8 : Nat :=
  sevenBlock! R 2230 30 2 1 8 8 vR21_16

private theorem pR21_8 :
    Dense.pack ((R.drop 8).take 8) 2230 30 2 1 vR21_16 = vR21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_8 : Dense.pack (R.drop 8) 2230 30 2 1 0 = vR21_8 :=
  Dense.suffix (start := 8) (count := 8) qR21_16 pR21_8

private theorem pR21_0 :
    Dense.pack (R.take 8) 2230 30 2 1 vR21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR21_0 : Dense.pack R 2230 30 2 1 0 = result21 :=
  Dense.first (count := 8) qR21_8 pR21_0

private theorem check21 : Dense.widePack L 2230 30 2 1 0 = Dense.widePack R 2230 30 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL21_0,qR21_0]

private noncomputable def vL22_132 : Nat :=
  sevenBlock! L 2230 18 2 2 132 1 0

private theorem qL22_132 : Dense.pack (L.drop 132) 2230 18 2 2 0 = vL22_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL22_120 : Nat :=
  sevenBlock! L 2230 18 2 2 120 12 vL22_132

private theorem pL22_120 :
    Dense.pack ((L.drop 120).take 12) 2230 18 2 2 vL22_132 = vL22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_120 : Dense.pack (L.drop 120) 2230 18 2 2 0 = vL22_120 :=
  Dense.suffix (start := 120) (count := 12) qL22_132 pL22_120

private noncomputable def vL22_108 : Nat :=
  sevenBlock! L 2230 18 2 2 108 12 vL22_120

private theorem pL22_108 :
    Dense.pack ((L.drop 108).take 12) 2230 18 2 2 vL22_120 = vL22_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_108 : Dense.pack (L.drop 108) 2230 18 2 2 0 = vL22_108 :=
  Dense.suffix (start := 108) (count := 12) qL22_120 pL22_108

private noncomputable def vL22_96 : Nat :=
  sevenBlock! L 2230 18 2 2 96 12 vL22_108

private theorem pL22_96 :
    Dense.pack ((L.drop 96).take 12) 2230 18 2 2 vL22_108 = vL22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_96 : Dense.pack (L.drop 96) 2230 18 2 2 0 = vL22_96 :=
  Dense.suffix (start := 96) (count := 12) qL22_108 pL22_96

private noncomputable def vL22_84 : Nat :=
  sevenBlock! L 2230 18 2 2 84 12 vL22_96

private theorem pL22_84 :
    Dense.pack ((L.drop 84).take 12) 2230 18 2 2 vL22_96 = vL22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_84 : Dense.pack (L.drop 84) 2230 18 2 2 0 = vL22_84 :=
  Dense.suffix (start := 84) (count := 12) qL22_96 pL22_84

private noncomputable def vL22_72 : Nat :=
  sevenBlock! L 2230 18 2 2 72 12 vL22_84

private theorem pL22_72 :
    Dense.pack ((L.drop 72).take 12) 2230 18 2 2 vL22_84 = vL22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_72 : Dense.pack (L.drop 72) 2230 18 2 2 0 = vL22_72 :=
  Dense.suffix (start := 72) (count := 12) qL22_84 pL22_72

private noncomputable def vL22_60 : Nat :=
  sevenBlock! L 2230 18 2 2 60 12 vL22_72

private theorem pL22_60 :
    Dense.pack ((L.drop 60).take 12) 2230 18 2 2 vL22_72 = vL22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_60 : Dense.pack (L.drop 60) 2230 18 2 2 0 = vL22_60 :=
  Dense.suffix (start := 60) (count := 12) qL22_72 pL22_60

private noncomputable def vL22_48 : Nat :=
  sevenBlock! L 2230 18 2 2 48 12 vL22_60

private theorem pL22_48 :
    Dense.pack ((L.drop 48).take 12) 2230 18 2 2 vL22_60 = vL22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_48 : Dense.pack (L.drop 48) 2230 18 2 2 0 = vL22_48 :=
  Dense.suffix (start := 48) (count := 12) qL22_60 pL22_48

private noncomputable def vL22_36 : Nat :=
  sevenBlock! L 2230 18 2 2 36 12 vL22_48

private theorem pL22_36 :
    Dense.pack ((L.drop 36).take 12) 2230 18 2 2 vL22_48 = vL22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_36 : Dense.pack (L.drop 36) 2230 18 2 2 0 = vL22_36 :=
  Dense.suffix (start := 36) (count := 12) qL22_48 pL22_36

private noncomputable def vL22_24 : Nat :=
  sevenBlock! L 2230 18 2 2 24 12 vL22_36

private theorem pL22_24 :
    Dense.pack ((L.drop 24).take 12) 2230 18 2 2 vL22_36 = vL22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_24 : Dense.pack (L.drop 24) 2230 18 2 2 0 = vL22_24 :=
  Dense.suffix (start := 24) (count := 12) qL22_36 pL22_24

private noncomputable def vL22_12 : Nat :=
  sevenBlock! L 2230 18 2 2 12 12 vL22_24

private theorem pL22_12 :
    Dense.pack ((L.drop 12).take 12) 2230 18 2 2 vL22_24 = vL22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_12 : Dense.pack (L.drop 12) 2230 18 2 2 0 = vL22_12 :=
  Dense.suffix (start := 12) (count := 12) qL22_24 pL22_12

private noncomputable def result22 : Nat :=
  sevenBlock! L 2230 18 2 2 0 12 vL22_12

private theorem pL22_0 :
    Dense.pack (L.take 12) 2230 18 2 2 vL22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL22_0 : Dense.pack L 2230 18 2 2 0 = result22 :=
  Dense.first (count := 12) qL22_12 pL22_0

private noncomputable def vR22_132 : Nat :=
  sevenBlock! R 2230 18 2 2 132 1 0

private theorem qR22_132 : Dense.pack (R.drop 132) 2230 18 2 2 0 = vR22_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR22_120 : Nat :=
  sevenBlock! R 2230 18 2 2 120 12 vR22_132

private theorem pR22_120 :
    Dense.pack ((R.drop 120).take 12) 2230 18 2 2 vR22_132 = vR22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_120 : Dense.pack (R.drop 120) 2230 18 2 2 0 = vR22_120 :=
  Dense.suffix (start := 120) (count := 12) qR22_132 pR22_120

private noncomputable def vR22_108 : Nat :=
  sevenBlock! R 2230 18 2 2 108 12 vR22_120

private theorem pR22_108 :
    Dense.pack ((R.drop 108).take 12) 2230 18 2 2 vR22_120 = vR22_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_108 : Dense.pack (R.drop 108) 2230 18 2 2 0 = vR22_108 :=
  Dense.suffix (start := 108) (count := 12) qR22_120 pR22_108

private noncomputable def vR22_96 : Nat :=
  sevenBlock! R 2230 18 2 2 96 12 vR22_108

private theorem pR22_96 :
    Dense.pack ((R.drop 96).take 12) 2230 18 2 2 vR22_108 = vR22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_96 : Dense.pack (R.drop 96) 2230 18 2 2 0 = vR22_96 :=
  Dense.suffix (start := 96) (count := 12) qR22_108 pR22_96

private noncomputable def vR22_84 : Nat :=
  sevenBlock! R 2230 18 2 2 84 12 vR22_96

private theorem pR22_84 :
    Dense.pack ((R.drop 84).take 12) 2230 18 2 2 vR22_96 = vR22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_84 : Dense.pack (R.drop 84) 2230 18 2 2 0 = vR22_84 :=
  Dense.suffix (start := 84) (count := 12) qR22_96 pR22_84

private noncomputable def vR22_72 : Nat :=
  sevenBlock! R 2230 18 2 2 72 12 vR22_84

private theorem pR22_72 :
    Dense.pack ((R.drop 72).take 12) 2230 18 2 2 vR22_84 = vR22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_72 : Dense.pack (R.drop 72) 2230 18 2 2 0 = vR22_72 :=
  Dense.suffix (start := 72) (count := 12) qR22_84 pR22_72

private noncomputable def vR22_60 : Nat :=
  sevenBlock! R 2230 18 2 2 60 12 vR22_72

private theorem pR22_60 :
    Dense.pack ((R.drop 60).take 12) 2230 18 2 2 vR22_72 = vR22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_60 : Dense.pack (R.drop 60) 2230 18 2 2 0 = vR22_60 :=
  Dense.suffix (start := 60) (count := 12) qR22_72 pR22_60

private noncomputable def vR22_48 : Nat :=
  sevenBlock! R 2230 18 2 2 48 12 vR22_60

private theorem pR22_48 :
    Dense.pack ((R.drop 48).take 12) 2230 18 2 2 vR22_60 = vR22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_48 : Dense.pack (R.drop 48) 2230 18 2 2 0 = vR22_48 :=
  Dense.suffix (start := 48) (count := 12) qR22_60 pR22_48

private noncomputable def vR22_36 : Nat :=
  sevenBlock! R 2230 18 2 2 36 12 vR22_48

private theorem pR22_36 :
    Dense.pack ((R.drop 36).take 12) 2230 18 2 2 vR22_48 = vR22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_36 : Dense.pack (R.drop 36) 2230 18 2 2 0 = vR22_36 :=
  Dense.suffix (start := 36) (count := 12) qR22_48 pR22_36

private noncomputable def vR22_24 : Nat :=
  sevenBlock! R 2230 18 2 2 24 12 vR22_36

private theorem pR22_24 :
    Dense.pack ((R.drop 24).take 12) 2230 18 2 2 vR22_36 = vR22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_24 : Dense.pack (R.drop 24) 2230 18 2 2 0 = vR22_24 :=
  Dense.suffix (start := 24) (count := 12) qR22_36 pR22_24

private noncomputable def vR22_12 : Nat :=
  sevenBlock! R 2230 18 2 2 12 12 vR22_24

private theorem pR22_12 :
    Dense.pack ((R.drop 12).take 12) 2230 18 2 2 vR22_24 = vR22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_12 : Dense.pack (R.drop 12) 2230 18 2 2 0 = vR22_12 :=
  Dense.suffix (start := 12) (count := 12) qR22_24 pR22_12

private theorem pR22_0 :
    Dense.pack (R.take 12) 2230 18 2 2 vR22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR22_0 : Dense.pack R 2230 18 2 2 0 = result22 :=
  Dense.first (count := 12) qR22_12 pR22_0

private theorem check22 : Dense.widePack L 2230 18 2 2 0 = Dense.widePack R 2230 18 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL22_0,qR22_0]

private noncomputable def vL23_132 : Nat :=
  sevenBlock! L 2230 20 2 3 132 1 0

private theorem qL23_132 : Dense.pack (L.drop 132) 2230 20 2 3 0 = vL23_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL23_120 : Nat :=
  sevenBlock! L 2230 20 2 3 120 12 vL23_132

private theorem pL23_120 :
    Dense.pack ((L.drop 120).take 12) 2230 20 2 3 vL23_132 = vL23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_120 : Dense.pack (L.drop 120) 2230 20 2 3 0 = vL23_120 :=
  Dense.suffix (start := 120) (count := 12) qL23_132 pL23_120

private noncomputable def vL23_108 : Nat :=
  sevenBlock! L 2230 20 2 3 108 12 vL23_120

private theorem pL23_108 :
    Dense.pack ((L.drop 108).take 12) 2230 20 2 3 vL23_120 = vL23_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_108 : Dense.pack (L.drop 108) 2230 20 2 3 0 = vL23_108 :=
  Dense.suffix (start := 108) (count := 12) qL23_120 pL23_108

private noncomputable def vL23_96 : Nat :=
  sevenBlock! L 2230 20 2 3 96 12 vL23_108

private theorem pL23_96 :
    Dense.pack ((L.drop 96).take 12) 2230 20 2 3 vL23_108 = vL23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_96 : Dense.pack (L.drop 96) 2230 20 2 3 0 = vL23_96 :=
  Dense.suffix (start := 96) (count := 12) qL23_108 pL23_96

private noncomputable def vL23_84 : Nat :=
  sevenBlock! L 2230 20 2 3 84 12 vL23_96

private theorem pL23_84 :
    Dense.pack ((L.drop 84).take 12) 2230 20 2 3 vL23_96 = vL23_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_84 : Dense.pack (L.drop 84) 2230 20 2 3 0 = vL23_84 :=
  Dense.suffix (start := 84) (count := 12) qL23_96 pL23_84

private noncomputable def vL23_72 : Nat :=
  sevenBlock! L 2230 20 2 3 72 12 vL23_84

private theorem pL23_72 :
    Dense.pack ((L.drop 72).take 12) 2230 20 2 3 vL23_84 = vL23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_72 : Dense.pack (L.drop 72) 2230 20 2 3 0 = vL23_72 :=
  Dense.suffix (start := 72) (count := 12) qL23_84 pL23_72

private noncomputable def vL23_60 : Nat :=
  sevenBlock! L 2230 20 2 3 60 12 vL23_72

private theorem pL23_60 :
    Dense.pack ((L.drop 60).take 12) 2230 20 2 3 vL23_72 = vL23_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_60 : Dense.pack (L.drop 60) 2230 20 2 3 0 = vL23_60 :=
  Dense.suffix (start := 60) (count := 12) qL23_72 pL23_60

private noncomputable def vL23_48 : Nat :=
  sevenBlock! L 2230 20 2 3 48 12 vL23_60

private theorem pL23_48 :
    Dense.pack ((L.drop 48).take 12) 2230 20 2 3 vL23_60 = vL23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_48 : Dense.pack (L.drop 48) 2230 20 2 3 0 = vL23_48 :=
  Dense.suffix (start := 48) (count := 12) qL23_60 pL23_48

private noncomputable def vL23_36 : Nat :=
  sevenBlock! L 2230 20 2 3 36 12 vL23_48

private theorem pL23_36 :
    Dense.pack ((L.drop 36).take 12) 2230 20 2 3 vL23_48 = vL23_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_36 : Dense.pack (L.drop 36) 2230 20 2 3 0 = vL23_36 :=
  Dense.suffix (start := 36) (count := 12) qL23_48 pL23_36

private noncomputable def vL23_24 : Nat :=
  sevenBlock! L 2230 20 2 3 24 12 vL23_36

private theorem pL23_24 :
    Dense.pack ((L.drop 24).take 12) 2230 20 2 3 vL23_36 = vL23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_24 : Dense.pack (L.drop 24) 2230 20 2 3 0 = vL23_24 :=
  Dense.suffix (start := 24) (count := 12) qL23_36 pL23_24

private noncomputable def vL23_12 : Nat :=
  sevenBlock! L 2230 20 2 3 12 12 vL23_24

private theorem pL23_12 :
    Dense.pack ((L.drop 12).take 12) 2230 20 2 3 vL23_24 = vL23_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_12 : Dense.pack (L.drop 12) 2230 20 2 3 0 = vL23_12 :=
  Dense.suffix (start := 12) (count := 12) qL23_24 pL23_12

private noncomputable def result23 : Nat :=
  sevenBlock! L 2230 20 2 3 0 12 vL23_12

private theorem pL23_0 :
    Dense.pack (L.take 12) 2230 20 2 3 vL23_12 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL23_0 : Dense.pack L 2230 20 2 3 0 = result23 :=
  Dense.first (count := 12) qL23_12 pL23_0

private noncomputable def vR23_132 : Nat :=
  sevenBlock! R 2230 20 2 3 132 1 0

private theorem qR23_132 : Dense.pack (R.drop 132) 2230 20 2 3 0 = vR23_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR23_120 : Nat :=
  sevenBlock! R 2230 20 2 3 120 12 vR23_132

private theorem pR23_120 :
    Dense.pack ((R.drop 120).take 12) 2230 20 2 3 vR23_132 = vR23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_120 : Dense.pack (R.drop 120) 2230 20 2 3 0 = vR23_120 :=
  Dense.suffix (start := 120) (count := 12) qR23_132 pR23_120

private noncomputable def vR23_108 : Nat :=
  sevenBlock! R 2230 20 2 3 108 12 vR23_120

private theorem pR23_108 :
    Dense.pack ((R.drop 108).take 12) 2230 20 2 3 vR23_120 = vR23_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_108 : Dense.pack (R.drop 108) 2230 20 2 3 0 = vR23_108 :=
  Dense.suffix (start := 108) (count := 12) qR23_120 pR23_108

private noncomputable def vR23_96 : Nat :=
  sevenBlock! R 2230 20 2 3 96 12 vR23_108

private theorem pR23_96 :
    Dense.pack ((R.drop 96).take 12) 2230 20 2 3 vR23_108 = vR23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_96 : Dense.pack (R.drop 96) 2230 20 2 3 0 = vR23_96 :=
  Dense.suffix (start := 96) (count := 12) qR23_108 pR23_96

private noncomputable def vR23_84 : Nat :=
  sevenBlock! R 2230 20 2 3 84 12 vR23_96

private theorem pR23_84 :
    Dense.pack ((R.drop 84).take 12) 2230 20 2 3 vR23_96 = vR23_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_84 : Dense.pack (R.drop 84) 2230 20 2 3 0 = vR23_84 :=
  Dense.suffix (start := 84) (count := 12) qR23_96 pR23_84

private noncomputable def vR23_72 : Nat :=
  sevenBlock! R 2230 20 2 3 72 12 vR23_84

private theorem pR23_72 :
    Dense.pack ((R.drop 72).take 12) 2230 20 2 3 vR23_84 = vR23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_72 : Dense.pack (R.drop 72) 2230 20 2 3 0 = vR23_72 :=
  Dense.suffix (start := 72) (count := 12) qR23_84 pR23_72

private noncomputable def vR23_60 : Nat :=
  sevenBlock! R 2230 20 2 3 60 12 vR23_72

private theorem pR23_60 :
    Dense.pack ((R.drop 60).take 12) 2230 20 2 3 vR23_72 = vR23_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_60 : Dense.pack (R.drop 60) 2230 20 2 3 0 = vR23_60 :=
  Dense.suffix (start := 60) (count := 12) qR23_72 pR23_60

private noncomputable def vR23_48 : Nat :=
  sevenBlock! R 2230 20 2 3 48 12 vR23_60

private theorem pR23_48 :
    Dense.pack ((R.drop 48).take 12) 2230 20 2 3 vR23_60 = vR23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_48 : Dense.pack (R.drop 48) 2230 20 2 3 0 = vR23_48 :=
  Dense.suffix (start := 48) (count := 12) qR23_60 pR23_48

private noncomputable def vR23_36 : Nat :=
  sevenBlock! R 2230 20 2 3 36 12 vR23_48

private theorem pR23_36 :
    Dense.pack ((R.drop 36).take 12) 2230 20 2 3 vR23_48 = vR23_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_36 : Dense.pack (R.drop 36) 2230 20 2 3 0 = vR23_36 :=
  Dense.suffix (start := 36) (count := 12) qR23_48 pR23_36

private noncomputable def vR23_24 : Nat :=
  sevenBlock! R 2230 20 2 3 24 12 vR23_36

private theorem pR23_24 :
    Dense.pack ((R.drop 24).take 12) 2230 20 2 3 vR23_36 = vR23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_24 : Dense.pack (R.drop 24) 2230 20 2 3 0 = vR23_24 :=
  Dense.suffix (start := 24) (count := 12) qR23_36 pR23_24

private noncomputable def vR23_12 : Nat :=
  sevenBlock! R 2230 20 2 3 12 12 vR23_24

private theorem pR23_12 :
    Dense.pack ((R.drop 12).take 12) 2230 20 2 3 vR23_24 = vR23_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_12 : Dense.pack (R.drop 12) 2230 20 2 3 0 = vR23_12 :=
  Dense.suffix (start := 12) (count := 12) qR23_24 pR23_12

private theorem pR23_0 :
    Dense.pack (R.take 12) 2230 20 2 3 vR23_12 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR23_0 : Dense.pack R 2230 20 2 3 0 = result23 :=
  Dense.first (count := 12) qR23_12 pR23_0

private theorem check23 : Dense.widePack L 2230 20 2 3 0 = Dense.widePack R 2230 20 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL23_0,qR23_0]

private noncomputable def vL24_132 : Nat :=
  sevenBlock! L 2230 18 2 4 132 1 0

private theorem qL24_132 : Dense.pack (L.drop 132) 2230 18 2 4 0 = vL24_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL24_120 : Nat :=
  sevenBlock! L 2230 18 2 4 120 12 vL24_132

private theorem pL24_120 :
    Dense.pack ((L.drop 120).take 12) 2230 18 2 4 vL24_132 = vL24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_120 : Dense.pack (L.drop 120) 2230 18 2 4 0 = vL24_120 :=
  Dense.suffix (start := 120) (count := 12) qL24_132 pL24_120

private noncomputable def vL24_108 : Nat :=
  sevenBlock! L 2230 18 2 4 108 12 vL24_120

private theorem pL24_108 :
    Dense.pack ((L.drop 108).take 12) 2230 18 2 4 vL24_120 = vL24_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_108 : Dense.pack (L.drop 108) 2230 18 2 4 0 = vL24_108 :=
  Dense.suffix (start := 108) (count := 12) qL24_120 pL24_108

private noncomputable def vL24_96 : Nat :=
  sevenBlock! L 2230 18 2 4 96 12 vL24_108

private theorem pL24_96 :
    Dense.pack ((L.drop 96).take 12) 2230 18 2 4 vL24_108 = vL24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_96 : Dense.pack (L.drop 96) 2230 18 2 4 0 = vL24_96 :=
  Dense.suffix (start := 96) (count := 12) qL24_108 pL24_96

private noncomputable def vL24_84 : Nat :=
  sevenBlock! L 2230 18 2 4 84 12 vL24_96

private theorem pL24_84 :
    Dense.pack ((L.drop 84).take 12) 2230 18 2 4 vL24_96 = vL24_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_84 : Dense.pack (L.drop 84) 2230 18 2 4 0 = vL24_84 :=
  Dense.suffix (start := 84) (count := 12) qL24_96 pL24_84

private noncomputable def vL24_72 : Nat :=
  sevenBlock! L 2230 18 2 4 72 12 vL24_84

private theorem pL24_72 :
    Dense.pack ((L.drop 72).take 12) 2230 18 2 4 vL24_84 = vL24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_72 : Dense.pack (L.drop 72) 2230 18 2 4 0 = vL24_72 :=
  Dense.suffix (start := 72) (count := 12) qL24_84 pL24_72

private noncomputable def vL24_60 : Nat :=
  sevenBlock! L 2230 18 2 4 60 12 vL24_72

private theorem pL24_60 :
    Dense.pack ((L.drop 60).take 12) 2230 18 2 4 vL24_72 = vL24_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_60 : Dense.pack (L.drop 60) 2230 18 2 4 0 = vL24_60 :=
  Dense.suffix (start := 60) (count := 12) qL24_72 pL24_60

private noncomputable def vL24_48 : Nat :=
  sevenBlock! L 2230 18 2 4 48 12 vL24_60

private theorem pL24_48 :
    Dense.pack ((L.drop 48).take 12) 2230 18 2 4 vL24_60 = vL24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_48 : Dense.pack (L.drop 48) 2230 18 2 4 0 = vL24_48 :=
  Dense.suffix (start := 48) (count := 12) qL24_60 pL24_48

private noncomputable def vL24_36 : Nat :=
  sevenBlock! L 2230 18 2 4 36 12 vL24_48

private theorem pL24_36 :
    Dense.pack ((L.drop 36).take 12) 2230 18 2 4 vL24_48 = vL24_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_36 : Dense.pack (L.drop 36) 2230 18 2 4 0 = vL24_36 :=
  Dense.suffix (start := 36) (count := 12) qL24_48 pL24_36

private noncomputable def vL24_24 : Nat :=
  sevenBlock! L 2230 18 2 4 24 12 vL24_36

private theorem pL24_24 :
    Dense.pack ((L.drop 24).take 12) 2230 18 2 4 vL24_36 = vL24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_24 : Dense.pack (L.drop 24) 2230 18 2 4 0 = vL24_24 :=
  Dense.suffix (start := 24) (count := 12) qL24_36 pL24_24

private noncomputable def vL24_12 : Nat :=
  sevenBlock! L 2230 18 2 4 12 12 vL24_24

private theorem pL24_12 :
    Dense.pack ((L.drop 12).take 12) 2230 18 2 4 vL24_24 = vL24_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_12 : Dense.pack (L.drop 12) 2230 18 2 4 0 = vL24_12 :=
  Dense.suffix (start := 12) (count := 12) qL24_24 pL24_12

private noncomputable def result24 : Nat :=
  sevenBlock! L 2230 18 2 4 0 12 vL24_12

private theorem pL24_0 :
    Dense.pack (L.take 12) 2230 18 2 4 vL24_12 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL24_0 : Dense.pack L 2230 18 2 4 0 = result24 :=
  Dense.first (count := 12) qL24_12 pL24_0

private noncomputable def vR24_132 : Nat :=
  sevenBlock! R 2230 18 2 4 132 1 0

private theorem qR24_132 : Dense.pack (R.drop 132) 2230 18 2 4 0 = vR24_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR24_120 : Nat :=
  sevenBlock! R 2230 18 2 4 120 12 vR24_132

private theorem pR24_120 :
    Dense.pack ((R.drop 120).take 12) 2230 18 2 4 vR24_132 = vR24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_120 : Dense.pack (R.drop 120) 2230 18 2 4 0 = vR24_120 :=
  Dense.suffix (start := 120) (count := 12) qR24_132 pR24_120

private noncomputable def vR24_108 : Nat :=
  sevenBlock! R 2230 18 2 4 108 12 vR24_120

private theorem pR24_108 :
    Dense.pack ((R.drop 108).take 12) 2230 18 2 4 vR24_120 = vR24_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_108 : Dense.pack (R.drop 108) 2230 18 2 4 0 = vR24_108 :=
  Dense.suffix (start := 108) (count := 12) qR24_120 pR24_108

private noncomputable def vR24_96 : Nat :=
  sevenBlock! R 2230 18 2 4 96 12 vR24_108

private theorem pR24_96 :
    Dense.pack ((R.drop 96).take 12) 2230 18 2 4 vR24_108 = vR24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_96 : Dense.pack (R.drop 96) 2230 18 2 4 0 = vR24_96 :=
  Dense.suffix (start := 96) (count := 12) qR24_108 pR24_96

private noncomputable def vR24_84 : Nat :=
  sevenBlock! R 2230 18 2 4 84 12 vR24_96

private theorem pR24_84 :
    Dense.pack ((R.drop 84).take 12) 2230 18 2 4 vR24_96 = vR24_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_84 : Dense.pack (R.drop 84) 2230 18 2 4 0 = vR24_84 :=
  Dense.suffix (start := 84) (count := 12) qR24_96 pR24_84

private noncomputable def vR24_72 : Nat :=
  sevenBlock! R 2230 18 2 4 72 12 vR24_84

private theorem pR24_72 :
    Dense.pack ((R.drop 72).take 12) 2230 18 2 4 vR24_84 = vR24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_72 : Dense.pack (R.drop 72) 2230 18 2 4 0 = vR24_72 :=
  Dense.suffix (start := 72) (count := 12) qR24_84 pR24_72

private noncomputable def vR24_60 : Nat :=
  sevenBlock! R 2230 18 2 4 60 12 vR24_72

private theorem pR24_60 :
    Dense.pack ((R.drop 60).take 12) 2230 18 2 4 vR24_72 = vR24_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_60 : Dense.pack (R.drop 60) 2230 18 2 4 0 = vR24_60 :=
  Dense.suffix (start := 60) (count := 12) qR24_72 pR24_60

private noncomputable def vR24_48 : Nat :=
  sevenBlock! R 2230 18 2 4 48 12 vR24_60

private theorem pR24_48 :
    Dense.pack ((R.drop 48).take 12) 2230 18 2 4 vR24_60 = vR24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_48 : Dense.pack (R.drop 48) 2230 18 2 4 0 = vR24_48 :=
  Dense.suffix (start := 48) (count := 12) qR24_60 pR24_48

private noncomputable def vR24_36 : Nat :=
  sevenBlock! R 2230 18 2 4 36 12 vR24_48

private theorem pR24_36 :
    Dense.pack ((R.drop 36).take 12) 2230 18 2 4 vR24_48 = vR24_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_36 : Dense.pack (R.drop 36) 2230 18 2 4 0 = vR24_36 :=
  Dense.suffix (start := 36) (count := 12) qR24_48 pR24_36

private noncomputable def vR24_24 : Nat :=
  sevenBlock! R 2230 18 2 4 24 12 vR24_36

private theorem pR24_24 :
    Dense.pack ((R.drop 24).take 12) 2230 18 2 4 vR24_36 = vR24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_24 : Dense.pack (R.drop 24) 2230 18 2 4 0 = vR24_24 :=
  Dense.suffix (start := 24) (count := 12) qR24_36 pR24_24

private noncomputable def vR24_12 : Nat :=
  sevenBlock! R 2230 18 2 4 12 12 vR24_24

private theorem pR24_12 :
    Dense.pack ((R.drop 12).take 12) 2230 18 2 4 vR24_24 = vR24_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_12 : Dense.pack (R.drop 12) 2230 18 2 4 0 = vR24_12 :=
  Dense.suffix (start := 12) (count := 12) qR24_24 pR24_12

private theorem pR24_0 :
    Dense.pack (R.take 12) 2230 18 2 4 vR24_12 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR24_0 : Dense.pack R 2230 18 2 4 0 = result24 :=
  Dense.first (count := 12) qR24_12 pR24_0

private theorem check24 : Dense.widePack L 2230 18 2 4 0 = Dense.widePack R 2230 18 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL24_0,qR24_0]

private noncomputable def vL25_132 : Nat :=
  sevenBlock! L 2230 19 2 5 132 1 0

private theorem qL25_132 : Dense.pack (L.drop 132) 2230 19 2 5 0 = vL25_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL25_120 : Nat :=
  sevenBlock! L 2230 19 2 5 120 12 vL25_132

private theorem pL25_120 :
    Dense.pack ((L.drop 120).take 12) 2230 19 2 5 vL25_132 = vL25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_120 : Dense.pack (L.drop 120) 2230 19 2 5 0 = vL25_120 :=
  Dense.suffix (start := 120) (count := 12) qL25_132 pL25_120

private noncomputable def vL25_108 : Nat :=
  sevenBlock! L 2230 19 2 5 108 12 vL25_120

private theorem pL25_108 :
    Dense.pack ((L.drop 108).take 12) 2230 19 2 5 vL25_120 = vL25_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_108 : Dense.pack (L.drop 108) 2230 19 2 5 0 = vL25_108 :=
  Dense.suffix (start := 108) (count := 12) qL25_120 pL25_108

private noncomputable def vL25_96 : Nat :=
  sevenBlock! L 2230 19 2 5 96 12 vL25_108

private theorem pL25_96 :
    Dense.pack ((L.drop 96).take 12) 2230 19 2 5 vL25_108 = vL25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_96 : Dense.pack (L.drop 96) 2230 19 2 5 0 = vL25_96 :=
  Dense.suffix (start := 96) (count := 12) qL25_108 pL25_96

private noncomputable def vL25_84 : Nat :=
  sevenBlock! L 2230 19 2 5 84 12 vL25_96

private theorem pL25_84 :
    Dense.pack ((L.drop 84).take 12) 2230 19 2 5 vL25_96 = vL25_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_84 : Dense.pack (L.drop 84) 2230 19 2 5 0 = vL25_84 :=
  Dense.suffix (start := 84) (count := 12) qL25_96 pL25_84

private noncomputable def vL25_72 : Nat :=
  sevenBlock! L 2230 19 2 5 72 12 vL25_84

private theorem pL25_72 :
    Dense.pack ((L.drop 72).take 12) 2230 19 2 5 vL25_84 = vL25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_72 : Dense.pack (L.drop 72) 2230 19 2 5 0 = vL25_72 :=
  Dense.suffix (start := 72) (count := 12) qL25_84 pL25_72

private noncomputable def vL25_60 : Nat :=
  sevenBlock! L 2230 19 2 5 60 12 vL25_72

private theorem pL25_60 :
    Dense.pack ((L.drop 60).take 12) 2230 19 2 5 vL25_72 = vL25_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_60 : Dense.pack (L.drop 60) 2230 19 2 5 0 = vL25_60 :=
  Dense.suffix (start := 60) (count := 12) qL25_72 pL25_60

private noncomputable def vL25_48 : Nat :=
  sevenBlock! L 2230 19 2 5 48 12 vL25_60

private theorem pL25_48 :
    Dense.pack ((L.drop 48).take 12) 2230 19 2 5 vL25_60 = vL25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_48 : Dense.pack (L.drop 48) 2230 19 2 5 0 = vL25_48 :=
  Dense.suffix (start := 48) (count := 12) qL25_60 pL25_48

private noncomputable def vL25_36 : Nat :=
  sevenBlock! L 2230 19 2 5 36 12 vL25_48

private theorem pL25_36 :
    Dense.pack ((L.drop 36).take 12) 2230 19 2 5 vL25_48 = vL25_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_36 : Dense.pack (L.drop 36) 2230 19 2 5 0 = vL25_36 :=
  Dense.suffix (start := 36) (count := 12) qL25_48 pL25_36

private noncomputable def vL25_24 : Nat :=
  sevenBlock! L 2230 19 2 5 24 12 vL25_36

private theorem pL25_24 :
    Dense.pack ((L.drop 24).take 12) 2230 19 2 5 vL25_36 = vL25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_24 : Dense.pack (L.drop 24) 2230 19 2 5 0 = vL25_24 :=
  Dense.suffix (start := 24) (count := 12) qL25_36 pL25_24

private noncomputable def vL25_12 : Nat :=
  sevenBlock! L 2230 19 2 5 12 12 vL25_24

private theorem pL25_12 :
    Dense.pack ((L.drop 12).take 12) 2230 19 2 5 vL25_24 = vL25_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_12 : Dense.pack (L.drop 12) 2230 19 2 5 0 = vL25_12 :=
  Dense.suffix (start := 12) (count := 12) qL25_24 pL25_12

private noncomputable def result25 : Nat :=
  sevenBlock! L 2230 19 2 5 0 12 vL25_12

private theorem pL25_0 :
    Dense.pack (L.take 12) 2230 19 2 5 vL25_12 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL25_0 : Dense.pack L 2230 19 2 5 0 = result25 :=
  Dense.first (count := 12) qL25_12 pL25_0

private noncomputable def vR25_132 : Nat :=
  sevenBlock! R 2230 19 2 5 132 1 0

private theorem qR25_132 : Dense.pack (R.drop 132) 2230 19 2 5 0 = vR25_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR25_120 : Nat :=
  sevenBlock! R 2230 19 2 5 120 12 vR25_132

private theorem pR25_120 :
    Dense.pack ((R.drop 120).take 12) 2230 19 2 5 vR25_132 = vR25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_120 : Dense.pack (R.drop 120) 2230 19 2 5 0 = vR25_120 :=
  Dense.suffix (start := 120) (count := 12) qR25_132 pR25_120

private noncomputable def vR25_108 : Nat :=
  sevenBlock! R 2230 19 2 5 108 12 vR25_120

private theorem pR25_108 :
    Dense.pack ((R.drop 108).take 12) 2230 19 2 5 vR25_120 = vR25_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_108 : Dense.pack (R.drop 108) 2230 19 2 5 0 = vR25_108 :=
  Dense.suffix (start := 108) (count := 12) qR25_120 pR25_108

private noncomputable def vR25_96 : Nat :=
  sevenBlock! R 2230 19 2 5 96 12 vR25_108

private theorem pR25_96 :
    Dense.pack ((R.drop 96).take 12) 2230 19 2 5 vR25_108 = vR25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_96 : Dense.pack (R.drop 96) 2230 19 2 5 0 = vR25_96 :=
  Dense.suffix (start := 96) (count := 12) qR25_108 pR25_96

private noncomputable def vR25_84 : Nat :=
  sevenBlock! R 2230 19 2 5 84 12 vR25_96

private theorem pR25_84 :
    Dense.pack ((R.drop 84).take 12) 2230 19 2 5 vR25_96 = vR25_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_84 : Dense.pack (R.drop 84) 2230 19 2 5 0 = vR25_84 :=
  Dense.suffix (start := 84) (count := 12) qR25_96 pR25_84

private noncomputable def vR25_72 : Nat :=
  sevenBlock! R 2230 19 2 5 72 12 vR25_84

private theorem pR25_72 :
    Dense.pack ((R.drop 72).take 12) 2230 19 2 5 vR25_84 = vR25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_72 : Dense.pack (R.drop 72) 2230 19 2 5 0 = vR25_72 :=
  Dense.suffix (start := 72) (count := 12) qR25_84 pR25_72

private noncomputable def vR25_60 : Nat :=
  sevenBlock! R 2230 19 2 5 60 12 vR25_72

private theorem pR25_60 :
    Dense.pack ((R.drop 60).take 12) 2230 19 2 5 vR25_72 = vR25_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_60 : Dense.pack (R.drop 60) 2230 19 2 5 0 = vR25_60 :=
  Dense.suffix (start := 60) (count := 12) qR25_72 pR25_60

private noncomputable def vR25_48 : Nat :=
  sevenBlock! R 2230 19 2 5 48 12 vR25_60

private theorem pR25_48 :
    Dense.pack ((R.drop 48).take 12) 2230 19 2 5 vR25_60 = vR25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_48 : Dense.pack (R.drop 48) 2230 19 2 5 0 = vR25_48 :=
  Dense.suffix (start := 48) (count := 12) qR25_60 pR25_48

private noncomputable def vR25_36 : Nat :=
  sevenBlock! R 2230 19 2 5 36 12 vR25_48

private theorem pR25_36 :
    Dense.pack ((R.drop 36).take 12) 2230 19 2 5 vR25_48 = vR25_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_36 : Dense.pack (R.drop 36) 2230 19 2 5 0 = vR25_36 :=
  Dense.suffix (start := 36) (count := 12) qR25_48 pR25_36

private noncomputable def vR25_24 : Nat :=
  sevenBlock! R 2230 19 2 5 24 12 vR25_36

private theorem pR25_24 :
    Dense.pack ((R.drop 24).take 12) 2230 19 2 5 vR25_36 = vR25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_24 : Dense.pack (R.drop 24) 2230 19 2 5 0 = vR25_24 :=
  Dense.suffix (start := 24) (count := 12) qR25_36 pR25_24

private noncomputable def vR25_12 : Nat :=
  sevenBlock! R 2230 19 2 5 12 12 vR25_24

private theorem pR25_12 :
    Dense.pack ((R.drop 12).take 12) 2230 19 2 5 vR25_24 = vR25_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_12 : Dense.pack (R.drop 12) 2230 19 2 5 0 = vR25_12 :=
  Dense.suffix (start := 12) (count := 12) qR25_24 pR25_12

private theorem pR25_0 :
    Dense.pack (R.take 12) 2230 19 2 5 vR25_12 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR25_0 : Dense.pack R 2230 19 2 5 0 = result25 :=
  Dense.first (count := 12) qR25_12 pR25_0

private theorem check25 : Dense.widePack L 2230 19 2 5 0 = Dense.widePack R 2230 19 2 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qL25_0,qR25_0]

theorem rowA2 : Signed.testRow L R 2230 m axis 2 = true := by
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

end Erdos699.Peaks.Eight.Six2061.P132
