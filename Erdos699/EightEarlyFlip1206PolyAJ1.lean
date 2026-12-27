module

public import Erdos699.EightEarlyFlip1206PolyAData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 1
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip1206.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL10_104 : Nat :=
  sevenBlock! L 4549 10 1 0 104 5 0

private theorem qL10_104 : Dense.pack (L.drop 104) 4549 10 1 0 0 = vL10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL10_96 : Nat :=
  sevenBlock! L 4549 10 1 0 96 8 vL10_104

private theorem pL10_96 :
    Dense.pack ((L.drop 96).take 8) 4549 10 1 0 vL10_104 = vL10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_96 : Dense.pack (L.drop 96) 4549 10 1 0 0 = vL10_96 :=
  Dense.suffix (start := 96) (count := 8) qL10_104 pL10_96

private noncomputable def vL10_88 : Nat :=
  sevenBlock! L 4549 10 1 0 88 8 vL10_96

private theorem pL10_88 :
    Dense.pack ((L.drop 88).take 8) 4549 10 1 0 vL10_96 = vL10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_88 : Dense.pack (L.drop 88) 4549 10 1 0 0 = vL10_88 :=
  Dense.suffix (start := 88) (count := 8) qL10_96 pL10_88

private noncomputable def vL10_80 : Nat :=
  sevenBlock! L 4549 10 1 0 80 8 vL10_88

private theorem pL10_80 :
    Dense.pack ((L.drop 80).take 8) 4549 10 1 0 vL10_88 = vL10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_80 : Dense.pack (L.drop 80) 4549 10 1 0 0 = vL10_80 :=
  Dense.suffix (start := 80) (count := 8) qL10_88 pL10_80

private noncomputable def vL10_72 : Nat :=
  sevenBlock! L 4549 10 1 0 72 8 vL10_80

private theorem pL10_72 :
    Dense.pack ((L.drop 72).take 8) 4549 10 1 0 vL10_80 = vL10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_72 : Dense.pack (L.drop 72) 4549 10 1 0 0 = vL10_72 :=
  Dense.suffix (start := 72) (count := 8) qL10_80 pL10_72

private noncomputable def vL10_64 : Nat :=
  sevenBlock! L 4549 10 1 0 64 8 vL10_72

private theorem pL10_64 :
    Dense.pack ((L.drop 64).take 8) 4549 10 1 0 vL10_72 = vL10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_64 : Dense.pack (L.drop 64) 4549 10 1 0 0 = vL10_64 :=
  Dense.suffix (start := 64) (count := 8) qL10_72 pL10_64

private noncomputable def vL10_56 : Nat :=
  sevenBlock! L 4549 10 1 0 56 8 vL10_64

private theorem pL10_56 :
    Dense.pack ((L.drop 56).take 8) 4549 10 1 0 vL10_64 = vL10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_56 : Dense.pack (L.drop 56) 4549 10 1 0 0 = vL10_56 :=
  Dense.suffix (start := 56) (count := 8) qL10_64 pL10_56

private noncomputable def vL10_48 : Nat :=
  sevenBlock! L 4549 10 1 0 48 8 vL10_56

private theorem pL10_48 :
    Dense.pack ((L.drop 48).take 8) 4549 10 1 0 vL10_56 = vL10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_48 : Dense.pack (L.drop 48) 4549 10 1 0 0 = vL10_48 :=
  Dense.suffix (start := 48) (count := 8) qL10_56 pL10_48

private noncomputable def vL10_40 : Nat :=
  sevenBlock! L 4549 10 1 0 40 8 vL10_48

private theorem pL10_40 :
    Dense.pack ((L.drop 40).take 8) 4549 10 1 0 vL10_48 = vL10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_40 : Dense.pack (L.drop 40) 4549 10 1 0 0 = vL10_40 :=
  Dense.suffix (start := 40) (count := 8) qL10_48 pL10_40

private noncomputable def vL10_32 : Nat :=
  sevenBlock! L 4549 10 1 0 32 8 vL10_40

private theorem pL10_32 :
    Dense.pack ((L.drop 32).take 8) 4549 10 1 0 vL10_40 = vL10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_32 : Dense.pack (L.drop 32) 4549 10 1 0 0 = vL10_32 :=
  Dense.suffix (start := 32) (count := 8) qL10_40 pL10_32

private noncomputable def vL10_24 : Nat :=
  sevenBlock! L 4549 10 1 0 24 8 vL10_32

private theorem pL10_24 :
    Dense.pack ((L.drop 24).take 8) 4549 10 1 0 vL10_32 = vL10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_24 : Dense.pack (L.drop 24) 4549 10 1 0 0 = vL10_24 :=
  Dense.suffix (start := 24) (count := 8) qL10_32 pL10_24

private noncomputable def vL10_16 : Nat :=
  sevenBlock! L 4549 10 1 0 16 8 vL10_24

private theorem pL10_16 :
    Dense.pack ((L.drop 16).take 8) 4549 10 1 0 vL10_24 = vL10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_16 : Dense.pack (L.drop 16) 4549 10 1 0 0 = vL10_16 :=
  Dense.suffix (start := 16) (count := 8) qL10_24 pL10_16

private noncomputable def vL10_8 : Nat :=
  sevenBlock! L 4549 10 1 0 8 8 vL10_16

private theorem pL10_8 :
    Dense.pack ((L.drop 8).take 8) 4549 10 1 0 vL10_16 = vL10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_8 : Dense.pack (L.drop 8) 4549 10 1 0 0 = vL10_8 :=
  Dense.suffix (start := 8) (count := 8) qL10_16 pL10_8

private noncomputable def vL10_0 : Nat :=
  sevenBlock! L 4549 10 1 0 0 8 vL10_8

private theorem pL10_0 : Dense.pack (L.take 8) 4549 10 1 0 vL10_8 = vL10_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL10_0 : Dense.pack L 4549 10 1 0 0 = vL10_0 :=
  Dense.first (count := 8) qL10_8 pL10_0

private noncomputable def vR10_104 : Nat :=
  sevenBlock! R 4549 10 1 0 104 5 0

private theorem qR10_104 : Dense.pack (R.drop 104) 4549 10 1 0 0 = vR10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR10_96 : Nat :=
  sevenBlock! R 4549 10 1 0 96 8 vR10_104

private theorem pR10_96 :
    Dense.pack ((R.drop 96).take 8) 4549 10 1 0 vR10_104 = vR10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_96 : Dense.pack (R.drop 96) 4549 10 1 0 0 = vR10_96 :=
  Dense.suffix (start := 96) (count := 8) qR10_104 pR10_96

private noncomputable def vR10_88 : Nat :=
  sevenBlock! R 4549 10 1 0 88 8 vR10_96

private theorem pR10_88 :
    Dense.pack ((R.drop 88).take 8) 4549 10 1 0 vR10_96 = vR10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_88 : Dense.pack (R.drop 88) 4549 10 1 0 0 = vR10_88 :=
  Dense.suffix (start := 88) (count := 8) qR10_96 pR10_88

private noncomputable def vR10_80 : Nat :=
  sevenBlock! R 4549 10 1 0 80 8 vR10_88

private theorem pR10_80 :
    Dense.pack ((R.drop 80).take 8) 4549 10 1 0 vR10_88 = vR10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_80 : Dense.pack (R.drop 80) 4549 10 1 0 0 = vR10_80 :=
  Dense.suffix (start := 80) (count := 8) qR10_88 pR10_80

private noncomputable def vR10_72 : Nat :=
  sevenBlock! R 4549 10 1 0 72 8 vR10_80

private theorem pR10_72 :
    Dense.pack ((R.drop 72).take 8) 4549 10 1 0 vR10_80 = vR10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_72 : Dense.pack (R.drop 72) 4549 10 1 0 0 = vR10_72 :=
  Dense.suffix (start := 72) (count := 8) qR10_80 pR10_72

private noncomputable def vR10_64 : Nat :=
  sevenBlock! R 4549 10 1 0 64 8 vR10_72

private theorem pR10_64 :
    Dense.pack ((R.drop 64).take 8) 4549 10 1 0 vR10_72 = vR10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_64 : Dense.pack (R.drop 64) 4549 10 1 0 0 = vR10_64 :=
  Dense.suffix (start := 64) (count := 8) qR10_72 pR10_64

private noncomputable def vR10_56 : Nat :=
  sevenBlock! R 4549 10 1 0 56 8 vR10_64

private theorem pR10_56 :
    Dense.pack ((R.drop 56).take 8) 4549 10 1 0 vR10_64 = vR10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_56 : Dense.pack (R.drop 56) 4549 10 1 0 0 = vR10_56 :=
  Dense.suffix (start := 56) (count := 8) qR10_64 pR10_56

private noncomputable def vR10_48 : Nat :=
  sevenBlock! R 4549 10 1 0 48 8 vR10_56

private theorem pR10_48 :
    Dense.pack ((R.drop 48).take 8) 4549 10 1 0 vR10_56 = vR10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_48 : Dense.pack (R.drop 48) 4549 10 1 0 0 = vR10_48 :=
  Dense.suffix (start := 48) (count := 8) qR10_56 pR10_48

private noncomputable def vR10_40 : Nat :=
  sevenBlock! R 4549 10 1 0 40 8 vR10_48

private theorem pR10_40 :
    Dense.pack ((R.drop 40).take 8) 4549 10 1 0 vR10_48 = vR10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_40 : Dense.pack (R.drop 40) 4549 10 1 0 0 = vR10_40 :=
  Dense.suffix (start := 40) (count := 8) qR10_48 pR10_40

private noncomputable def vR10_32 : Nat :=
  sevenBlock! R 4549 10 1 0 32 8 vR10_40

private theorem pR10_32 :
    Dense.pack ((R.drop 32).take 8) 4549 10 1 0 vR10_40 = vR10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_32 : Dense.pack (R.drop 32) 4549 10 1 0 0 = vR10_32 :=
  Dense.suffix (start := 32) (count := 8) qR10_40 pR10_32

private noncomputable def vR10_24 : Nat :=
  sevenBlock! R 4549 10 1 0 24 8 vR10_32

private theorem pR10_24 :
    Dense.pack ((R.drop 24).take 8) 4549 10 1 0 vR10_32 = vR10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_24 : Dense.pack (R.drop 24) 4549 10 1 0 0 = vR10_24 :=
  Dense.suffix (start := 24) (count := 8) qR10_32 pR10_24

private noncomputable def vR10_16 : Nat :=
  sevenBlock! R 4549 10 1 0 16 8 vR10_24

private theorem pR10_16 :
    Dense.pack ((R.drop 16).take 8) 4549 10 1 0 vR10_24 = vR10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_16 : Dense.pack (R.drop 16) 4549 10 1 0 0 = vR10_16 :=
  Dense.suffix (start := 16) (count := 8) qR10_24 pR10_16

private noncomputable def vR10_8 : Nat :=
  sevenBlock! R 4549 10 1 0 8 8 vR10_16

private theorem pR10_8 :
    Dense.pack ((R.drop 8).take 8) 4549 10 1 0 vR10_16 = vR10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_8 : Dense.pack (R.drop 8) 4549 10 1 0 0 = vR10_8 :=
  Dense.suffix (start := 8) (count := 8) qR10_16 pR10_8

private theorem pR10_0 : Dense.pack (R.take 8) 4549 10 1 0 vR10_8 = vL10_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR10_0 : Dense.pack R 4549 10 1 0 0 = vL10_0 :=
  Dense.first (count := 8) qR10_8 pR10_0

theorem joinedA10 : Dense.widePack L 4549 10 1 0 0 = Dense.widePack R 4549 10 1 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL10_0.trans qR10_0.symm

private noncomputable def vL11_104 : Nat :=
  sevenBlock! L 4549 13 1 1 104 5 0

private theorem qL11_104 : Dense.pack (L.drop 104) 4549 13 1 1 0 = vL11_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL11_96 : Nat :=
  sevenBlock! L 4549 13 1 1 96 8 vL11_104

private theorem pL11_96 :
    Dense.pack ((L.drop 96).take 8) 4549 13 1 1 vL11_104 = vL11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_96 : Dense.pack (L.drop 96) 4549 13 1 1 0 = vL11_96 :=
  Dense.suffix (start := 96) (count := 8) qL11_104 pL11_96

private noncomputable def vL11_88 : Nat :=
  sevenBlock! L 4549 13 1 1 88 8 vL11_96

private theorem pL11_88 :
    Dense.pack ((L.drop 88).take 8) 4549 13 1 1 vL11_96 = vL11_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_88 : Dense.pack (L.drop 88) 4549 13 1 1 0 = vL11_88 :=
  Dense.suffix (start := 88) (count := 8) qL11_96 pL11_88

private noncomputable def vL11_80 : Nat :=
  sevenBlock! L 4549 13 1 1 80 8 vL11_88

private theorem pL11_80 :
    Dense.pack ((L.drop 80).take 8) 4549 13 1 1 vL11_88 = vL11_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_80 : Dense.pack (L.drop 80) 4549 13 1 1 0 = vL11_80 :=
  Dense.suffix (start := 80) (count := 8) qL11_88 pL11_80

private noncomputable def vL11_72 : Nat :=
  sevenBlock! L 4549 13 1 1 72 8 vL11_80

private theorem pL11_72 :
    Dense.pack ((L.drop 72).take 8) 4549 13 1 1 vL11_80 = vL11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_72 : Dense.pack (L.drop 72) 4549 13 1 1 0 = vL11_72 :=
  Dense.suffix (start := 72) (count := 8) qL11_80 pL11_72

private noncomputable def vL11_64 : Nat :=
  sevenBlock! L 4549 13 1 1 64 8 vL11_72

private theorem pL11_64 :
    Dense.pack ((L.drop 64).take 8) 4549 13 1 1 vL11_72 = vL11_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_64 : Dense.pack (L.drop 64) 4549 13 1 1 0 = vL11_64 :=
  Dense.suffix (start := 64) (count := 8) qL11_72 pL11_64

private noncomputable def vL11_56 : Nat :=
  sevenBlock! L 4549 13 1 1 56 8 vL11_64

private theorem pL11_56 :
    Dense.pack ((L.drop 56).take 8) 4549 13 1 1 vL11_64 = vL11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_56 : Dense.pack (L.drop 56) 4549 13 1 1 0 = vL11_56 :=
  Dense.suffix (start := 56) (count := 8) qL11_64 pL11_56

private noncomputable def vL11_48 : Nat :=
  sevenBlock! L 4549 13 1 1 48 8 vL11_56

private theorem pL11_48 :
    Dense.pack ((L.drop 48).take 8) 4549 13 1 1 vL11_56 = vL11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_48 : Dense.pack (L.drop 48) 4549 13 1 1 0 = vL11_48 :=
  Dense.suffix (start := 48) (count := 8) qL11_56 pL11_48

private noncomputable def vL11_40 : Nat :=
  sevenBlock! L 4549 13 1 1 40 8 vL11_48

private theorem pL11_40 :
    Dense.pack ((L.drop 40).take 8) 4549 13 1 1 vL11_48 = vL11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_40 : Dense.pack (L.drop 40) 4549 13 1 1 0 = vL11_40 :=
  Dense.suffix (start := 40) (count := 8) qL11_48 pL11_40

private noncomputable def vL11_32 : Nat :=
  sevenBlock! L 4549 13 1 1 32 8 vL11_40

private theorem pL11_32 :
    Dense.pack ((L.drop 32).take 8) 4549 13 1 1 vL11_40 = vL11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_32 : Dense.pack (L.drop 32) 4549 13 1 1 0 = vL11_32 :=
  Dense.suffix (start := 32) (count := 8) qL11_40 pL11_32

private noncomputable def vL11_24 : Nat :=
  sevenBlock! L 4549 13 1 1 24 8 vL11_32

private theorem pL11_24 :
    Dense.pack ((L.drop 24).take 8) 4549 13 1 1 vL11_32 = vL11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_24 : Dense.pack (L.drop 24) 4549 13 1 1 0 = vL11_24 :=
  Dense.suffix (start := 24) (count := 8) qL11_32 pL11_24

private noncomputable def vL11_16 : Nat :=
  sevenBlock! L 4549 13 1 1 16 8 vL11_24

private theorem pL11_16 :
    Dense.pack ((L.drop 16).take 8) 4549 13 1 1 vL11_24 = vL11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_16 : Dense.pack (L.drop 16) 4549 13 1 1 0 = vL11_16 :=
  Dense.suffix (start := 16) (count := 8) qL11_24 pL11_16

private noncomputable def vL11_8 : Nat :=
  sevenBlock! L 4549 13 1 1 8 8 vL11_16

private theorem pL11_8 :
    Dense.pack ((L.drop 8).take 8) 4549 13 1 1 vL11_16 = vL11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_8 : Dense.pack (L.drop 8) 4549 13 1 1 0 = vL11_8 :=
  Dense.suffix (start := 8) (count := 8) qL11_16 pL11_8

private noncomputable def vL11_0 : Nat :=
  sevenBlock! L 4549 13 1 1 0 8 vL11_8

private theorem pL11_0 : Dense.pack (L.take 8) 4549 13 1 1 vL11_8 = vL11_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL11_0 : Dense.pack L 4549 13 1 1 0 = vL11_0 :=
  Dense.first (count := 8) qL11_8 pL11_0

private noncomputable def vR11_104 : Nat :=
  sevenBlock! R 4549 13 1 1 104 5 0

private theorem qR11_104 : Dense.pack (R.drop 104) 4549 13 1 1 0 = vR11_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR11_96 : Nat :=
  sevenBlock! R 4549 13 1 1 96 8 vR11_104

private theorem pR11_96 :
    Dense.pack ((R.drop 96).take 8) 4549 13 1 1 vR11_104 = vR11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_96 : Dense.pack (R.drop 96) 4549 13 1 1 0 = vR11_96 :=
  Dense.suffix (start := 96) (count := 8) qR11_104 pR11_96

private noncomputable def vR11_88 : Nat :=
  sevenBlock! R 4549 13 1 1 88 8 vR11_96

private theorem pR11_88 :
    Dense.pack ((R.drop 88).take 8) 4549 13 1 1 vR11_96 = vR11_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_88 : Dense.pack (R.drop 88) 4549 13 1 1 0 = vR11_88 :=
  Dense.suffix (start := 88) (count := 8) qR11_96 pR11_88

private noncomputable def vR11_80 : Nat :=
  sevenBlock! R 4549 13 1 1 80 8 vR11_88

private theorem pR11_80 :
    Dense.pack ((R.drop 80).take 8) 4549 13 1 1 vR11_88 = vR11_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_80 : Dense.pack (R.drop 80) 4549 13 1 1 0 = vR11_80 :=
  Dense.suffix (start := 80) (count := 8) qR11_88 pR11_80

private noncomputable def vR11_72 : Nat :=
  sevenBlock! R 4549 13 1 1 72 8 vR11_80

private theorem pR11_72 :
    Dense.pack ((R.drop 72).take 8) 4549 13 1 1 vR11_80 = vR11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_72 : Dense.pack (R.drop 72) 4549 13 1 1 0 = vR11_72 :=
  Dense.suffix (start := 72) (count := 8) qR11_80 pR11_72

private noncomputable def vR11_64 : Nat :=
  sevenBlock! R 4549 13 1 1 64 8 vR11_72

private theorem pR11_64 :
    Dense.pack ((R.drop 64).take 8) 4549 13 1 1 vR11_72 = vR11_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_64 : Dense.pack (R.drop 64) 4549 13 1 1 0 = vR11_64 :=
  Dense.suffix (start := 64) (count := 8) qR11_72 pR11_64

private noncomputable def vR11_56 : Nat :=
  sevenBlock! R 4549 13 1 1 56 8 vR11_64

private theorem pR11_56 :
    Dense.pack ((R.drop 56).take 8) 4549 13 1 1 vR11_64 = vR11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_56 : Dense.pack (R.drop 56) 4549 13 1 1 0 = vR11_56 :=
  Dense.suffix (start := 56) (count := 8) qR11_64 pR11_56

private noncomputable def vR11_48 : Nat :=
  sevenBlock! R 4549 13 1 1 48 8 vR11_56

private theorem pR11_48 :
    Dense.pack ((R.drop 48).take 8) 4549 13 1 1 vR11_56 = vR11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_48 : Dense.pack (R.drop 48) 4549 13 1 1 0 = vR11_48 :=
  Dense.suffix (start := 48) (count := 8) qR11_56 pR11_48

private noncomputable def vR11_40 : Nat :=
  sevenBlock! R 4549 13 1 1 40 8 vR11_48

private theorem pR11_40 :
    Dense.pack ((R.drop 40).take 8) 4549 13 1 1 vR11_48 = vR11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_40 : Dense.pack (R.drop 40) 4549 13 1 1 0 = vR11_40 :=
  Dense.suffix (start := 40) (count := 8) qR11_48 pR11_40

private noncomputable def vR11_32 : Nat :=
  sevenBlock! R 4549 13 1 1 32 8 vR11_40

private theorem pR11_32 :
    Dense.pack ((R.drop 32).take 8) 4549 13 1 1 vR11_40 = vR11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_32 : Dense.pack (R.drop 32) 4549 13 1 1 0 = vR11_32 :=
  Dense.suffix (start := 32) (count := 8) qR11_40 pR11_32

private noncomputable def vR11_24 : Nat :=
  sevenBlock! R 4549 13 1 1 24 8 vR11_32

private theorem pR11_24 :
    Dense.pack ((R.drop 24).take 8) 4549 13 1 1 vR11_32 = vR11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_24 : Dense.pack (R.drop 24) 4549 13 1 1 0 = vR11_24 :=
  Dense.suffix (start := 24) (count := 8) qR11_32 pR11_24

private noncomputable def vR11_16 : Nat :=
  sevenBlock! R 4549 13 1 1 16 8 vR11_24

private theorem pR11_16 :
    Dense.pack ((R.drop 16).take 8) 4549 13 1 1 vR11_24 = vR11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_16 : Dense.pack (R.drop 16) 4549 13 1 1 0 = vR11_16 :=
  Dense.suffix (start := 16) (count := 8) qR11_24 pR11_16

private noncomputable def vR11_8 : Nat :=
  sevenBlock! R 4549 13 1 1 8 8 vR11_16

private theorem pR11_8 :
    Dense.pack ((R.drop 8).take 8) 4549 13 1 1 vR11_16 = vR11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_8 : Dense.pack (R.drop 8) 4549 13 1 1 0 = vR11_8 :=
  Dense.suffix (start := 8) (count := 8) qR11_16 pR11_8

private theorem pR11_0 : Dense.pack (R.take 8) 4549 13 1 1 vR11_8 = vL11_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR11_0 : Dense.pack R 4549 13 1 1 0 = vL11_0 :=
  Dense.first (count := 8) qR11_8 pR11_0

theorem joinedA11 : Dense.widePack L 4549 13 1 1 0 = Dense.widePack R 4549 13 1 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL11_0.trans qR11_0.symm

private noncomputable def vL12_104 : Nat :=
  sevenBlock! L 4549 28 1 2 104 5 0

private theorem qL12_104 : Dense.pack (L.drop 104) 4549 28 1 2 0 = vL12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL12_96 : Nat :=
  sevenBlock! L 4549 28 1 2 96 8 vL12_104

private theorem pL12_96 :
    Dense.pack ((L.drop 96).take 8) 4549 28 1 2 vL12_104 = vL12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_96 : Dense.pack (L.drop 96) 4549 28 1 2 0 = vL12_96 :=
  Dense.suffix (start := 96) (count := 8) qL12_104 pL12_96

private noncomputable def vL12_88 : Nat :=
  sevenBlock! L 4549 28 1 2 88 8 vL12_96

private theorem pL12_88 :
    Dense.pack ((L.drop 88).take 8) 4549 28 1 2 vL12_96 = vL12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_88 : Dense.pack (L.drop 88) 4549 28 1 2 0 = vL12_88 :=
  Dense.suffix (start := 88) (count := 8) qL12_96 pL12_88

private noncomputable def vL12_80 : Nat :=
  sevenBlock! L 4549 28 1 2 80 8 vL12_88

private theorem pL12_80 :
    Dense.pack ((L.drop 80).take 8) 4549 28 1 2 vL12_88 = vL12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_80 : Dense.pack (L.drop 80) 4549 28 1 2 0 = vL12_80 :=
  Dense.suffix (start := 80) (count := 8) qL12_88 pL12_80

private noncomputable def vL12_72 : Nat :=
  sevenBlock! L 4549 28 1 2 72 8 vL12_80

private theorem pL12_72 :
    Dense.pack ((L.drop 72).take 8) 4549 28 1 2 vL12_80 = vL12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_72 : Dense.pack (L.drop 72) 4549 28 1 2 0 = vL12_72 :=
  Dense.suffix (start := 72) (count := 8) qL12_80 pL12_72

private noncomputable def vL12_64 : Nat :=
  sevenBlock! L 4549 28 1 2 64 8 vL12_72

private theorem pL12_64 :
    Dense.pack ((L.drop 64).take 8) 4549 28 1 2 vL12_72 = vL12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_64 : Dense.pack (L.drop 64) 4549 28 1 2 0 = vL12_64 :=
  Dense.suffix (start := 64) (count := 8) qL12_72 pL12_64

private noncomputable def vL12_56 : Nat :=
  sevenBlock! L 4549 28 1 2 56 8 vL12_64

private theorem pL12_56 :
    Dense.pack ((L.drop 56).take 8) 4549 28 1 2 vL12_64 = vL12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_56 : Dense.pack (L.drop 56) 4549 28 1 2 0 = vL12_56 :=
  Dense.suffix (start := 56) (count := 8) qL12_64 pL12_56

private noncomputable def vL12_48 : Nat :=
  sevenBlock! L 4549 28 1 2 48 8 vL12_56

private theorem pL12_48 :
    Dense.pack ((L.drop 48).take 8) 4549 28 1 2 vL12_56 = vL12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_48 : Dense.pack (L.drop 48) 4549 28 1 2 0 = vL12_48 :=
  Dense.suffix (start := 48) (count := 8) qL12_56 pL12_48

private noncomputable def vL12_40 : Nat :=
  sevenBlock! L 4549 28 1 2 40 8 vL12_48

private theorem pL12_40 :
    Dense.pack ((L.drop 40).take 8) 4549 28 1 2 vL12_48 = vL12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_40 : Dense.pack (L.drop 40) 4549 28 1 2 0 = vL12_40 :=
  Dense.suffix (start := 40) (count := 8) qL12_48 pL12_40

private noncomputable def vL12_32 : Nat :=
  sevenBlock! L 4549 28 1 2 32 8 vL12_40

private theorem pL12_32 :
    Dense.pack ((L.drop 32).take 8) 4549 28 1 2 vL12_40 = vL12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_32 : Dense.pack (L.drop 32) 4549 28 1 2 0 = vL12_32 :=
  Dense.suffix (start := 32) (count := 8) qL12_40 pL12_32

private noncomputable def vL12_24 : Nat :=
  sevenBlock! L 4549 28 1 2 24 8 vL12_32

private theorem pL12_24 :
    Dense.pack ((L.drop 24).take 8) 4549 28 1 2 vL12_32 = vL12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_24 : Dense.pack (L.drop 24) 4549 28 1 2 0 = vL12_24 :=
  Dense.suffix (start := 24) (count := 8) qL12_32 pL12_24

private noncomputable def vL12_16 : Nat :=
  sevenBlock! L 4549 28 1 2 16 8 vL12_24

private theorem pL12_16 :
    Dense.pack ((L.drop 16).take 8) 4549 28 1 2 vL12_24 = vL12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_16 : Dense.pack (L.drop 16) 4549 28 1 2 0 = vL12_16 :=
  Dense.suffix (start := 16) (count := 8) qL12_24 pL12_16

private noncomputable def vL12_8 : Nat :=
  sevenBlock! L 4549 28 1 2 8 8 vL12_16

private theorem pL12_8 :
    Dense.pack ((L.drop 8).take 8) 4549 28 1 2 vL12_16 = vL12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_8 : Dense.pack (L.drop 8) 4549 28 1 2 0 = vL12_8 :=
  Dense.suffix (start := 8) (count := 8) qL12_16 pL12_8

private noncomputable def vL12_0 : Nat :=
  sevenBlock! L 4549 28 1 2 0 8 vL12_8

private theorem pL12_0 : Dense.pack (L.take 8) 4549 28 1 2 vL12_8 = vL12_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL12_0 : Dense.pack L 4549 28 1 2 0 = vL12_0 :=
  Dense.first (count := 8) qL12_8 pL12_0

private noncomputable def vR12_104 : Nat :=
  sevenBlock! R 4549 28 1 2 104 5 0

private theorem qR12_104 : Dense.pack (R.drop 104) 4549 28 1 2 0 = vR12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR12_96 : Nat :=
  sevenBlock! R 4549 28 1 2 96 8 vR12_104

private theorem pR12_96 :
    Dense.pack ((R.drop 96).take 8) 4549 28 1 2 vR12_104 = vR12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_96 : Dense.pack (R.drop 96) 4549 28 1 2 0 = vR12_96 :=
  Dense.suffix (start := 96) (count := 8) qR12_104 pR12_96

private noncomputable def vR12_88 : Nat :=
  sevenBlock! R 4549 28 1 2 88 8 vR12_96

private theorem pR12_88 :
    Dense.pack ((R.drop 88).take 8) 4549 28 1 2 vR12_96 = vR12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_88 : Dense.pack (R.drop 88) 4549 28 1 2 0 = vR12_88 :=
  Dense.suffix (start := 88) (count := 8) qR12_96 pR12_88

private noncomputable def vR12_80 : Nat :=
  sevenBlock! R 4549 28 1 2 80 8 vR12_88

private theorem pR12_80 :
    Dense.pack ((R.drop 80).take 8) 4549 28 1 2 vR12_88 = vR12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_80 : Dense.pack (R.drop 80) 4549 28 1 2 0 = vR12_80 :=
  Dense.suffix (start := 80) (count := 8) qR12_88 pR12_80

private noncomputable def vR12_72 : Nat :=
  sevenBlock! R 4549 28 1 2 72 8 vR12_80

private theorem pR12_72 :
    Dense.pack ((R.drop 72).take 8) 4549 28 1 2 vR12_80 = vR12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_72 : Dense.pack (R.drop 72) 4549 28 1 2 0 = vR12_72 :=
  Dense.suffix (start := 72) (count := 8) qR12_80 pR12_72

private noncomputable def vR12_64 : Nat :=
  sevenBlock! R 4549 28 1 2 64 8 vR12_72

private theorem pR12_64 :
    Dense.pack ((R.drop 64).take 8) 4549 28 1 2 vR12_72 = vR12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_64 : Dense.pack (R.drop 64) 4549 28 1 2 0 = vR12_64 :=
  Dense.suffix (start := 64) (count := 8) qR12_72 pR12_64

private noncomputable def vR12_56 : Nat :=
  sevenBlock! R 4549 28 1 2 56 8 vR12_64

private theorem pR12_56 :
    Dense.pack ((R.drop 56).take 8) 4549 28 1 2 vR12_64 = vR12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_56 : Dense.pack (R.drop 56) 4549 28 1 2 0 = vR12_56 :=
  Dense.suffix (start := 56) (count := 8) qR12_64 pR12_56

private noncomputable def vR12_48 : Nat :=
  sevenBlock! R 4549 28 1 2 48 8 vR12_56

private theorem pR12_48 :
    Dense.pack ((R.drop 48).take 8) 4549 28 1 2 vR12_56 = vR12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_48 : Dense.pack (R.drop 48) 4549 28 1 2 0 = vR12_48 :=
  Dense.suffix (start := 48) (count := 8) qR12_56 pR12_48

private noncomputable def vR12_40 : Nat :=
  sevenBlock! R 4549 28 1 2 40 8 vR12_48

private theorem pR12_40 :
    Dense.pack ((R.drop 40).take 8) 4549 28 1 2 vR12_48 = vR12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_40 : Dense.pack (R.drop 40) 4549 28 1 2 0 = vR12_40 :=
  Dense.suffix (start := 40) (count := 8) qR12_48 pR12_40

private noncomputable def vR12_32 : Nat :=
  sevenBlock! R 4549 28 1 2 32 8 vR12_40

private theorem pR12_32 :
    Dense.pack ((R.drop 32).take 8) 4549 28 1 2 vR12_40 = vR12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_32 : Dense.pack (R.drop 32) 4549 28 1 2 0 = vR12_32 :=
  Dense.suffix (start := 32) (count := 8) qR12_40 pR12_32

private noncomputable def vR12_24 : Nat :=
  sevenBlock! R 4549 28 1 2 24 8 vR12_32

private theorem pR12_24 :
    Dense.pack ((R.drop 24).take 8) 4549 28 1 2 vR12_32 = vR12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_24 : Dense.pack (R.drop 24) 4549 28 1 2 0 = vR12_24 :=
  Dense.suffix (start := 24) (count := 8) qR12_32 pR12_24

private noncomputable def vR12_16 : Nat :=
  sevenBlock! R 4549 28 1 2 16 8 vR12_24

private theorem pR12_16 :
    Dense.pack ((R.drop 16).take 8) 4549 28 1 2 vR12_24 = vR12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_16 : Dense.pack (R.drop 16) 4549 28 1 2 0 = vR12_16 :=
  Dense.suffix (start := 16) (count := 8) qR12_24 pR12_16

private noncomputable def vR12_8 : Nat :=
  sevenBlock! R 4549 28 1 2 8 8 vR12_16

private theorem pR12_8 :
    Dense.pack ((R.drop 8).take 8) 4549 28 1 2 vR12_16 = vR12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_8 : Dense.pack (R.drop 8) 4549 28 1 2 0 = vR12_8 :=
  Dense.suffix (start := 8) (count := 8) qR12_16 pR12_8

private theorem pR12_0 : Dense.pack (R.take 8) 4549 28 1 2 vR12_8 = vL12_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR12_0 : Dense.pack R 4549 28 1 2 0 = vL12_0 :=
  Dense.first (count := 8) qR12_8 pR12_0

theorem joinedA12 : Dense.widePack L 4549 28 1 2 0 = Dense.widePack R 4549 28 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL12_0.trans qR12_0.symm

private noncomputable def vL13_104 : Nat :=
  sevenBlock! L 4549 22 1 3 104 5 0

private theorem qL13_104 : Dense.pack (L.drop 104) 4549 22 1 3 0 = vL13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL13_96 : Nat :=
  sevenBlock! L 4549 22 1 3 96 8 vL13_104

private theorem pL13_96 :
    Dense.pack ((L.drop 96).take 8) 4549 22 1 3 vL13_104 = vL13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_96 : Dense.pack (L.drop 96) 4549 22 1 3 0 = vL13_96 :=
  Dense.suffix (start := 96) (count := 8) qL13_104 pL13_96

private noncomputable def vL13_88 : Nat :=
  sevenBlock! L 4549 22 1 3 88 8 vL13_96

private theorem pL13_88 :
    Dense.pack ((L.drop 88).take 8) 4549 22 1 3 vL13_96 = vL13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_88 : Dense.pack (L.drop 88) 4549 22 1 3 0 = vL13_88 :=
  Dense.suffix (start := 88) (count := 8) qL13_96 pL13_88

private noncomputable def vL13_80 : Nat :=
  sevenBlock! L 4549 22 1 3 80 8 vL13_88

private theorem pL13_80 :
    Dense.pack ((L.drop 80).take 8) 4549 22 1 3 vL13_88 = vL13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_80 : Dense.pack (L.drop 80) 4549 22 1 3 0 = vL13_80 :=
  Dense.suffix (start := 80) (count := 8) qL13_88 pL13_80

private noncomputable def vL13_72 : Nat :=
  sevenBlock! L 4549 22 1 3 72 8 vL13_80

private theorem pL13_72 :
    Dense.pack ((L.drop 72).take 8) 4549 22 1 3 vL13_80 = vL13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_72 : Dense.pack (L.drop 72) 4549 22 1 3 0 = vL13_72 :=
  Dense.suffix (start := 72) (count := 8) qL13_80 pL13_72

private noncomputable def vL13_64 : Nat :=
  sevenBlock! L 4549 22 1 3 64 8 vL13_72

private theorem pL13_64 :
    Dense.pack ((L.drop 64).take 8) 4549 22 1 3 vL13_72 = vL13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_64 : Dense.pack (L.drop 64) 4549 22 1 3 0 = vL13_64 :=
  Dense.suffix (start := 64) (count := 8) qL13_72 pL13_64

private noncomputable def vL13_56 : Nat :=
  sevenBlock! L 4549 22 1 3 56 8 vL13_64

private theorem pL13_56 :
    Dense.pack ((L.drop 56).take 8) 4549 22 1 3 vL13_64 = vL13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_56 : Dense.pack (L.drop 56) 4549 22 1 3 0 = vL13_56 :=
  Dense.suffix (start := 56) (count := 8) qL13_64 pL13_56

private noncomputable def vL13_48 : Nat :=
  sevenBlock! L 4549 22 1 3 48 8 vL13_56

private theorem pL13_48 :
    Dense.pack ((L.drop 48).take 8) 4549 22 1 3 vL13_56 = vL13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_48 : Dense.pack (L.drop 48) 4549 22 1 3 0 = vL13_48 :=
  Dense.suffix (start := 48) (count := 8) qL13_56 pL13_48

private noncomputable def vL13_40 : Nat :=
  sevenBlock! L 4549 22 1 3 40 8 vL13_48

private theorem pL13_40 :
    Dense.pack ((L.drop 40).take 8) 4549 22 1 3 vL13_48 = vL13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_40 : Dense.pack (L.drop 40) 4549 22 1 3 0 = vL13_40 :=
  Dense.suffix (start := 40) (count := 8) qL13_48 pL13_40

private noncomputable def vL13_32 : Nat :=
  sevenBlock! L 4549 22 1 3 32 8 vL13_40

private theorem pL13_32 :
    Dense.pack ((L.drop 32).take 8) 4549 22 1 3 vL13_40 = vL13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_32 : Dense.pack (L.drop 32) 4549 22 1 3 0 = vL13_32 :=
  Dense.suffix (start := 32) (count := 8) qL13_40 pL13_32

private noncomputable def vL13_24 : Nat :=
  sevenBlock! L 4549 22 1 3 24 8 vL13_32

private theorem pL13_24 :
    Dense.pack ((L.drop 24).take 8) 4549 22 1 3 vL13_32 = vL13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_24 : Dense.pack (L.drop 24) 4549 22 1 3 0 = vL13_24 :=
  Dense.suffix (start := 24) (count := 8) qL13_32 pL13_24

private noncomputable def vL13_16 : Nat :=
  sevenBlock! L 4549 22 1 3 16 8 vL13_24

private theorem pL13_16 :
    Dense.pack ((L.drop 16).take 8) 4549 22 1 3 vL13_24 = vL13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_16 : Dense.pack (L.drop 16) 4549 22 1 3 0 = vL13_16 :=
  Dense.suffix (start := 16) (count := 8) qL13_24 pL13_16

private noncomputable def vL13_8 : Nat :=
  sevenBlock! L 4549 22 1 3 8 8 vL13_16

private theorem pL13_8 :
    Dense.pack ((L.drop 8).take 8) 4549 22 1 3 vL13_16 = vL13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_8 : Dense.pack (L.drop 8) 4549 22 1 3 0 = vL13_8 :=
  Dense.suffix (start := 8) (count := 8) qL13_16 pL13_8

private noncomputable def vL13_0 : Nat :=
  sevenBlock! L 4549 22 1 3 0 8 vL13_8

private theorem pL13_0 : Dense.pack (L.take 8) 4549 22 1 3 vL13_8 = vL13_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL13_0 : Dense.pack L 4549 22 1 3 0 = vL13_0 :=
  Dense.first (count := 8) qL13_8 pL13_0

private noncomputable def vR13_104 : Nat :=
  sevenBlock! R 4549 22 1 3 104 5 0

private theorem qR13_104 : Dense.pack (R.drop 104) 4549 22 1 3 0 = vR13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR13_96 : Nat :=
  sevenBlock! R 4549 22 1 3 96 8 vR13_104

private theorem pR13_96 :
    Dense.pack ((R.drop 96).take 8) 4549 22 1 3 vR13_104 = vR13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_96 : Dense.pack (R.drop 96) 4549 22 1 3 0 = vR13_96 :=
  Dense.suffix (start := 96) (count := 8) qR13_104 pR13_96

private noncomputable def vR13_88 : Nat :=
  sevenBlock! R 4549 22 1 3 88 8 vR13_96

private theorem pR13_88 :
    Dense.pack ((R.drop 88).take 8) 4549 22 1 3 vR13_96 = vR13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_88 : Dense.pack (R.drop 88) 4549 22 1 3 0 = vR13_88 :=
  Dense.suffix (start := 88) (count := 8) qR13_96 pR13_88

private noncomputable def vR13_80 : Nat :=
  sevenBlock! R 4549 22 1 3 80 8 vR13_88

private theorem pR13_80 :
    Dense.pack ((R.drop 80).take 8) 4549 22 1 3 vR13_88 = vR13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_80 : Dense.pack (R.drop 80) 4549 22 1 3 0 = vR13_80 :=
  Dense.suffix (start := 80) (count := 8) qR13_88 pR13_80

private noncomputable def vR13_72 : Nat :=
  sevenBlock! R 4549 22 1 3 72 8 vR13_80

private theorem pR13_72 :
    Dense.pack ((R.drop 72).take 8) 4549 22 1 3 vR13_80 = vR13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_72 : Dense.pack (R.drop 72) 4549 22 1 3 0 = vR13_72 :=
  Dense.suffix (start := 72) (count := 8) qR13_80 pR13_72

private noncomputable def vR13_64 : Nat :=
  sevenBlock! R 4549 22 1 3 64 8 vR13_72

private theorem pR13_64 :
    Dense.pack ((R.drop 64).take 8) 4549 22 1 3 vR13_72 = vR13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_64 : Dense.pack (R.drop 64) 4549 22 1 3 0 = vR13_64 :=
  Dense.suffix (start := 64) (count := 8) qR13_72 pR13_64

private noncomputable def vR13_56 : Nat :=
  sevenBlock! R 4549 22 1 3 56 8 vR13_64

private theorem pR13_56 :
    Dense.pack ((R.drop 56).take 8) 4549 22 1 3 vR13_64 = vR13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_56 : Dense.pack (R.drop 56) 4549 22 1 3 0 = vR13_56 :=
  Dense.suffix (start := 56) (count := 8) qR13_64 pR13_56

private noncomputable def vR13_48 : Nat :=
  sevenBlock! R 4549 22 1 3 48 8 vR13_56

private theorem pR13_48 :
    Dense.pack ((R.drop 48).take 8) 4549 22 1 3 vR13_56 = vR13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_48 : Dense.pack (R.drop 48) 4549 22 1 3 0 = vR13_48 :=
  Dense.suffix (start := 48) (count := 8) qR13_56 pR13_48

private noncomputable def vR13_40 : Nat :=
  sevenBlock! R 4549 22 1 3 40 8 vR13_48

private theorem pR13_40 :
    Dense.pack ((R.drop 40).take 8) 4549 22 1 3 vR13_48 = vR13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_40 : Dense.pack (R.drop 40) 4549 22 1 3 0 = vR13_40 :=
  Dense.suffix (start := 40) (count := 8) qR13_48 pR13_40

private noncomputable def vR13_32 : Nat :=
  sevenBlock! R 4549 22 1 3 32 8 vR13_40

private theorem pR13_32 :
    Dense.pack ((R.drop 32).take 8) 4549 22 1 3 vR13_40 = vR13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_32 : Dense.pack (R.drop 32) 4549 22 1 3 0 = vR13_32 :=
  Dense.suffix (start := 32) (count := 8) qR13_40 pR13_32

private noncomputable def vR13_24 : Nat :=
  sevenBlock! R 4549 22 1 3 24 8 vR13_32

private theorem pR13_24 :
    Dense.pack ((R.drop 24).take 8) 4549 22 1 3 vR13_32 = vR13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_24 : Dense.pack (R.drop 24) 4549 22 1 3 0 = vR13_24 :=
  Dense.suffix (start := 24) (count := 8) qR13_32 pR13_24

private noncomputable def vR13_16 : Nat :=
  sevenBlock! R 4549 22 1 3 16 8 vR13_24

private theorem pR13_16 :
    Dense.pack ((R.drop 16).take 8) 4549 22 1 3 vR13_24 = vR13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_16 : Dense.pack (R.drop 16) 4549 22 1 3 0 = vR13_16 :=
  Dense.suffix (start := 16) (count := 8) qR13_24 pR13_16

private noncomputable def vR13_8 : Nat :=
  sevenBlock! R 4549 22 1 3 8 8 vR13_16

private theorem pR13_8 :
    Dense.pack ((R.drop 8).take 8) 4549 22 1 3 vR13_16 = vR13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_8 : Dense.pack (R.drop 8) 4549 22 1 3 0 = vR13_8 :=
  Dense.suffix (start := 8) (count := 8) qR13_16 pR13_8

private theorem pR13_0 : Dense.pack (R.take 8) 4549 22 1 3 vR13_8 = vL13_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR13_0 : Dense.pack R 4549 22 1 3 0 = vL13_0 :=
  Dense.first (count := 8) qR13_8 pR13_0

theorem joinedA13 : Dense.widePack L 4549 22 1 3 0 = Dense.widePack R 4549 22 1 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL13_0.trans qR13_0.symm

private noncomputable def vL14_104 : Nat :=
  sevenBlock! L 4549 24 1 4 104 5 0

private theorem qL14_104 : Dense.pack (L.drop 104) 4549 24 1 4 0 = vL14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL14_96 : Nat :=
  sevenBlock! L 4549 24 1 4 96 8 vL14_104

private theorem pL14_96 :
    Dense.pack ((L.drop 96).take 8) 4549 24 1 4 vL14_104 = vL14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_96 : Dense.pack (L.drop 96) 4549 24 1 4 0 = vL14_96 :=
  Dense.suffix (start := 96) (count := 8) qL14_104 pL14_96

private noncomputable def vL14_88 : Nat :=
  sevenBlock! L 4549 24 1 4 88 8 vL14_96

private theorem pL14_88 :
    Dense.pack ((L.drop 88).take 8) 4549 24 1 4 vL14_96 = vL14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_88 : Dense.pack (L.drop 88) 4549 24 1 4 0 = vL14_88 :=
  Dense.suffix (start := 88) (count := 8) qL14_96 pL14_88

private noncomputable def vL14_80 : Nat :=
  sevenBlock! L 4549 24 1 4 80 8 vL14_88

private theorem pL14_80 :
    Dense.pack ((L.drop 80).take 8) 4549 24 1 4 vL14_88 = vL14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_80 : Dense.pack (L.drop 80) 4549 24 1 4 0 = vL14_80 :=
  Dense.suffix (start := 80) (count := 8) qL14_88 pL14_80

private noncomputable def vL14_72 : Nat :=
  sevenBlock! L 4549 24 1 4 72 8 vL14_80

private theorem pL14_72 :
    Dense.pack ((L.drop 72).take 8) 4549 24 1 4 vL14_80 = vL14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_72 : Dense.pack (L.drop 72) 4549 24 1 4 0 = vL14_72 :=
  Dense.suffix (start := 72) (count := 8) qL14_80 pL14_72

private noncomputable def vL14_64 : Nat :=
  sevenBlock! L 4549 24 1 4 64 8 vL14_72

private theorem pL14_64 :
    Dense.pack ((L.drop 64).take 8) 4549 24 1 4 vL14_72 = vL14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_64 : Dense.pack (L.drop 64) 4549 24 1 4 0 = vL14_64 :=
  Dense.suffix (start := 64) (count := 8) qL14_72 pL14_64

private noncomputable def vL14_56 : Nat :=
  sevenBlock! L 4549 24 1 4 56 8 vL14_64

private theorem pL14_56 :
    Dense.pack ((L.drop 56).take 8) 4549 24 1 4 vL14_64 = vL14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_56 : Dense.pack (L.drop 56) 4549 24 1 4 0 = vL14_56 :=
  Dense.suffix (start := 56) (count := 8) qL14_64 pL14_56

private noncomputable def vL14_48 : Nat :=
  sevenBlock! L 4549 24 1 4 48 8 vL14_56

private theorem pL14_48 :
    Dense.pack ((L.drop 48).take 8) 4549 24 1 4 vL14_56 = vL14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_48 : Dense.pack (L.drop 48) 4549 24 1 4 0 = vL14_48 :=
  Dense.suffix (start := 48) (count := 8) qL14_56 pL14_48

private noncomputable def vL14_40 : Nat :=
  sevenBlock! L 4549 24 1 4 40 8 vL14_48

private theorem pL14_40 :
    Dense.pack ((L.drop 40).take 8) 4549 24 1 4 vL14_48 = vL14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_40 : Dense.pack (L.drop 40) 4549 24 1 4 0 = vL14_40 :=
  Dense.suffix (start := 40) (count := 8) qL14_48 pL14_40

private noncomputable def vL14_32 : Nat :=
  sevenBlock! L 4549 24 1 4 32 8 vL14_40

private theorem pL14_32 :
    Dense.pack ((L.drop 32).take 8) 4549 24 1 4 vL14_40 = vL14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_32 : Dense.pack (L.drop 32) 4549 24 1 4 0 = vL14_32 :=
  Dense.suffix (start := 32) (count := 8) qL14_40 pL14_32

private noncomputable def vL14_24 : Nat :=
  sevenBlock! L 4549 24 1 4 24 8 vL14_32

private theorem pL14_24 :
    Dense.pack ((L.drop 24).take 8) 4549 24 1 4 vL14_32 = vL14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_24 : Dense.pack (L.drop 24) 4549 24 1 4 0 = vL14_24 :=
  Dense.suffix (start := 24) (count := 8) qL14_32 pL14_24

private noncomputable def vL14_16 : Nat :=
  sevenBlock! L 4549 24 1 4 16 8 vL14_24

private theorem pL14_16 :
    Dense.pack ((L.drop 16).take 8) 4549 24 1 4 vL14_24 = vL14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_16 : Dense.pack (L.drop 16) 4549 24 1 4 0 = vL14_16 :=
  Dense.suffix (start := 16) (count := 8) qL14_24 pL14_16

private noncomputable def vL14_8 : Nat :=
  sevenBlock! L 4549 24 1 4 8 8 vL14_16

private theorem pL14_8 :
    Dense.pack ((L.drop 8).take 8) 4549 24 1 4 vL14_16 = vL14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_8 : Dense.pack (L.drop 8) 4549 24 1 4 0 = vL14_8 :=
  Dense.suffix (start := 8) (count := 8) qL14_16 pL14_8

private noncomputable def vL14_0 : Nat :=
  sevenBlock! L 4549 24 1 4 0 8 vL14_8

private theorem pL14_0 : Dense.pack (L.take 8) 4549 24 1 4 vL14_8 = vL14_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL14_0 : Dense.pack L 4549 24 1 4 0 = vL14_0 :=
  Dense.first (count := 8) qL14_8 pL14_0

private noncomputable def vR14_104 : Nat :=
  sevenBlock! R 4549 24 1 4 104 5 0

private theorem qR14_104 : Dense.pack (R.drop 104) 4549 24 1 4 0 = vR14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR14_96 : Nat :=
  sevenBlock! R 4549 24 1 4 96 8 vR14_104

private theorem pR14_96 :
    Dense.pack ((R.drop 96).take 8) 4549 24 1 4 vR14_104 = vR14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_96 : Dense.pack (R.drop 96) 4549 24 1 4 0 = vR14_96 :=
  Dense.suffix (start := 96) (count := 8) qR14_104 pR14_96

private noncomputable def vR14_88 : Nat :=
  sevenBlock! R 4549 24 1 4 88 8 vR14_96

private theorem pR14_88 :
    Dense.pack ((R.drop 88).take 8) 4549 24 1 4 vR14_96 = vR14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_88 : Dense.pack (R.drop 88) 4549 24 1 4 0 = vR14_88 :=
  Dense.suffix (start := 88) (count := 8) qR14_96 pR14_88

private noncomputable def vR14_80 : Nat :=
  sevenBlock! R 4549 24 1 4 80 8 vR14_88

private theorem pR14_80 :
    Dense.pack ((R.drop 80).take 8) 4549 24 1 4 vR14_88 = vR14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_80 : Dense.pack (R.drop 80) 4549 24 1 4 0 = vR14_80 :=
  Dense.suffix (start := 80) (count := 8) qR14_88 pR14_80

private noncomputable def vR14_72 : Nat :=
  sevenBlock! R 4549 24 1 4 72 8 vR14_80

private theorem pR14_72 :
    Dense.pack ((R.drop 72).take 8) 4549 24 1 4 vR14_80 = vR14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_72 : Dense.pack (R.drop 72) 4549 24 1 4 0 = vR14_72 :=
  Dense.suffix (start := 72) (count := 8) qR14_80 pR14_72

private noncomputable def vR14_64 : Nat :=
  sevenBlock! R 4549 24 1 4 64 8 vR14_72

private theorem pR14_64 :
    Dense.pack ((R.drop 64).take 8) 4549 24 1 4 vR14_72 = vR14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_64 : Dense.pack (R.drop 64) 4549 24 1 4 0 = vR14_64 :=
  Dense.suffix (start := 64) (count := 8) qR14_72 pR14_64

private noncomputable def vR14_56 : Nat :=
  sevenBlock! R 4549 24 1 4 56 8 vR14_64

private theorem pR14_56 :
    Dense.pack ((R.drop 56).take 8) 4549 24 1 4 vR14_64 = vR14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_56 : Dense.pack (R.drop 56) 4549 24 1 4 0 = vR14_56 :=
  Dense.suffix (start := 56) (count := 8) qR14_64 pR14_56

private noncomputable def vR14_48 : Nat :=
  sevenBlock! R 4549 24 1 4 48 8 vR14_56

private theorem pR14_48 :
    Dense.pack ((R.drop 48).take 8) 4549 24 1 4 vR14_56 = vR14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_48 : Dense.pack (R.drop 48) 4549 24 1 4 0 = vR14_48 :=
  Dense.suffix (start := 48) (count := 8) qR14_56 pR14_48

private noncomputable def vR14_40 : Nat :=
  sevenBlock! R 4549 24 1 4 40 8 vR14_48

private theorem pR14_40 :
    Dense.pack ((R.drop 40).take 8) 4549 24 1 4 vR14_48 = vR14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_40 : Dense.pack (R.drop 40) 4549 24 1 4 0 = vR14_40 :=
  Dense.suffix (start := 40) (count := 8) qR14_48 pR14_40

private noncomputable def vR14_32 : Nat :=
  sevenBlock! R 4549 24 1 4 32 8 vR14_40

private theorem pR14_32 :
    Dense.pack ((R.drop 32).take 8) 4549 24 1 4 vR14_40 = vR14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_32 : Dense.pack (R.drop 32) 4549 24 1 4 0 = vR14_32 :=
  Dense.suffix (start := 32) (count := 8) qR14_40 pR14_32

private noncomputable def vR14_24 : Nat :=
  sevenBlock! R 4549 24 1 4 24 8 vR14_32

private theorem pR14_24 :
    Dense.pack ((R.drop 24).take 8) 4549 24 1 4 vR14_32 = vR14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_24 : Dense.pack (R.drop 24) 4549 24 1 4 0 = vR14_24 :=
  Dense.suffix (start := 24) (count := 8) qR14_32 pR14_24

private noncomputable def vR14_16 : Nat :=
  sevenBlock! R 4549 24 1 4 16 8 vR14_24

private theorem pR14_16 :
    Dense.pack ((R.drop 16).take 8) 4549 24 1 4 vR14_24 = vR14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_16 : Dense.pack (R.drop 16) 4549 24 1 4 0 = vR14_16 :=
  Dense.suffix (start := 16) (count := 8) qR14_24 pR14_16

private noncomputable def vR14_8 : Nat :=
  sevenBlock! R 4549 24 1 4 8 8 vR14_16

private theorem pR14_8 :
    Dense.pack ((R.drop 8).take 8) 4549 24 1 4 vR14_16 = vR14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_8 : Dense.pack (R.drop 8) 4549 24 1 4 0 = vR14_8 :=
  Dense.suffix (start := 8) (count := 8) qR14_16 pR14_8

private theorem pR14_0 : Dense.pack (R.take 8) 4549 24 1 4 vR14_8 = vL14_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR14_0 : Dense.pack R 4549 24 1 4 0 = vL14_0 :=
  Dense.first (count := 8) qR14_8 pR14_0

theorem joinedA14 : Dense.widePack L 4549 24 1 4 0 = Dense.widePack R 4549 24 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL14_0.trans qR14_0.symm

private noncomputable def vL15_104 : Nat :=
  sevenBlock! L 4549 1 1 5 104 5 0

private theorem qL15_104 : Dense.pack (L.drop 104) 4549 1 1 5 0 = vL15_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL15_96 : Nat :=
  sevenBlock! L 4549 1 1 5 96 8 vL15_104

private theorem pL15_96 :
    Dense.pack ((L.drop 96).take 8) 4549 1 1 5 vL15_104 = vL15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_96 : Dense.pack (L.drop 96) 4549 1 1 5 0 = vL15_96 :=
  Dense.suffix (start := 96) (count := 8) qL15_104 pL15_96

private noncomputable def vL15_88 : Nat :=
  sevenBlock! L 4549 1 1 5 88 8 vL15_96

private theorem pL15_88 :
    Dense.pack ((L.drop 88).take 8) 4549 1 1 5 vL15_96 = vL15_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_88 : Dense.pack (L.drop 88) 4549 1 1 5 0 = vL15_88 :=
  Dense.suffix (start := 88) (count := 8) qL15_96 pL15_88

private noncomputable def vL15_80 : Nat :=
  sevenBlock! L 4549 1 1 5 80 8 vL15_88

private theorem pL15_80 :
    Dense.pack ((L.drop 80).take 8) 4549 1 1 5 vL15_88 = vL15_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_80 : Dense.pack (L.drop 80) 4549 1 1 5 0 = vL15_80 :=
  Dense.suffix (start := 80) (count := 8) qL15_88 pL15_80

private noncomputable def vL15_72 : Nat :=
  sevenBlock! L 4549 1 1 5 72 8 vL15_80

private theorem pL15_72 :
    Dense.pack ((L.drop 72).take 8) 4549 1 1 5 vL15_80 = vL15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_72 : Dense.pack (L.drop 72) 4549 1 1 5 0 = vL15_72 :=
  Dense.suffix (start := 72) (count := 8) qL15_80 pL15_72

private noncomputable def vL15_64 : Nat :=
  sevenBlock! L 4549 1 1 5 64 8 vL15_72

private theorem pL15_64 :
    Dense.pack ((L.drop 64).take 8) 4549 1 1 5 vL15_72 = vL15_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_64 : Dense.pack (L.drop 64) 4549 1 1 5 0 = vL15_64 :=
  Dense.suffix (start := 64) (count := 8) qL15_72 pL15_64

private noncomputable def vL15_56 : Nat :=
  sevenBlock! L 4549 1 1 5 56 8 vL15_64

private theorem pL15_56 :
    Dense.pack ((L.drop 56).take 8) 4549 1 1 5 vL15_64 = vL15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_56 : Dense.pack (L.drop 56) 4549 1 1 5 0 = vL15_56 :=
  Dense.suffix (start := 56) (count := 8) qL15_64 pL15_56

private noncomputable def vL15_48 : Nat :=
  sevenBlock! L 4549 1 1 5 48 8 vL15_56

private theorem pL15_48 :
    Dense.pack ((L.drop 48).take 8) 4549 1 1 5 vL15_56 = vL15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_48 : Dense.pack (L.drop 48) 4549 1 1 5 0 = vL15_48 :=
  Dense.suffix (start := 48) (count := 8) qL15_56 pL15_48

private noncomputable def vL15_40 : Nat :=
  sevenBlock! L 4549 1 1 5 40 8 vL15_48

private theorem pL15_40 :
    Dense.pack ((L.drop 40).take 8) 4549 1 1 5 vL15_48 = vL15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_40 : Dense.pack (L.drop 40) 4549 1 1 5 0 = vL15_40 :=
  Dense.suffix (start := 40) (count := 8) qL15_48 pL15_40

private noncomputable def vL15_32 : Nat :=
  sevenBlock! L 4549 1 1 5 32 8 vL15_40

private theorem pL15_32 :
    Dense.pack ((L.drop 32).take 8) 4549 1 1 5 vL15_40 = vL15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_32 : Dense.pack (L.drop 32) 4549 1 1 5 0 = vL15_32 :=
  Dense.suffix (start := 32) (count := 8) qL15_40 pL15_32

private noncomputable def vL15_24 : Nat :=
  sevenBlock! L 4549 1 1 5 24 8 vL15_32

private theorem pL15_24 :
    Dense.pack ((L.drop 24).take 8) 4549 1 1 5 vL15_32 = vL15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_24 : Dense.pack (L.drop 24) 4549 1 1 5 0 = vL15_24 :=
  Dense.suffix (start := 24) (count := 8) qL15_32 pL15_24

private noncomputable def vL15_16 : Nat :=
  sevenBlock! L 4549 1 1 5 16 8 vL15_24

private theorem pL15_16 :
    Dense.pack ((L.drop 16).take 8) 4549 1 1 5 vL15_24 = vL15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_16 : Dense.pack (L.drop 16) 4549 1 1 5 0 = vL15_16 :=
  Dense.suffix (start := 16) (count := 8) qL15_24 pL15_16

private noncomputable def vL15_8 : Nat :=
  sevenBlock! L 4549 1 1 5 8 8 vL15_16

private theorem pL15_8 :
    Dense.pack ((L.drop 8).take 8) 4549 1 1 5 vL15_16 = vL15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_8 : Dense.pack (L.drop 8) 4549 1 1 5 0 = vL15_8 :=
  Dense.suffix (start := 8) (count := 8) qL15_16 pL15_8

private noncomputable def vL15_0 : Nat :=
  sevenBlock! L 4549 1 1 5 0 8 vL15_8

private theorem pL15_0 : Dense.pack (L.take 8) 4549 1 1 5 vL15_8 = vL15_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL15_0 : Dense.pack L 4549 1 1 5 0 = vL15_0 :=
  Dense.first (count := 8) qL15_8 pL15_0

private noncomputable def vR15_104 : Nat :=
  sevenBlock! R 4549 1 1 5 104 5 0

private theorem qR15_104 : Dense.pack (R.drop 104) 4549 1 1 5 0 = vR15_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR15_96 : Nat :=
  sevenBlock! R 4549 1 1 5 96 8 vR15_104

private theorem pR15_96 :
    Dense.pack ((R.drop 96).take 8) 4549 1 1 5 vR15_104 = vR15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_96 : Dense.pack (R.drop 96) 4549 1 1 5 0 = vR15_96 :=
  Dense.suffix (start := 96) (count := 8) qR15_104 pR15_96

private noncomputable def vR15_88 : Nat :=
  sevenBlock! R 4549 1 1 5 88 8 vR15_96

private theorem pR15_88 :
    Dense.pack ((R.drop 88).take 8) 4549 1 1 5 vR15_96 = vR15_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_88 : Dense.pack (R.drop 88) 4549 1 1 5 0 = vR15_88 :=
  Dense.suffix (start := 88) (count := 8) qR15_96 pR15_88

private noncomputable def vR15_80 : Nat :=
  sevenBlock! R 4549 1 1 5 80 8 vR15_88

private theorem pR15_80 :
    Dense.pack ((R.drop 80).take 8) 4549 1 1 5 vR15_88 = vR15_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_80 : Dense.pack (R.drop 80) 4549 1 1 5 0 = vR15_80 :=
  Dense.suffix (start := 80) (count := 8) qR15_88 pR15_80

private noncomputable def vR15_72 : Nat :=
  sevenBlock! R 4549 1 1 5 72 8 vR15_80

private theorem pR15_72 :
    Dense.pack ((R.drop 72).take 8) 4549 1 1 5 vR15_80 = vR15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_72 : Dense.pack (R.drop 72) 4549 1 1 5 0 = vR15_72 :=
  Dense.suffix (start := 72) (count := 8) qR15_80 pR15_72

private noncomputable def vR15_64 : Nat :=
  sevenBlock! R 4549 1 1 5 64 8 vR15_72

private theorem pR15_64 :
    Dense.pack ((R.drop 64).take 8) 4549 1 1 5 vR15_72 = vR15_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_64 : Dense.pack (R.drop 64) 4549 1 1 5 0 = vR15_64 :=
  Dense.suffix (start := 64) (count := 8) qR15_72 pR15_64

private noncomputable def vR15_56 : Nat :=
  sevenBlock! R 4549 1 1 5 56 8 vR15_64

private theorem pR15_56 :
    Dense.pack ((R.drop 56).take 8) 4549 1 1 5 vR15_64 = vR15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_56 : Dense.pack (R.drop 56) 4549 1 1 5 0 = vR15_56 :=
  Dense.suffix (start := 56) (count := 8) qR15_64 pR15_56

private noncomputable def vR15_48 : Nat :=
  sevenBlock! R 4549 1 1 5 48 8 vR15_56

private theorem pR15_48 :
    Dense.pack ((R.drop 48).take 8) 4549 1 1 5 vR15_56 = vR15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_48 : Dense.pack (R.drop 48) 4549 1 1 5 0 = vR15_48 :=
  Dense.suffix (start := 48) (count := 8) qR15_56 pR15_48

private noncomputable def vR15_40 : Nat :=
  sevenBlock! R 4549 1 1 5 40 8 vR15_48

private theorem pR15_40 :
    Dense.pack ((R.drop 40).take 8) 4549 1 1 5 vR15_48 = vR15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_40 : Dense.pack (R.drop 40) 4549 1 1 5 0 = vR15_40 :=
  Dense.suffix (start := 40) (count := 8) qR15_48 pR15_40

private noncomputable def vR15_32 : Nat :=
  sevenBlock! R 4549 1 1 5 32 8 vR15_40

private theorem pR15_32 :
    Dense.pack ((R.drop 32).take 8) 4549 1 1 5 vR15_40 = vR15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_32 : Dense.pack (R.drop 32) 4549 1 1 5 0 = vR15_32 :=
  Dense.suffix (start := 32) (count := 8) qR15_40 pR15_32

private noncomputable def vR15_24 : Nat :=
  sevenBlock! R 4549 1 1 5 24 8 vR15_32

private theorem pR15_24 :
    Dense.pack ((R.drop 24).take 8) 4549 1 1 5 vR15_32 = vR15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_24 : Dense.pack (R.drop 24) 4549 1 1 5 0 = vR15_24 :=
  Dense.suffix (start := 24) (count := 8) qR15_32 pR15_24

private noncomputable def vR15_16 : Nat :=
  sevenBlock! R 4549 1 1 5 16 8 vR15_24

private theorem pR15_16 :
    Dense.pack ((R.drop 16).take 8) 4549 1 1 5 vR15_24 = vR15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_16 : Dense.pack (R.drop 16) 4549 1 1 5 0 = vR15_16 :=
  Dense.suffix (start := 16) (count := 8) qR15_24 pR15_16

private noncomputable def vR15_8 : Nat :=
  sevenBlock! R 4549 1 1 5 8 8 vR15_16

private theorem pR15_8 :
    Dense.pack ((R.drop 8).take 8) 4549 1 1 5 vR15_16 = vR15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_8 : Dense.pack (R.drop 8) 4549 1 1 5 0 = vR15_8 :=
  Dense.suffix (start := 8) (count := 8) qR15_16 pR15_8

private theorem pR15_0 : Dense.pack (R.take 8) 4549 1 1 5 vR15_8 = vL15_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR15_0 : Dense.pack R 4549 1 1 5 0 = vL15_0 :=
  Dense.first (count := 8) qR15_8 pR15_0

theorem joinedA15 : Dense.widePack L 4549 1 1 5 0 = Dense.widePack R 4549 1 1 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL15_0.trans qR15_0.symm

private noncomputable def vL16_104 : Nat :=
  sevenBlock! L 4549 7 1 6 104 5 0

private theorem qL16_104 : Dense.pack (L.drop 104) 4549 7 1 6 0 = vL16_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL16_96 : Nat :=
  sevenBlock! L 4549 7 1 6 96 8 vL16_104

private theorem pL16_96 :
    Dense.pack ((L.drop 96).take 8) 4549 7 1 6 vL16_104 = vL16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_96 : Dense.pack (L.drop 96) 4549 7 1 6 0 = vL16_96 :=
  Dense.suffix (start := 96) (count := 8) qL16_104 pL16_96

private noncomputable def vL16_88 : Nat :=
  sevenBlock! L 4549 7 1 6 88 8 vL16_96

private theorem pL16_88 :
    Dense.pack ((L.drop 88).take 8) 4549 7 1 6 vL16_96 = vL16_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_88 : Dense.pack (L.drop 88) 4549 7 1 6 0 = vL16_88 :=
  Dense.suffix (start := 88) (count := 8) qL16_96 pL16_88

private noncomputable def vL16_80 : Nat :=
  sevenBlock! L 4549 7 1 6 80 8 vL16_88

private theorem pL16_80 :
    Dense.pack ((L.drop 80).take 8) 4549 7 1 6 vL16_88 = vL16_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_80 : Dense.pack (L.drop 80) 4549 7 1 6 0 = vL16_80 :=
  Dense.suffix (start := 80) (count := 8) qL16_88 pL16_80

private noncomputable def vL16_72 : Nat :=
  sevenBlock! L 4549 7 1 6 72 8 vL16_80

private theorem pL16_72 :
    Dense.pack ((L.drop 72).take 8) 4549 7 1 6 vL16_80 = vL16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_72 : Dense.pack (L.drop 72) 4549 7 1 6 0 = vL16_72 :=
  Dense.suffix (start := 72) (count := 8) qL16_80 pL16_72

private noncomputable def vL16_64 : Nat :=
  sevenBlock! L 4549 7 1 6 64 8 vL16_72

private theorem pL16_64 :
    Dense.pack ((L.drop 64).take 8) 4549 7 1 6 vL16_72 = vL16_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_64 : Dense.pack (L.drop 64) 4549 7 1 6 0 = vL16_64 :=
  Dense.suffix (start := 64) (count := 8) qL16_72 pL16_64

private noncomputable def vL16_56 : Nat :=
  sevenBlock! L 4549 7 1 6 56 8 vL16_64

private theorem pL16_56 :
    Dense.pack ((L.drop 56).take 8) 4549 7 1 6 vL16_64 = vL16_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_56 : Dense.pack (L.drop 56) 4549 7 1 6 0 = vL16_56 :=
  Dense.suffix (start := 56) (count := 8) qL16_64 pL16_56

private noncomputable def vL16_48 : Nat :=
  sevenBlock! L 4549 7 1 6 48 8 vL16_56

private theorem pL16_48 :
    Dense.pack ((L.drop 48).take 8) 4549 7 1 6 vL16_56 = vL16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_48 : Dense.pack (L.drop 48) 4549 7 1 6 0 = vL16_48 :=
  Dense.suffix (start := 48) (count := 8) qL16_56 pL16_48

private noncomputable def vL16_40 : Nat :=
  sevenBlock! L 4549 7 1 6 40 8 vL16_48

private theorem pL16_40 :
    Dense.pack ((L.drop 40).take 8) 4549 7 1 6 vL16_48 = vL16_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_40 : Dense.pack (L.drop 40) 4549 7 1 6 0 = vL16_40 :=
  Dense.suffix (start := 40) (count := 8) qL16_48 pL16_40

private noncomputable def vL16_32 : Nat :=
  sevenBlock! L 4549 7 1 6 32 8 vL16_40

private theorem pL16_32 :
    Dense.pack ((L.drop 32).take 8) 4549 7 1 6 vL16_40 = vL16_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_32 : Dense.pack (L.drop 32) 4549 7 1 6 0 = vL16_32 :=
  Dense.suffix (start := 32) (count := 8) qL16_40 pL16_32

private noncomputable def vL16_24 : Nat :=
  sevenBlock! L 4549 7 1 6 24 8 vL16_32

private theorem pL16_24 :
    Dense.pack ((L.drop 24).take 8) 4549 7 1 6 vL16_32 = vL16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_24 : Dense.pack (L.drop 24) 4549 7 1 6 0 = vL16_24 :=
  Dense.suffix (start := 24) (count := 8) qL16_32 pL16_24

private noncomputable def vL16_16 : Nat :=
  sevenBlock! L 4549 7 1 6 16 8 vL16_24

private theorem pL16_16 :
    Dense.pack ((L.drop 16).take 8) 4549 7 1 6 vL16_24 = vL16_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_16 : Dense.pack (L.drop 16) 4549 7 1 6 0 = vL16_16 :=
  Dense.suffix (start := 16) (count := 8) qL16_24 pL16_16

private noncomputable def vL16_8 : Nat :=
  sevenBlock! L 4549 7 1 6 8 8 vL16_16

private theorem pL16_8 :
    Dense.pack ((L.drop 8).take 8) 4549 7 1 6 vL16_16 = vL16_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_8 : Dense.pack (L.drop 8) 4549 7 1 6 0 = vL16_8 :=
  Dense.suffix (start := 8) (count := 8) qL16_16 pL16_8

private noncomputable def vL16_0 : Nat :=
  sevenBlock! L 4549 7 1 6 0 8 vL16_8

private theorem pL16_0 : Dense.pack (L.take 8) 4549 7 1 6 vL16_8 = vL16_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL16_0 : Dense.pack L 4549 7 1 6 0 = vL16_0 :=
  Dense.first (count := 8) qL16_8 pL16_0

private noncomputable def vR16_104 : Nat :=
  sevenBlock! R 4549 7 1 6 104 5 0

private theorem qR16_104 : Dense.pack (R.drop 104) 4549 7 1 6 0 = vR16_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR16_96 : Nat :=
  sevenBlock! R 4549 7 1 6 96 8 vR16_104

private theorem pR16_96 :
    Dense.pack ((R.drop 96).take 8) 4549 7 1 6 vR16_104 = vR16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_96 : Dense.pack (R.drop 96) 4549 7 1 6 0 = vR16_96 :=
  Dense.suffix (start := 96) (count := 8) qR16_104 pR16_96

private noncomputable def vR16_88 : Nat :=
  sevenBlock! R 4549 7 1 6 88 8 vR16_96

private theorem pR16_88 :
    Dense.pack ((R.drop 88).take 8) 4549 7 1 6 vR16_96 = vR16_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_88 : Dense.pack (R.drop 88) 4549 7 1 6 0 = vR16_88 :=
  Dense.suffix (start := 88) (count := 8) qR16_96 pR16_88

private noncomputable def vR16_80 : Nat :=
  sevenBlock! R 4549 7 1 6 80 8 vR16_88

private theorem pR16_80 :
    Dense.pack ((R.drop 80).take 8) 4549 7 1 6 vR16_88 = vR16_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_80 : Dense.pack (R.drop 80) 4549 7 1 6 0 = vR16_80 :=
  Dense.suffix (start := 80) (count := 8) qR16_88 pR16_80

private noncomputable def vR16_72 : Nat :=
  sevenBlock! R 4549 7 1 6 72 8 vR16_80

private theorem pR16_72 :
    Dense.pack ((R.drop 72).take 8) 4549 7 1 6 vR16_80 = vR16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_72 : Dense.pack (R.drop 72) 4549 7 1 6 0 = vR16_72 :=
  Dense.suffix (start := 72) (count := 8) qR16_80 pR16_72

private noncomputable def vR16_64 : Nat :=
  sevenBlock! R 4549 7 1 6 64 8 vR16_72

private theorem pR16_64 :
    Dense.pack ((R.drop 64).take 8) 4549 7 1 6 vR16_72 = vR16_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_64 : Dense.pack (R.drop 64) 4549 7 1 6 0 = vR16_64 :=
  Dense.suffix (start := 64) (count := 8) qR16_72 pR16_64

private noncomputable def vR16_56 : Nat :=
  sevenBlock! R 4549 7 1 6 56 8 vR16_64

private theorem pR16_56 :
    Dense.pack ((R.drop 56).take 8) 4549 7 1 6 vR16_64 = vR16_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_56 : Dense.pack (R.drop 56) 4549 7 1 6 0 = vR16_56 :=
  Dense.suffix (start := 56) (count := 8) qR16_64 pR16_56

private noncomputable def vR16_48 : Nat :=
  sevenBlock! R 4549 7 1 6 48 8 vR16_56

private theorem pR16_48 :
    Dense.pack ((R.drop 48).take 8) 4549 7 1 6 vR16_56 = vR16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_48 : Dense.pack (R.drop 48) 4549 7 1 6 0 = vR16_48 :=
  Dense.suffix (start := 48) (count := 8) qR16_56 pR16_48

private noncomputable def vR16_40 : Nat :=
  sevenBlock! R 4549 7 1 6 40 8 vR16_48

private theorem pR16_40 :
    Dense.pack ((R.drop 40).take 8) 4549 7 1 6 vR16_48 = vR16_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_40 : Dense.pack (R.drop 40) 4549 7 1 6 0 = vR16_40 :=
  Dense.suffix (start := 40) (count := 8) qR16_48 pR16_40

private noncomputable def vR16_32 : Nat :=
  sevenBlock! R 4549 7 1 6 32 8 vR16_40

private theorem pR16_32 :
    Dense.pack ((R.drop 32).take 8) 4549 7 1 6 vR16_40 = vR16_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_32 : Dense.pack (R.drop 32) 4549 7 1 6 0 = vR16_32 :=
  Dense.suffix (start := 32) (count := 8) qR16_40 pR16_32

private noncomputable def vR16_24 : Nat :=
  sevenBlock! R 4549 7 1 6 24 8 vR16_32

private theorem pR16_24 :
    Dense.pack ((R.drop 24).take 8) 4549 7 1 6 vR16_32 = vR16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_24 : Dense.pack (R.drop 24) 4549 7 1 6 0 = vR16_24 :=
  Dense.suffix (start := 24) (count := 8) qR16_32 pR16_24

private noncomputable def vR16_16 : Nat :=
  sevenBlock! R 4549 7 1 6 16 8 vR16_24

private theorem pR16_16 :
    Dense.pack ((R.drop 16).take 8) 4549 7 1 6 vR16_24 = vR16_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_16 : Dense.pack (R.drop 16) 4549 7 1 6 0 = vR16_16 :=
  Dense.suffix (start := 16) (count := 8) qR16_24 pR16_16

private noncomputable def vR16_8 : Nat :=
  sevenBlock! R 4549 7 1 6 8 8 vR16_16

private theorem pR16_8 :
    Dense.pack ((R.drop 8).take 8) 4549 7 1 6 vR16_16 = vR16_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_8 : Dense.pack (R.drop 8) 4549 7 1 6 0 = vR16_8 :=
  Dense.suffix (start := 8) (count := 8) qR16_16 pR16_8

private theorem pR16_0 : Dense.pack (R.take 8) 4549 7 1 6 vR16_8 = vL16_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR16_0 : Dense.pack R 4549 7 1 6 0 = vL16_0 :=
  Dense.first (count := 8) qR16_8 pR16_0

theorem joinedA16 : Dense.widePack L 4549 7 1 6 0 = Dense.widePack R 4549 7 1 6 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL16_0.trans qR16_0.symm

end Erdos699.Peaks.Eight.Flip1206.Poly
