module

public import Erdos699.EightPoly1304AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 0
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P1304Case106
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL00_104 : Nat :=
  sevenBlock! L 2007 24 0 0 104 3 0

private theorem qL00_104 : Dense.pack (L.drop 104) 2007 24 0 0 0 = vL00_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL00_96 : Nat :=
  sevenBlock! L 2007 24 0 0 96 8 vL00_104

private theorem pL00_96 :
    Dense.pack ((L.drop 96).take 8) 2007 24 0 0 vL00_104 = vL00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_96 : Dense.pack (L.drop 96) 2007 24 0 0 0 = vL00_96 :=
  Dense.suffix (start := 96) (count := 8) qL00_104 pL00_96

private noncomputable def vL00_88 : Nat :=
  sevenBlock! L 2007 24 0 0 88 8 vL00_96

private theorem pL00_88 :
    Dense.pack ((L.drop 88).take 8) 2007 24 0 0 vL00_96 = vL00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_88 : Dense.pack (L.drop 88) 2007 24 0 0 0 = vL00_88 :=
  Dense.suffix (start := 88) (count := 8) qL00_96 pL00_88

private noncomputable def vL00_80 : Nat :=
  sevenBlock! L 2007 24 0 0 80 8 vL00_88

private theorem pL00_80 :
    Dense.pack ((L.drop 80).take 8) 2007 24 0 0 vL00_88 = vL00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_80 : Dense.pack (L.drop 80) 2007 24 0 0 0 = vL00_80 :=
  Dense.suffix (start := 80) (count := 8) qL00_88 pL00_80

private noncomputable def vL00_72 : Nat :=
  sevenBlock! L 2007 24 0 0 72 8 vL00_80

private theorem pL00_72 :
    Dense.pack ((L.drop 72).take 8) 2007 24 0 0 vL00_80 = vL00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_72 : Dense.pack (L.drop 72) 2007 24 0 0 0 = vL00_72 :=
  Dense.suffix (start := 72) (count := 8) qL00_80 pL00_72

private noncomputable def vL00_64 : Nat :=
  sevenBlock! L 2007 24 0 0 64 8 vL00_72

private theorem pL00_64 :
    Dense.pack ((L.drop 64).take 8) 2007 24 0 0 vL00_72 = vL00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_64 : Dense.pack (L.drop 64) 2007 24 0 0 0 = vL00_64 :=
  Dense.suffix (start := 64) (count := 8) qL00_72 pL00_64

private noncomputable def vL00_56 : Nat :=
  sevenBlock! L 2007 24 0 0 56 8 vL00_64

private theorem pL00_56 :
    Dense.pack ((L.drop 56).take 8) 2007 24 0 0 vL00_64 = vL00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_56 : Dense.pack (L.drop 56) 2007 24 0 0 0 = vL00_56 :=
  Dense.suffix (start := 56) (count := 8) qL00_64 pL00_56

private noncomputable def vL00_48 : Nat :=
  sevenBlock! L 2007 24 0 0 48 8 vL00_56

private theorem pL00_48 :
    Dense.pack ((L.drop 48).take 8) 2007 24 0 0 vL00_56 = vL00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_48 : Dense.pack (L.drop 48) 2007 24 0 0 0 = vL00_48 :=
  Dense.suffix (start := 48) (count := 8) qL00_56 pL00_48

private noncomputable def vL00_40 : Nat :=
  sevenBlock! L 2007 24 0 0 40 8 vL00_48

private theorem pL00_40 :
    Dense.pack ((L.drop 40).take 8) 2007 24 0 0 vL00_48 = vL00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_40 : Dense.pack (L.drop 40) 2007 24 0 0 0 = vL00_40 :=
  Dense.suffix (start := 40) (count := 8) qL00_48 pL00_40

private noncomputable def vL00_32 : Nat :=
  sevenBlock! L 2007 24 0 0 32 8 vL00_40

private theorem pL00_32 :
    Dense.pack ((L.drop 32).take 8) 2007 24 0 0 vL00_40 = vL00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_32 : Dense.pack (L.drop 32) 2007 24 0 0 0 = vL00_32 :=
  Dense.suffix (start := 32) (count := 8) qL00_40 pL00_32

private noncomputable def vL00_24 : Nat :=
  sevenBlock! L 2007 24 0 0 24 8 vL00_32

private theorem pL00_24 :
    Dense.pack ((L.drop 24).take 8) 2007 24 0 0 vL00_32 = vL00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_24 : Dense.pack (L.drop 24) 2007 24 0 0 0 = vL00_24 :=
  Dense.suffix (start := 24) (count := 8) qL00_32 pL00_24

private noncomputable def vL00_16 : Nat :=
  sevenBlock! L 2007 24 0 0 16 8 vL00_24

private theorem pL00_16 :
    Dense.pack ((L.drop 16).take 8) 2007 24 0 0 vL00_24 = vL00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_16 : Dense.pack (L.drop 16) 2007 24 0 0 0 = vL00_16 :=
  Dense.suffix (start := 16) (count := 8) qL00_24 pL00_16

private noncomputable def vL00_8 : Nat :=
  sevenBlock! L 2007 24 0 0 8 8 vL00_16

private theorem pL00_8 :
    Dense.pack ((L.drop 8).take 8) 2007 24 0 0 vL00_16 = vL00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_8 : Dense.pack (L.drop 8) 2007 24 0 0 0 = vL00_8 :=
  Dense.suffix (start := 8) (count := 8) qL00_16 pL00_8

private noncomputable def vL00_0 : Nat :=
  sevenBlock! L 2007 24 0 0 0 8 vL00_8

private theorem pL00_0 : Dense.pack (L.take 8) 2007 24 0 0 vL00_8 = vL00_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL00_0 : Dense.pack L 2007 24 0 0 0 = vL00_0 :=
  Dense.first (count := 8) qL00_8 pL00_0

private noncomputable def vR00_104 : Nat :=
  sevenBlock! R 2007 24 0 0 104 3 0

private theorem qR00_104 : Dense.pack (R.drop 104) 2007 24 0 0 0 = vR00_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR00_96 : Nat :=
  sevenBlock! R 2007 24 0 0 96 8 vR00_104

private theorem pR00_96 :
    Dense.pack ((R.drop 96).take 8) 2007 24 0 0 vR00_104 = vR00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_96 : Dense.pack (R.drop 96) 2007 24 0 0 0 = vR00_96 :=
  Dense.suffix (start := 96) (count := 8) qR00_104 pR00_96

private noncomputable def vR00_88 : Nat :=
  sevenBlock! R 2007 24 0 0 88 8 vR00_96

private theorem pR00_88 :
    Dense.pack ((R.drop 88).take 8) 2007 24 0 0 vR00_96 = vR00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_88 : Dense.pack (R.drop 88) 2007 24 0 0 0 = vR00_88 :=
  Dense.suffix (start := 88) (count := 8) qR00_96 pR00_88

private noncomputable def vR00_80 : Nat :=
  sevenBlock! R 2007 24 0 0 80 8 vR00_88

private theorem pR00_80 :
    Dense.pack ((R.drop 80).take 8) 2007 24 0 0 vR00_88 = vR00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_80 : Dense.pack (R.drop 80) 2007 24 0 0 0 = vR00_80 :=
  Dense.suffix (start := 80) (count := 8) qR00_88 pR00_80

private noncomputable def vR00_72 : Nat :=
  sevenBlock! R 2007 24 0 0 72 8 vR00_80

private theorem pR00_72 :
    Dense.pack ((R.drop 72).take 8) 2007 24 0 0 vR00_80 = vR00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_72 : Dense.pack (R.drop 72) 2007 24 0 0 0 = vR00_72 :=
  Dense.suffix (start := 72) (count := 8) qR00_80 pR00_72

private noncomputable def vR00_64 : Nat :=
  sevenBlock! R 2007 24 0 0 64 8 vR00_72

private theorem pR00_64 :
    Dense.pack ((R.drop 64).take 8) 2007 24 0 0 vR00_72 = vR00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_64 : Dense.pack (R.drop 64) 2007 24 0 0 0 = vR00_64 :=
  Dense.suffix (start := 64) (count := 8) qR00_72 pR00_64

private noncomputable def vR00_56 : Nat :=
  sevenBlock! R 2007 24 0 0 56 8 vR00_64

private theorem pR00_56 :
    Dense.pack ((R.drop 56).take 8) 2007 24 0 0 vR00_64 = vR00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_56 : Dense.pack (R.drop 56) 2007 24 0 0 0 = vR00_56 :=
  Dense.suffix (start := 56) (count := 8) qR00_64 pR00_56

private noncomputable def vR00_48 : Nat :=
  sevenBlock! R 2007 24 0 0 48 8 vR00_56

private theorem pR00_48 :
    Dense.pack ((R.drop 48).take 8) 2007 24 0 0 vR00_56 = vR00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_48 : Dense.pack (R.drop 48) 2007 24 0 0 0 = vR00_48 :=
  Dense.suffix (start := 48) (count := 8) qR00_56 pR00_48

private noncomputable def vR00_40 : Nat :=
  sevenBlock! R 2007 24 0 0 40 8 vR00_48

private theorem pR00_40 :
    Dense.pack ((R.drop 40).take 8) 2007 24 0 0 vR00_48 = vR00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_40 : Dense.pack (R.drop 40) 2007 24 0 0 0 = vR00_40 :=
  Dense.suffix (start := 40) (count := 8) qR00_48 pR00_40

private noncomputable def vR00_32 : Nat :=
  sevenBlock! R 2007 24 0 0 32 8 vR00_40

private theorem pR00_32 :
    Dense.pack ((R.drop 32).take 8) 2007 24 0 0 vR00_40 = vR00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_32 : Dense.pack (R.drop 32) 2007 24 0 0 0 = vR00_32 :=
  Dense.suffix (start := 32) (count := 8) qR00_40 pR00_32

private noncomputable def vR00_24 : Nat :=
  sevenBlock! R 2007 24 0 0 24 8 vR00_32

private theorem pR00_24 :
    Dense.pack ((R.drop 24).take 8) 2007 24 0 0 vR00_32 = vR00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_24 : Dense.pack (R.drop 24) 2007 24 0 0 0 = vR00_24 :=
  Dense.suffix (start := 24) (count := 8) qR00_32 pR00_24

private noncomputable def vR00_16 : Nat :=
  sevenBlock! R 2007 24 0 0 16 8 vR00_24

private theorem pR00_16 :
    Dense.pack ((R.drop 16).take 8) 2007 24 0 0 vR00_24 = vR00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_16 : Dense.pack (R.drop 16) 2007 24 0 0 0 = vR00_16 :=
  Dense.suffix (start := 16) (count := 8) qR00_24 pR00_16

private noncomputable def vR00_8 : Nat :=
  sevenBlock! R 2007 24 0 0 8 8 vR00_16

private theorem pR00_8 :
    Dense.pack ((R.drop 8).take 8) 2007 24 0 0 vR00_16 = vR00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_8 : Dense.pack (R.drop 8) 2007 24 0 0 0 = vR00_8 :=
  Dense.suffix (start := 8) (count := 8) qR00_16 pR00_8

private theorem pR00_0 : Dense.pack (R.take 8) 2007 24 0 0 vR00_8 = vL00_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR00_0 : Dense.pack R 2007 24 0 0 0 = vL00_0 :=
  Dense.first (count := 8) qR00_8 pR00_0

theorem joinedA00 : Dense.widePack L 2007 24 0 0 0 = Dense.widePack R 2007 24 0 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL00_0.trans qR00_0.symm

private noncomputable def vL01_104 : Nat :=
  sevenBlock! L 2007 12 0 1 104 3 0

private theorem qL01_104 : Dense.pack (L.drop 104) 2007 12 0 1 0 = vL01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL01_96 : Nat :=
  sevenBlock! L 2007 12 0 1 96 8 vL01_104

private theorem pL01_96 :
    Dense.pack ((L.drop 96).take 8) 2007 12 0 1 vL01_104 = vL01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_96 : Dense.pack (L.drop 96) 2007 12 0 1 0 = vL01_96 :=
  Dense.suffix (start := 96) (count := 8) qL01_104 pL01_96

private noncomputable def vL01_88 : Nat :=
  sevenBlock! L 2007 12 0 1 88 8 vL01_96

private theorem pL01_88 :
    Dense.pack ((L.drop 88).take 8) 2007 12 0 1 vL01_96 = vL01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_88 : Dense.pack (L.drop 88) 2007 12 0 1 0 = vL01_88 :=
  Dense.suffix (start := 88) (count := 8) qL01_96 pL01_88

private noncomputable def vL01_80 : Nat :=
  sevenBlock! L 2007 12 0 1 80 8 vL01_88

private theorem pL01_80 :
    Dense.pack ((L.drop 80).take 8) 2007 12 0 1 vL01_88 = vL01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_80 : Dense.pack (L.drop 80) 2007 12 0 1 0 = vL01_80 :=
  Dense.suffix (start := 80) (count := 8) qL01_88 pL01_80

private noncomputable def vL01_72 : Nat :=
  sevenBlock! L 2007 12 0 1 72 8 vL01_80

private theorem pL01_72 :
    Dense.pack ((L.drop 72).take 8) 2007 12 0 1 vL01_80 = vL01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_72 : Dense.pack (L.drop 72) 2007 12 0 1 0 = vL01_72 :=
  Dense.suffix (start := 72) (count := 8) qL01_80 pL01_72

private noncomputable def vL01_64 : Nat :=
  sevenBlock! L 2007 12 0 1 64 8 vL01_72

private theorem pL01_64 :
    Dense.pack ((L.drop 64).take 8) 2007 12 0 1 vL01_72 = vL01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_64 : Dense.pack (L.drop 64) 2007 12 0 1 0 = vL01_64 :=
  Dense.suffix (start := 64) (count := 8) qL01_72 pL01_64

private noncomputable def vL01_56 : Nat :=
  sevenBlock! L 2007 12 0 1 56 8 vL01_64

private theorem pL01_56 :
    Dense.pack ((L.drop 56).take 8) 2007 12 0 1 vL01_64 = vL01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_56 : Dense.pack (L.drop 56) 2007 12 0 1 0 = vL01_56 :=
  Dense.suffix (start := 56) (count := 8) qL01_64 pL01_56

private noncomputable def vL01_48 : Nat :=
  sevenBlock! L 2007 12 0 1 48 8 vL01_56

private theorem pL01_48 :
    Dense.pack ((L.drop 48).take 8) 2007 12 0 1 vL01_56 = vL01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_48 : Dense.pack (L.drop 48) 2007 12 0 1 0 = vL01_48 :=
  Dense.suffix (start := 48) (count := 8) qL01_56 pL01_48

private noncomputable def vL01_40 : Nat :=
  sevenBlock! L 2007 12 0 1 40 8 vL01_48

private theorem pL01_40 :
    Dense.pack ((L.drop 40).take 8) 2007 12 0 1 vL01_48 = vL01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_40 : Dense.pack (L.drop 40) 2007 12 0 1 0 = vL01_40 :=
  Dense.suffix (start := 40) (count := 8) qL01_48 pL01_40

private noncomputable def vL01_32 : Nat :=
  sevenBlock! L 2007 12 0 1 32 8 vL01_40

private theorem pL01_32 :
    Dense.pack ((L.drop 32).take 8) 2007 12 0 1 vL01_40 = vL01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_32 : Dense.pack (L.drop 32) 2007 12 0 1 0 = vL01_32 :=
  Dense.suffix (start := 32) (count := 8) qL01_40 pL01_32

private noncomputable def vL01_24 : Nat :=
  sevenBlock! L 2007 12 0 1 24 8 vL01_32

private theorem pL01_24 :
    Dense.pack ((L.drop 24).take 8) 2007 12 0 1 vL01_32 = vL01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_24 : Dense.pack (L.drop 24) 2007 12 0 1 0 = vL01_24 :=
  Dense.suffix (start := 24) (count := 8) qL01_32 pL01_24

private noncomputable def vL01_16 : Nat :=
  sevenBlock! L 2007 12 0 1 16 8 vL01_24

private theorem pL01_16 :
    Dense.pack ((L.drop 16).take 8) 2007 12 0 1 vL01_24 = vL01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_16 : Dense.pack (L.drop 16) 2007 12 0 1 0 = vL01_16 :=
  Dense.suffix (start := 16) (count := 8) qL01_24 pL01_16

private noncomputable def vL01_8 : Nat :=
  sevenBlock! L 2007 12 0 1 8 8 vL01_16

private theorem pL01_8 :
    Dense.pack ((L.drop 8).take 8) 2007 12 0 1 vL01_16 = vL01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_8 : Dense.pack (L.drop 8) 2007 12 0 1 0 = vL01_8 :=
  Dense.suffix (start := 8) (count := 8) qL01_16 pL01_8

private noncomputable def vL01_0 : Nat :=
  sevenBlock! L 2007 12 0 1 0 8 vL01_8

private theorem pL01_0 : Dense.pack (L.take 8) 2007 12 0 1 vL01_8 = vL01_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL01_0 : Dense.pack L 2007 12 0 1 0 = vL01_0 :=
  Dense.first (count := 8) qL01_8 pL01_0

private noncomputable def vR01_104 : Nat :=
  sevenBlock! R 2007 12 0 1 104 3 0

private theorem qR01_104 : Dense.pack (R.drop 104) 2007 12 0 1 0 = vR01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR01_96 : Nat :=
  sevenBlock! R 2007 12 0 1 96 8 vR01_104

private theorem pR01_96 :
    Dense.pack ((R.drop 96).take 8) 2007 12 0 1 vR01_104 = vR01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_96 : Dense.pack (R.drop 96) 2007 12 0 1 0 = vR01_96 :=
  Dense.suffix (start := 96) (count := 8) qR01_104 pR01_96

private noncomputable def vR01_88 : Nat :=
  sevenBlock! R 2007 12 0 1 88 8 vR01_96

private theorem pR01_88 :
    Dense.pack ((R.drop 88).take 8) 2007 12 0 1 vR01_96 = vR01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_88 : Dense.pack (R.drop 88) 2007 12 0 1 0 = vR01_88 :=
  Dense.suffix (start := 88) (count := 8) qR01_96 pR01_88

private noncomputable def vR01_80 : Nat :=
  sevenBlock! R 2007 12 0 1 80 8 vR01_88

private theorem pR01_80 :
    Dense.pack ((R.drop 80).take 8) 2007 12 0 1 vR01_88 = vR01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_80 : Dense.pack (R.drop 80) 2007 12 0 1 0 = vR01_80 :=
  Dense.suffix (start := 80) (count := 8) qR01_88 pR01_80

private noncomputable def vR01_72 : Nat :=
  sevenBlock! R 2007 12 0 1 72 8 vR01_80

private theorem pR01_72 :
    Dense.pack ((R.drop 72).take 8) 2007 12 0 1 vR01_80 = vR01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_72 : Dense.pack (R.drop 72) 2007 12 0 1 0 = vR01_72 :=
  Dense.suffix (start := 72) (count := 8) qR01_80 pR01_72

private noncomputable def vR01_64 : Nat :=
  sevenBlock! R 2007 12 0 1 64 8 vR01_72

private theorem pR01_64 :
    Dense.pack ((R.drop 64).take 8) 2007 12 0 1 vR01_72 = vR01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_64 : Dense.pack (R.drop 64) 2007 12 0 1 0 = vR01_64 :=
  Dense.suffix (start := 64) (count := 8) qR01_72 pR01_64

private noncomputable def vR01_56 : Nat :=
  sevenBlock! R 2007 12 0 1 56 8 vR01_64

private theorem pR01_56 :
    Dense.pack ((R.drop 56).take 8) 2007 12 0 1 vR01_64 = vR01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_56 : Dense.pack (R.drop 56) 2007 12 0 1 0 = vR01_56 :=
  Dense.suffix (start := 56) (count := 8) qR01_64 pR01_56

private noncomputable def vR01_48 : Nat :=
  sevenBlock! R 2007 12 0 1 48 8 vR01_56

private theorem pR01_48 :
    Dense.pack ((R.drop 48).take 8) 2007 12 0 1 vR01_56 = vR01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_48 : Dense.pack (R.drop 48) 2007 12 0 1 0 = vR01_48 :=
  Dense.suffix (start := 48) (count := 8) qR01_56 pR01_48

private noncomputable def vR01_40 : Nat :=
  sevenBlock! R 2007 12 0 1 40 8 vR01_48

private theorem pR01_40 :
    Dense.pack ((R.drop 40).take 8) 2007 12 0 1 vR01_48 = vR01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_40 : Dense.pack (R.drop 40) 2007 12 0 1 0 = vR01_40 :=
  Dense.suffix (start := 40) (count := 8) qR01_48 pR01_40

private noncomputable def vR01_32 : Nat :=
  sevenBlock! R 2007 12 0 1 32 8 vR01_40

private theorem pR01_32 :
    Dense.pack ((R.drop 32).take 8) 2007 12 0 1 vR01_40 = vR01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_32 : Dense.pack (R.drop 32) 2007 12 0 1 0 = vR01_32 :=
  Dense.suffix (start := 32) (count := 8) qR01_40 pR01_32

private noncomputable def vR01_24 : Nat :=
  sevenBlock! R 2007 12 0 1 24 8 vR01_32

private theorem pR01_24 :
    Dense.pack ((R.drop 24).take 8) 2007 12 0 1 vR01_32 = vR01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_24 : Dense.pack (R.drop 24) 2007 12 0 1 0 = vR01_24 :=
  Dense.suffix (start := 24) (count := 8) qR01_32 pR01_24

private noncomputable def vR01_16 : Nat :=
  sevenBlock! R 2007 12 0 1 16 8 vR01_24

private theorem pR01_16 :
    Dense.pack ((R.drop 16).take 8) 2007 12 0 1 vR01_24 = vR01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_16 : Dense.pack (R.drop 16) 2007 12 0 1 0 = vR01_16 :=
  Dense.suffix (start := 16) (count := 8) qR01_24 pR01_16

private noncomputable def vR01_8 : Nat :=
  sevenBlock! R 2007 12 0 1 8 8 vR01_16

private theorem pR01_8 :
    Dense.pack ((R.drop 8).take 8) 2007 12 0 1 vR01_16 = vR01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_8 : Dense.pack (R.drop 8) 2007 12 0 1 0 = vR01_8 :=
  Dense.suffix (start := 8) (count := 8) qR01_16 pR01_8

private theorem pR01_0 : Dense.pack (R.take 8) 2007 12 0 1 vR01_8 = vL01_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR01_0 : Dense.pack R 2007 12 0 1 0 = vL01_0 :=
  Dense.first (count := 8) qR01_8 pR01_0

theorem joinedA01 : Dense.widePack L 2007 12 0 1 0 = Dense.widePack R 2007 12 0 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL01_0.trans qR01_0.symm

private noncomputable def vL02_104 : Nat :=
  sevenBlock! L 2007 35 0 2 104 3 0

private theorem qL02_104 : Dense.pack (L.drop 104) 2007 35 0 2 0 = vL02_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL02_96 : Nat :=
  sevenBlock! L 2007 35 0 2 96 8 vL02_104

private theorem pL02_96 :
    Dense.pack ((L.drop 96).take 8) 2007 35 0 2 vL02_104 = vL02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_96 : Dense.pack (L.drop 96) 2007 35 0 2 0 = vL02_96 :=
  Dense.suffix (start := 96) (count := 8) qL02_104 pL02_96

private noncomputable def vL02_88 : Nat :=
  sevenBlock! L 2007 35 0 2 88 8 vL02_96

private theorem pL02_88 :
    Dense.pack ((L.drop 88).take 8) 2007 35 0 2 vL02_96 = vL02_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_88 : Dense.pack (L.drop 88) 2007 35 0 2 0 = vL02_88 :=
  Dense.suffix (start := 88) (count := 8) qL02_96 pL02_88

private noncomputable def vL02_80 : Nat :=
  sevenBlock! L 2007 35 0 2 80 8 vL02_88

private theorem pL02_80 :
    Dense.pack ((L.drop 80).take 8) 2007 35 0 2 vL02_88 = vL02_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_80 : Dense.pack (L.drop 80) 2007 35 0 2 0 = vL02_80 :=
  Dense.suffix (start := 80) (count := 8) qL02_88 pL02_80

private noncomputable def vL02_72 : Nat :=
  sevenBlock! L 2007 35 0 2 72 8 vL02_80

private theorem pL02_72 :
    Dense.pack ((L.drop 72).take 8) 2007 35 0 2 vL02_80 = vL02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_72 : Dense.pack (L.drop 72) 2007 35 0 2 0 = vL02_72 :=
  Dense.suffix (start := 72) (count := 8) qL02_80 pL02_72

private noncomputable def vL02_64 : Nat :=
  sevenBlock! L 2007 35 0 2 64 8 vL02_72

private theorem pL02_64 :
    Dense.pack ((L.drop 64).take 8) 2007 35 0 2 vL02_72 = vL02_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_64 : Dense.pack (L.drop 64) 2007 35 0 2 0 = vL02_64 :=
  Dense.suffix (start := 64) (count := 8) qL02_72 pL02_64

private noncomputable def vL02_56 : Nat :=
  sevenBlock! L 2007 35 0 2 56 8 vL02_64

private theorem pL02_56 :
    Dense.pack ((L.drop 56).take 8) 2007 35 0 2 vL02_64 = vL02_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_56 : Dense.pack (L.drop 56) 2007 35 0 2 0 = vL02_56 :=
  Dense.suffix (start := 56) (count := 8) qL02_64 pL02_56

private noncomputable def vL02_48 : Nat :=
  sevenBlock! L 2007 35 0 2 48 8 vL02_56

private theorem pL02_48 :
    Dense.pack ((L.drop 48).take 8) 2007 35 0 2 vL02_56 = vL02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_48 : Dense.pack (L.drop 48) 2007 35 0 2 0 = vL02_48 :=
  Dense.suffix (start := 48) (count := 8) qL02_56 pL02_48

private noncomputable def vL02_40 : Nat :=
  sevenBlock! L 2007 35 0 2 40 8 vL02_48

private theorem pL02_40 :
    Dense.pack ((L.drop 40).take 8) 2007 35 0 2 vL02_48 = vL02_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_40 : Dense.pack (L.drop 40) 2007 35 0 2 0 = vL02_40 :=
  Dense.suffix (start := 40) (count := 8) qL02_48 pL02_40

private noncomputable def vL02_32 : Nat :=
  sevenBlock! L 2007 35 0 2 32 8 vL02_40

private theorem pL02_32 :
    Dense.pack ((L.drop 32).take 8) 2007 35 0 2 vL02_40 = vL02_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_32 : Dense.pack (L.drop 32) 2007 35 0 2 0 = vL02_32 :=
  Dense.suffix (start := 32) (count := 8) qL02_40 pL02_32

private noncomputable def vL02_24 : Nat :=
  sevenBlock! L 2007 35 0 2 24 8 vL02_32

private theorem pL02_24 :
    Dense.pack ((L.drop 24).take 8) 2007 35 0 2 vL02_32 = vL02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_24 : Dense.pack (L.drop 24) 2007 35 0 2 0 = vL02_24 :=
  Dense.suffix (start := 24) (count := 8) qL02_32 pL02_24

private noncomputable def vL02_16 : Nat :=
  sevenBlock! L 2007 35 0 2 16 8 vL02_24

private theorem pL02_16 :
    Dense.pack ((L.drop 16).take 8) 2007 35 0 2 vL02_24 = vL02_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_16 : Dense.pack (L.drop 16) 2007 35 0 2 0 = vL02_16 :=
  Dense.suffix (start := 16) (count := 8) qL02_24 pL02_16

private noncomputable def vL02_8 : Nat :=
  sevenBlock! L 2007 35 0 2 8 8 vL02_16

private theorem pL02_8 :
    Dense.pack ((L.drop 8).take 8) 2007 35 0 2 vL02_16 = vL02_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_8 : Dense.pack (L.drop 8) 2007 35 0 2 0 = vL02_8 :=
  Dense.suffix (start := 8) (count := 8) qL02_16 pL02_8

private noncomputable def vL02_0 : Nat :=
  sevenBlock! L 2007 35 0 2 0 8 vL02_8

private theorem pL02_0 : Dense.pack (L.take 8) 2007 35 0 2 vL02_8 = vL02_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL02_0 : Dense.pack L 2007 35 0 2 0 = vL02_0 :=
  Dense.first (count := 8) qL02_8 pL02_0

private noncomputable def vR02_104 : Nat :=
  sevenBlock! R 2007 35 0 2 104 3 0

private theorem qR02_104 : Dense.pack (R.drop 104) 2007 35 0 2 0 = vR02_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR02_96 : Nat :=
  sevenBlock! R 2007 35 0 2 96 8 vR02_104

private theorem pR02_96 :
    Dense.pack ((R.drop 96).take 8) 2007 35 0 2 vR02_104 = vR02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_96 : Dense.pack (R.drop 96) 2007 35 0 2 0 = vR02_96 :=
  Dense.suffix (start := 96) (count := 8) qR02_104 pR02_96

private noncomputable def vR02_88 : Nat :=
  sevenBlock! R 2007 35 0 2 88 8 vR02_96

private theorem pR02_88 :
    Dense.pack ((R.drop 88).take 8) 2007 35 0 2 vR02_96 = vR02_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_88 : Dense.pack (R.drop 88) 2007 35 0 2 0 = vR02_88 :=
  Dense.suffix (start := 88) (count := 8) qR02_96 pR02_88

private noncomputable def vR02_80 : Nat :=
  sevenBlock! R 2007 35 0 2 80 8 vR02_88

private theorem pR02_80 :
    Dense.pack ((R.drop 80).take 8) 2007 35 0 2 vR02_88 = vR02_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_80 : Dense.pack (R.drop 80) 2007 35 0 2 0 = vR02_80 :=
  Dense.suffix (start := 80) (count := 8) qR02_88 pR02_80

private noncomputable def vR02_72 : Nat :=
  sevenBlock! R 2007 35 0 2 72 8 vR02_80

private theorem pR02_72 :
    Dense.pack ((R.drop 72).take 8) 2007 35 0 2 vR02_80 = vR02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_72 : Dense.pack (R.drop 72) 2007 35 0 2 0 = vR02_72 :=
  Dense.suffix (start := 72) (count := 8) qR02_80 pR02_72

private noncomputable def vR02_64 : Nat :=
  sevenBlock! R 2007 35 0 2 64 8 vR02_72

private theorem pR02_64 :
    Dense.pack ((R.drop 64).take 8) 2007 35 0 2 vR02_72 = vR02_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_64 : Dense.pack (R.drop 64) 2007 35 0 2 0 = vR02_64 :=
  Dense.suffix (start := 64) (count := 8) qR02_72 pR02_64

private noncomputable def vR02_56 : Nat :=
  sevenBlock! R 2007 35 0 2 56 8 vR02_64

private theorem pR02_56 :
    Dense.pack ((R.drop 56).take 8) 2007 35 0 2 vR02_64 = vR02_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_56 : Dense.pack (R.drop 56) 2007 35 0 2 0 = vR02_56 :=
  Dense.suffix (start := 56) (count := 8) qR02_64 pR02_56

private noncomputable def vR02_48 : Nat :=
  sevenBlock! R 2007 35 0 2 48 8 vR02_56

private theorem pR02_48 :
    Dense.pack ((R.drop 48).take 8) 2007 35 0 2 vR02_56 = vR02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_48 : Dense.pack (R.drop 48) 2007 35 0 2 0 = vR02_48 :=
  Dense.suffix (start := 48) (count := 8) qR02_56 pR02_48

private noncomputable def vR02_40 : Nat :=
  sevenBlock! R 2007 35 0 2 40 8 vR02_48

private theorem pR02_40 :
    Dense.pack ((R.drop 40).take 8) 2007 35 0 2 vR02_48 = vR02_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_40 : Dense.pack (R.drop 40) 2007 35 0 2 0 = vR02_40 :=
  Dense.suffix (start := 40) (count := 8) qR02_48 pR02_40

private noncomputable def vR02_32 : Nat :=
  sevenBlock! R 2007 35 0 2 32 8 vR02_40

private theorem pR02_32 :
    Dense.pack ((R.drop 32).take 8) 2007 35 0 2 vR02_40 = vR02_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_32 : Dense.pack (R.drop 32) 2007 35 0 2 0 = vR02_32 :=
  Dense.suffix (start := 32) (count := 8) qR02_40 pR02_32

private noncomputable def vR02_24 : Nat :=
  sevenBlock! R 2007 35 0 2 24 8 vR02_32

private theorem pR02_24 :
    Dense.pack ((R.drop 24).take 8) 2007 35 0 2 vR02_32 = vR02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_24 : Dense.pack (R.drop 24) 2007 35 0 2 0 = vR02_24 :=
  Dense.suffix (start := 24) (count := 8) qR02_32 pR02_24

private noncomputable def vR02_16 : Nat :=
  sevenBlock! R 2007 35 0 2 16 8 vR02_24

private theorem pR02_16 :
    Dense.pack ((R.drop 16).take 8) 2007 35 0 2 vR02_24 = vR02_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_16 : Dense.pack (R.drop 16) 2007 35 0 2 0 = vR02_16 :=
  Dense.suffix (start := 16) (count := 8) qR02_24 pR02_16

private noncomputable def vR02_8 : Nat :=
  sevenBlock! R 2007 35 0 2 8 8 vR02_16

private theorem pR02_8 :
    Dense.pack ((R.drop 8).take 8) 2007 35 0 2 vR02_16 = vR02_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_8 : Dense.pack (R.drop 8) 2007 35 0 2 0 = vR02_8 :=
  Dense.suffix (start := 8) (count := 8) qR02_16 pR02_8

private theorem pR02_0 : Dense.pack (R.take 8) 2007 35 0 2 vR02_8 = vL02_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR02_0 : Dense.pack R 2007 35 0 2 0 = vL02_0 :=
  Dense.first (count := 8) qR02_8 pR02_0

theorem joinedA02 : Dense.widePack L 2007 35 0 2 0 = Dense.widePack R 2007 35 0 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL02_0.trans qR02_0.symm

private noncomputable def vL03_104 : Nat :=
  sevenBlock! L 2007 12 0 3 104 3 0

private theorem qL03_104 : Dense.pack (L.drop 104) 2007 12 0 3 0 = vL03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL03_96 : Nat :=
  sevenBlock! L 2007 12 0 3 96 8 vL03_104

private theorem pL03_96 :
    Dense.pack ((L.drop 96).take 8) 2007 12 0 3 vL03_104 = vL03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_96 : Dense.pack (L.drop 96) 2007 12 0 3 0 = vL03_96 :=
  Dense.suffix (start := 96) (count := 8) qL03_104 pL03_96

private noncomputable def vL03_88 : Nat :=
  sevenBlock! L 2007 12 0 3 88 8 vL03_96

private theorem pL03_88 :
    Dense.pack ((L.drop 88).take 8) 2007 12 0 3 vL03_96 = vL03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_88 : Dense.pack (L.drop 88) 2007 12 0 3 0 = vL03_88 :=
  Dense.suffix (start := 88) (count := 8) qL03_96 pL03_88

private noncomputable def vL03_80 : Nat :=
  sevenBlock! L 2007 12 0 3 80 8 vL03_88

private theorem pL03_80 :
    Dense.pack ((L.drop 80).take 8) 2007 12 0 3 vL03_88 = vL03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_80 : Dense.pack (L.drop 80) 2007 12 0 3 0 = vL03_80 :=
  Dense.suffix (start := 80) (count := 8) qL03_88 pL03_80

private noncomputable def vL03_72 : Nat :=
  sevenBlock! L 2007 12 0 3 72 8 vL03_80

private theorem pL03_72 :
    Dense.pack ((L.drop 72).take 8) 2007 12 0 3 vL03_80 = vL03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_72 : Dense.pack (L.drop 72) 2007 12 0 3 0 = vL03_72 :=
  Dense.suffix (start := 72) (count := 8) qL03_80 pL03_72

private noncomputable def vL03_64 : Nat :=
  sevenBlock! L 2007 12 0 3 64 8 vL03_72

private theorem pL03_64 :
    Dense.pack ((L.drop 64).take 8) 2007 12 0 3 vL03_72 = vL03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_64 : Dense.pack (L.drop 64) 2007 12 0 3 0 = vL03_64 :=
  Dense.suffix (start := 64) (count := 8) qL03_72 pL03_64

private noncomputable def vL03_56 : Nat :=
  sevenBlock! L 2007 12 0 3 56 8 vL03_64

private theorem pL03_56 :
    Dense.pack ((L.drop 56).take 8) 2007 12 0 3 vL03_64 = vL03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_56 : Dense.pack (L.drop 56) 2007 12 0 3 0 = vL03_56 :=
  Dense.suffix (start := 56) (count := 8) qL03_64 pL03_56

private noncomputable def vL03_48 : Nat :=
  sevenBlock! L 2007 12 0 3 48 8 vL03_56

private theorem pL03_48 :
    Dense.pack ((L.drop 48).take 8) 2007 12 0 3 vL03_56 = vL03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_48 : Dense.pack (L.drop 48) 2007 12 0 3 0 = vL03_48 :=
  Dense.suffix (start := 48) (count := 8) qL03_56 pL03_48

private noncomputable def vL03_40 : Nat :=
  sevenBlock! L 2007 12 0 3 40 8 vL03_48

private theorem pL03_40 :
    Dense.pack ((L.drop 40).take 8) 2007 12 0 3 vL03_48 = vL03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_40 : Dense.pack (L.drop 40) 2007 12 0 3 0 = vL03_40 :=
  Dense.suffix (start := 40) (count := 8) qL03_48 pL03_40

private noncomputable def vL03_32 : Nat :=
  sevenBlock! L 2007 12 0 3 32 8 vL03_40

private theorem pL03_32 :
    Dense.pack ((L.drop 32).take 8) 2007 12 0 3 vL03_40 = vL03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_32 : Dense.pack (L.drop 32) 2007 12 0 3 0 = vL03_32 :=
  Dense.suffix (start := 32) (count := 8) qL03_40 pL03_32

private noncomputable def vL03_24 : Nat :=
  sevenBlock! L 2007 12 0 3 24 8 vL03_32

private theorem pL03_24 :
    Dense.pack ((L.drop 24).take 8) 2007 12 0 3 vL03_32 = vL03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_24 : Dense.pack (L.drop 24) 2007 12 0 3 0 = vL03_24 :=
  Dense.suffix (start := 24) (count := 8) qL03_32 pL03_24

private noncomputable def vL03_16 : Nat :=
  sevenBlock! L 2007 12 0 3 16 8 vL03_24

private theorem pL03_16 :
    Dense.pack ((L.drop 16).take 8) 2007 12 0 3 vL03_24 = vL03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_16 : Dense.pack (L.drop 16) 2007 12 0 3 0 = vL03_16 :=
  Dense.suffix (start := 16) (count := 8) qL03_24 pL03_16

private noncomputable def vL03_8 : Nat :=
  sevenBlock! L 2007 12 0 3 8 8 vL03_16

private theorem pL03_8 :
    Dense.pack ((L.drop 8).take 8) 2007 12 0 3 vL03_16 = vL03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_8 : Dense.pack (L.drop 8) 2007 12 0 3 0 = vL03_8 :=
  Dense.suffix (start := 8) (count := 8) qL03_16 pL03_8

private noncomputable def vL03_0 : Nat :=
  sevenBlock! L 2007 12 0 3 0 8 vL03_8

private theorem pL03_0 : Dense.pack (L.take 8) 2007 12 0 3 vL03_8 = vL03_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL03_0 : Dense.pack L 2007 12 0 3 0 = vL03_0 :=
  Dense.first (count := 8) qL03_8 pL03_0

private noncomputable def vR03_104 : Nat :=
  sevenBlock! R 2007 12 0 3 104 3 0

private theorem qR03_104 : Dense.pack (R.drop 104) 2007 12 0 3 0 = vR03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR03_96 : Nat :=
  sevenBlock! R 2007 12 0 3 96 8 vR03_104

private theorem pR03_96 :
    Dense.pack ((R.drop 96).take 8) 2007 12 0 3 vR03_104 = vR03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_96 : Dense.pack (R.drop 96) 2007 12 0 3 0 = vR03_96 :=
  Dense.suffix (start := 96) (count := 8) qR03_104 pR03_96

private noncomputable def vR03_88 : Nat :=
  sevenBlock! R 2007 12 0 3 88 8 vR03_96

private theorem pR03_88 :
    Dense.pack ((R.drop 88).take 8) 2007 12 0 3 vR03_96 = vR03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_88 : Dense.pack (R.drop 88) 2007 12 0 3 0 = vR03_88 :=
  Dense.suffix (start := 88) (count := 8) qR03_96 pR03_88

private noncomputable def vR03_80 : Nat :=
  sevenBlock! R 2007 12 0 3 80 8 vR03_88

private theorem pR03_80 :
    Dense.pack ((R.drop 80).take 8) 2007 12 0 3 vR03_88 = vR03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_80 : Dense.pack (R.drop 80) 2007 12 0 3 0 = vR03_80 :=
  Dense.suffix (start := 80) (count := 8) qR03_88 pR03_80

private noncomputable def vR03_72 : Nat :=
  sevenBlock! R 2007 12 0 3 72 8 vR03_80

private theorem pR03_72 :
    Dense.pack ((R.drop 72).take 8) 2007 12 0 3 vR03_80 = vR03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_72 : Dense.pack (R.drop 72) 2007 12 0 3 0 = vR03_72 :=
  Dense.suffix (start := 72) (count := 8) qR03_80 pR03_72

private noncomputable def vR03_64 : Nat :=
  sevenBlock! R 2007 12 0 3 64 8 vR03_72

private theorem pR03_64 :
    Dense.pack ((R.drop 64).take 8) 2007 12 0 3 vR03_72 = vR03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_64 : Dense.pack (R.drop 64) 2007 12 0 3 0 = vR03_64 :=
  Dense.suffix (start := 64) (count := 8) qR03_72 pR03_64

private noncomputable def vR03_56 : Nat :=
  sevenBlock! R 2007 12 0 3 56 8 vR03_64

private theorem pR03_56 :
    Dense.pack ((R.drop 56).take 8) 2007 12 0 3 vR03_64 = vR03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_56 : Dense.pack (R.drop 56) 2007 12 0 3 0 = vR03_56 :=
  Dense.suffix (start := 56) (count := 8) qR03_64 pR03_56

private noncomputable def vR03_48 : Nat :=
  sevenBlock! R 2007 12 0 3 48 8 vR03_56

private theorem pR03_48 :
    Dense.pack ((R.drop 48).take 8) 2007 12 0 3 vR03_56 = vR03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_48 : Dense.pack (R.drop 48) 2007 12 0 3 0 = vR03_48 :=
  Dense.suffix (start := 48) (count := 8) qR03_56 pR03_48

private noncomputable def vR03_40 : Nat :=
  sevenBlock! R 2007 12 0 3 40 8 vR03_48

private theorem pR03_40 :
    Dense.pack ((R.drop 40).take 8) 2007 12 0 3 vR03_48 = vR03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_40 : Dense.pack (R.drop 40) 2007 12 0 3 0 = vR03_40 :=
  Dense.suffix (start := 40) (count := 8) qR03_48 pR03_40

private noncomputable def vR03_32 : Nat :=
  sevenBlock! R 2007 12 0 3 32 8 vR03_40

private theorem pR03_32 :
    Dense.pack ((R.drop 32).take 8) 2007 12 0 3 vR03_40 = vR03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_32 : Dense.pack (R.drop 32) 2007 12 0 3 0 = vR03_32 :=
  Dense.suffix (start := 32) (count := 8) qR03_40 pR03_32

private noncomputable def vR03_24 : Nat :=
  sevenBlock! R 2007 12 0 3 24 8 vR03_32

private theorem pR03_24 :
    Dense.pack ((R.drop 24).take 8) 2007 12 0 3 vR03_32 = vR03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_24 : Dense.pack (R.drop 24) 2007 12 0 3 0 = vR03_24 :=
  Dense.suffix (start := 24) (count := 8) qR03_32 pR03_24

private noncomputable def vR03_16 : Nat :=
  sevenBlock! R 2007 12 0 3 16 8 vR03_24

private theorem pR03_16 :
    Dense.pack ((R.drop 16).take 8) 2007 12 0 3 vR03_24 = vR03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_16 : Dense.pack (R.drop 16) 2007 12 0 3 0 = vR03_16 :=
  Dense.suffix (start := 16) (count := 8) qR03_24 pR03_16

private noncomputable def vR03_8 : Nat :=
  sevenBlock! R 2007 12 0 3 8 8 vR03_16

private theorem pR03_8 :
    Dense.pack ((R.drop 8).take 8) 2007 12 0 3 vR03_16 = vR03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_8 : Dense.pack (R.drop 8) 2007 12 0 3 0 = vR03_8 :=
  Dense.suffix (start := 8) (count := 8) qR03_16 pR03_8

private theorem pR03_0 : Dense.pack (R.take 8) 2007 12 0 3 vR03_8 = vL03_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR03_0 : Dense.pack R 2007 12 0 3 0 = vL03_0 :=
  Dense.first (count := 8) qR03_8 pR03_0

theorem joinedA03 : Dense.widePack L 2007 12 0 3 0 = Dense.widePack R 2007 12 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL03_0.trans qR03_0.symm

private noncomputable def vL04_104 : Nat :=
  sevenBlock! L 2007 4 0 4 104 3 0

private theorem qL04_104 : Dense.pack (L.drop 104) 2007 4 0 4 0 = vL04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL04_96 : Nat :=
  sevenBlock! L 2007 4 0 4 96 8 vL04_104

private theorem pL04_96 :
    Dense.pack ((L.drop 96).take 8) 2007 4 0 4 vL04_104 = vL04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_96 : Dense.pack (L.drop 96) 2007 4 0 4 0 = vL04_96 :=
  Dense.suffix (start := 96) (count := 8) qL04_104 pL04_96

private noncomputable def vL04_88 : Nat :=
  sevenBlock! L 2007 4 0 4 88 8 vL04_96

private theorem pL04_88 :
    Dense.pack ((L.drop 88).take 8) 2007 4 0 4 vL04_96 = vL04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_88 : Dense.pack (L.drop 88) 2007 4 0 4 0 = vL04_88 :=
  Dense.suffix (start := 88) (count := 8) qL04_96 pL04_88

private noncomputable def vL04_80 : Nat :=
  sevenBlock! L 2007 4 0 4 80 8 vL04_88

private theorem pL04_80 :
    Dense.pack ((L.drop 80).take 8) 2007 4 0 4 vL04_88 = vL04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_80 : Dense.pack (L.drop 80) 2007 4 0 4 0 = vL04_80 :=
  Dense.suffix (start := 80) (count := 8) qL04_88 pL04_80

private noncomputable def vL04_72 : Nat :=
  sevenBlock! L 2007 4 0 4 72 8 vL04_80

private theorem pL04_72 :
    Dense.pack ((L.drop 72).take 8) 2007 4 0 4 vL04_80 = vL04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_72 : Dense.pack (L.drop 72) 2007 4 0 4 0 = vL04_72 :=
  Dense.suffix (start := 72) (count := 8) qL04_80 pL04_72

private noncomputable def vL04_64 : Nat :=
  sevenBlock! L 2007 4 0 4 64 8 vL04_72

private theorem pL04_64 :
    Dense.pack ((L.drop 64).take 8) 2007 4 0 4 vL04_72 = vL04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_64 : Dense.pack (L.drop 64) 2007 4 0 4 0 = vL04_64 :=
  Dense.suffix (start := 64) (count := 8) qL04_72 pL04_64

private noncomputable def vL04_56 : Nat :=
  sevenBlock! L 2007 4 0 4 56 8 vL04_64

private theorem pL04_56 :
    Dense.pack ((L.drop 56).take 8) 2007 4 0 4 vL04_64 = vL04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_56 : Dense.pack (L.drop 56) 2007 4 0 4 0 = vL04_56 :=
  Dense.suffix (start := 56) (count := 8) qL04_64 pL04_56

private noncomputable def vL04_48 : Nat :=
  sevenBlock! L 2007 4 0 4 48 8 vL04_56

private theorem pL04_48 :
    Dense.pack ((L.drop 48).take 8) 2007 4 0 4 vL04_56 = vL04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_48 : Dense.pack (L.drop 48) 2007 4 0 4 0 = vL04_48 :=
  Dense.suffix (start := 48) (count := 8) qL04_56 pL04_48

private noncomputable def vL04_40 : Nat :=
  sevenBlock! L 2007 4 0 4 40 8 vL04_48

private theorem pL04_40 :
    Dense.pack ((L.drop 40).take 8) 2007 4 0 4 vL04_48 = vL04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_40 : Dense.pack (L.drop 40) 2007 4 0 4 0 = vL04_40 :=
  Dense.suffix (start := 40) (count := 8) qL04_48 pL04_40

private noncomputable def vL04_32 : Nat :=
  sevenBlock! L 2007 4 0 4 32 8 vL04_40

private theorem pL04_32 :
    Dense.pack ((L.drop 32).take 8) 2007 4 0 4 vL04_40 = vL04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_32 : Dense.pack (L.drop 32) 2007 4 0 4 0 = vL04_32 :=
  Dense.suffix (start := 32) (count := 8) qL04_40 pL04_32

private noncomputable def vL04_24 : Nat :=
  sevenBlock! L 2007 4 0 4 24 8 vL04_32

private theorem pL04_24 :
    Dense.pack ((L.drop 24).take 8) 2007 4 0 4 vL04_32 = vL04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_24 : Dense.pack (L.drop 24) 2007 4 0 4 0 = vL04_24 :=
  Dense.suffix (start := 24) (count := 8) qL04_32 pL04_24

private noncomputable def vL04_16 : Nat :=
  sevenBlock! L 2007 4 0 4 16 8 vL04_24

private theorem pL04_16 :
    Dense.pack ((L.drop 16).take 8) 2007 4 0 4 vL04_24 = vL04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_16 : Dense.pack (L.drop 16) 2007 4 0 4 0 = vL04_16 :=
  Dense.suffix (start := 16) (count := 8) qL04_24 pL04_16

private noncomputable def vL04_8 : Nat :=
  sevenBlock! L 2007 4 0 4 8 8 vL04_16

private theorem pL04_8 :
    Dense.pack ((L.drop 8).take 8) 2007 4 0 4 vL04_16 = vL04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_8 : Dense.pack (L.drop 8) 2007 4 0 4 0 = vL04_8 :=
  Dense.suffix (start := 8) (count := 8) qL04_16 pL04_8

private noncomputable def vL04_0 : Nat :=
  sevenBlock! L 2007 4 0 4 0 8 vL04_8

private theorem pL04_0 : Dense.pack (L.take 8) 2007 4 0 4 vL04_8 = vL04_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL04_0 : Dense.pack L 2007 4 0 4 0 = vL04_0 :=
  Dense.first (count := 8) qL04_8 pL04_0

private noncomputable def vR04_104 : Nat :=
  sevenBlock! R 2007 4 0 4 104 3 0

private theorem qR04_104 : Dense.pack (R.drop 104) 2007 4 0 4 0 = vR04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR04_96 : Nat :=
  sevenBlock! R 2007 4 0 4 96 8 vR04_104

private theorem pR04_96 :
    Dense.pack ((R.drop 96).take 8) 2007 4 0 4 vR04_104 = vR04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_96 : Dense.pack (R.drop 96) 2007 4 0 4 0 = vR04_96 :=
  Dense.suffix (start := 96) (count := 8) qR04_104 pR04_96

private noncomputable def vR04_88 : Nat :=
  sevenBlock! R 2007 4 0 4 88 8 vR04_96

private theorem pR04_88 :
    Dense.pack ((R.drop 88).take 8) 2007 4 0 4 vR04_96 = vR04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_88 : Dense.pack (R.drop 88) 2007 4 0 4 0 = vR04_88 :=
  Dense.suffix (start := 88) (count := 8) qR04_96 pR04_88

private noncomputable def vR04_80 : Nat :=
  sevenBlock! R 2007 4 0 4 80 8 vR04_88

private theorem pR04_80 :
    Dense.pack ((R.drop 80).take 8) 2007 4 0 4 vR04_88 = vR04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_80 : Dense.pack (R.drop 80) 2007 4 0 4 0 = vR04_80 :=
  Dense.suffix (start := 80) (count := 8) qR04_88 pR04_80

private noncomputable def vR04_72 : Nat :=
  sevenBlock! R 2007 4 0 4 72 8 vR04_80

private theorem pR04_72 :
    Dense.pack ((R.drop 72).take 8) 2007 4 0 4 vR04_80 = vR04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_72 : Dense.pack (R.drop 72) 2007 4 0 4 0 = vR04_72 :=
  Dense.suffix (start := 72) (count := 8) qR04_80 pR04_72

private noncomputable def vR04_64 : Nat :=
  sevenBlock! R 2007 4 0 4 64 8 vR04_72

private theorem pR04_64 :
    Dense.pack ((R.drop 64).take 8) 2007 4 0 4 vR04_72 = vR04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_64 : Dense.pack (R.drop 64) 2007 4 0 4 0 = vR04_64 :=
  Dense.suffix (start := 64) (count := 8) qR04_72 pR04_64

private noncomputable def vR04_56 : Nat :=
  sevenBlock! R 2007 4 0 4 56 8 vR04_64

private theorem pR04_56 :
    Dense.pack ((R.drop 56).take 8) 2007 4 0 4 vR04_64 = vR04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_56 : Dense.pack (R.drop 56) 2007 4 0 4 0 = vR04_56 :=
  Dense.suffix (start := 56) (count := 8) qR04_64 pR04_56

private noncomputable def vR04_48 : Nat :=
  sevenBlock! R 2007 4 0 4 48 8 vR04_56

private theorem pR04_48 :
    Dense.pack ((R.drop 48).take 8) 2007 4 0 4 vR04_56 = vR04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_48 : Dense.pack (R.drop 48) 2007 4 0 4 0 = vR04_48 :=
  Dense.suffix (start := 48) (count := 8) qR04_56 pR04_48

private noncomputable def vR04_40 : Nat :=
  sevenBlock! R 2007 4 0 4 40 8 vR04_48

private theorem pR04_40 :
    Dense.pack ((R.drop 40).take 8) 2007 4 0 4 vR04_48 = vR04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_40 : Dense.pack (R.drop 40) 2007 4 0 4 0 = vR04_40 :=
  Dense.suffix (start := 40) (count := 8) qR04_48 pR04_40

private noncomputable def vR04_32 : Nat :=
  sevenBlock! R 2007 4 0 4 32 8 vR04_40

private theorem pR04_32 :
    Dense.pack ((R.drop 32).take 8) 2007 4 0 4 vR04_40 = vR04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_32 : Dense.pack (R.drop 32) 2007 4 0 4 0 = vR04_32 :=
  Dense.suffix (start := 32) (count := 8) qR04_40 pR04_32

private noncomputable def vR04_24 : Nat :=
  sevenBlock! R 2007 4 0 4 24 8 vR04_32

private theorem pR04_24 :
    Dense.pack ((R.drop 24).take 8) 2007 4 0 4 vR04_32 = vR04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_24 : Dense.pack (R.drop 24) 2007 4 0 4 0 = vR04_24 :=
  Dense.suffix (start := 24) (count := 8) qR04_32 pR04_24

private noncomputable def vR04_16 : Nat :=
  sevenBlock! R 2007 4 0 4 16 8 vR04_24

private theorem pR04_16 :
    Dense.pack ((R.drop 16).take 8) 2007 4 0 4 vR04_24 = vR04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_16 : Dense.pack (R.drop 16) 2007 4 0 4 0 = vR04_16 :=
  Dense.suffix (start := 16) (count := 8) qR04_24 pR04_16

private noncomputable def vR04_8 : Nat :=
  sevenBlock! R 2007 4 0 4 8 8 vR04_16

private theorem pR04_8 :
    Dense.pack ((R.drop 8).take 8) 2007 4 0 4 vR04_16 = vR04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_8 : Dense.pack (R.drop 8) 2007 4 0 4 0 = vR04_8 :=
  Dense.suffix (start := 8) (count := 8) qR04_16 pR04_8

private theorem pR04_0 : Dense.pack (R.take 8) 2007 4 0 4 vR04_8 = vL04_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR04_0 : Dense.pack R 2007 4 0 4 0 = vL04_0 :=
  Dense.first (count := 8) qR04_8 pR04_0

theorem joinedA04 : Dense.widePack L 2007 4 0 4 0 = Dense.widePack R 2007 4 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL04_0.trans qR04_0.symm

private noncomputable def vL05_104 : Nat :=
  sevenBlock! L 2007 11 0 5 104 3 0

private theorem qL05_104 : Dense.pack (L.drop 104) 2007 11 0 5 0 = vL05_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL05_96 : Nat :=
  sevenBlock! L 2007 11 0 5 96 8 vL05_104

private theorem pL05_96 :
    Dense.pack ((L.drop 96).take 8) 2007 11 0 5 vL05_104 = vL05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_96 : Dense.pack (L.drop 96) 2007 11 0 5 0 = vL05_96 :=
  Dense.suffix (start := 96) (count := 8) qL05_104 pL05_96

private noncomputable def vL05_88 : Nat :=
  sevenBlock! L 2007 11 0 5 88 8 vL05_96

private theorem pL05_88 :
    Dense.pack ((L.drop 88).take 8) 2007 11 0 5 vL05_96 = vL05_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_88 : Dense.pack (L.drop 88) 2007 11 0 5 0 = vL05_88 :=
  Dense.suffix (start := 88) (count := 8) qL05_96 pL05_88

private noncomputable def vL05_80 : Nat :=
  sevenBlock! L 2007 11 0 5 80 8 vL05_88

private theorem pL05_80 :
    Dense.pack ((L.drop 80).take 8) 2007 11 0 5 vL05_88 = vL05_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_80 : Dense.pack (L.drop 80) 2007 11 0 5 0 = vL05_80 :=
  Dense.suffix (start := 80) (count := 8) qL05_88 pL05_80

private noncomputable def vL05_72 : Nat :=
  sevenBlock! L 2007 11 0 5 72 8 vL05_80

private theorem pL05_72 :
    Dense.pack ((L.drop 72).take 8) 2007 11 0 5 vL05_80 = vL05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_72 : Dense.pack (L.drop 72) 2007 11 0 5 0 = vL05_72 :=
  Dense.suffix (start := 72) (count := 8) qL05_80 pL05_72

private noncomputable def vL05_64 : Nat :=
  sevenBlock! L 2007 11 0 5 64 8 vL05_72

private theorem pL05_64 :
    Dense.pack ((L.drop 64).take 8) 2007 11 0 5 vL05_72 = vL05_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_64 : Dense.pack (L.drop 64) 2007 11 0 5 0 = vL05_64 :=
  Dense.suffix (start := 64) (count := 8) qL05_72 pL05_64

private noncomputable def vL05_56 : Nat :=
  sevenBlock! L 2007 11 0 5 56 8 vL05_64

private theorem pL05_56 :
    Dense.pack ((L.drop 56).take 8) 2007 11 0 5 vL05_64 = vL05_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_56 : Dense.pack (L.drop 56) 2007 11 0 5 0 = vL05_56 :=
  Dense.suffix (start := 56) (count := 8) qL05_64 pL05_56

private noncomputable def vL05_48 : Nat :=
  sevenBlock! L 2007 11 0 5 48 8 vL05_56

private theorem pL05_48 :
    Dense.pack ((L.drop 48).take 8) 2007 11 0 5 vL05_56 = vL05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_48 : Dense.pack (L.drop 48) 2007 11 0 5 0 = vL05_48 :=
  Dense.suffix (start := 48) (count := 8) qL05_56 pL05_48

private noncomputable def vL05_40 : Nat :=
  sevenBlock! L 2007 11 0 5 40 8 vL05_48

private theorem pL05_40 :
    Dense.pack ((L.drop 40).take 8) 2007 11 0 5 vL05_48 = vL05_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_40 : Dense.pack (L.drop 40) 2007 11 0 5 0 = vL05_40 :=
  Dense.suffix (start := 40) (count := 8) qL05_48 pL05_40

private noncomputable def vL05_32 : Nat :=
  sevenBlock! L 2007 11 0 5 32 8 vL05_40

private theorem pL05_32 :
    Dense.pack ((L.drop 32).take 8) 2007 11 0 5 vL05_40 = vL05_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_32 : Dense.pack (L.drop 32) 2007 11 0 5 0 = vL05_32 :=
  Dense.suffix (start := 32) (count := 8) qL05_40 pL05_32

private noncomputable def vL05_24 : Nat :=
  sevenBlock! L 2007 11 0 5 24 8 vL05_32

private theorem pL05_24 :
    Dense.pack ((L.drop 24).take 8) 2007 11 0 5 vL05_32 = vL05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_24 : Dense.pack (L.drop 24) 2007 11 0 5 0 = vL05_24 :=
  Dense.suffix (start := 24) (count := 8) qL05_32 pL05_24

private noncomputable def vL05_16 : Nat :=
  sevenBlock! L 2007 11 0 5 16 8 vL05_24

private theorem pL05_16 :
    Dense.pack ((L.drop 16).take 8) 2007 11 0 5 vL05_24 = vL05_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_16 : Dense.pack (L.drop 16) 2007 11 0 5 0 = vL05_16 :=
  Dense.suffix (start := 16) (count := 8) qL05_24 pL05_16

private noncomputable def vL05_8 : Nat :=
  sevenBlock! L 2007 11 0 5 8 8 vL05_16

private theorem pL05_8 :
    Dense.pack ((L.drop 8).take 8) 2007 11 0 5 vL05_16 = vL05_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_8 : Dense.pack (L.drop 8) 2007 11 0 5 0 = vL05_8 :=
  Dense.suffix (start := 8) (count := 8) qL05_16 pL05_8

private noncomputable def vL05_0 : Nat :=
  sevenBlock! L 2007 11 0 5 0 8 vL05_8

private theorem pL05_0 : Dense.pack (L.take 8) 2007 11 0 5 vL05_8 = vL05_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL05_0 : Dense.pack L 2007 11 0 5 0 = vL05_0 :=
  Dense.first (count := 8) qL05_8 pL05_0

private noncomputable def vR05_104 : Nat :=
  sevenBlock! R 2007 11 0 5 104 3 0

private theorem qR05_104 : Dense.pack (R.drop 104) 2007 11 0 5 0 = vR05_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR05_96 : Nat :=
  sevenBlock! R 2007 11 0 5 96 8 vR05_104

private theorem pR05_96 :
    Dense.pack ((R.drop 96).take 8) 2007 11 0 5 vR05_104 = vR05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_96 : Dense.pack (R.drop 96) 2007 11 0 5 0 = vR05_96 :=
  Dense.suffix (start := 96) (count := 8) qR05_104 pR05_96

private noncomputable def vR05_88 : Nat :=
  sevenBlock! R 2007 11 0 5 88 8 vR05_96

private theorem pR05_88 :
    Dense.pack ((R.drop 88).take 8) 2007 11 0 5 vR05_96 = vR05_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_88 : Dense.pack (R.drop 88) 2007 11 0 5 0 = vR05_88 :=
  Dense.suffix (start := 88) (count := 8) qR05_96 pR05_88

private noncomputable def vR05_80 : Nat :=
  sevenBlock! R 2007 11 0 5 80 8 vR05_88

private theorem pR05_80 :
    Dense.pack ((R.drop 80).take 8) 2007 11 0 5 vR05_88 = vR05_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_80 : Dense.pack (R.drop 80) 2007 11 0 5 0 = vR05_80 :=
  Dense.suffix (start := 80) (count := 8) qR05_88 pR05_80

private noncomputable def vR05_72 : Nat :=
  sevenBlock! R 2007 11 0 5 72 8 vR05_80

private theorem pR05_72 :
    Dense.pack ((R.drop 72).take 8) 2007 11 0 5 vR05_80 = vR05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_72 : Dense.pack (R.drop 72) 2007 11 0 5 0 = vR05_72 :=
  Dense.suffix (start := 72) (count := 8) qR05_80 pR05_72

private noncomputable def vR05_64 : Nat :=
  sevenBlock! R 2007 11 0 5 64 8 vR05_72

private theorem pR05_64 :
    Dense.pack ((R.drop 64).take 8) 2007 11 0 5 vR05_72 = vR05_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_64 : Dense.pack (R.drop 64) 2007 11 0 5 0 = vR05_64 :=
  Dense.suffix (start := 64) (count := 8) qR05_72 pR05_64

private noncomputable def vR05_56 : Nat :=
  sevenBlock! R 2007 11 0 5 56 8 vR05_64

private theorem pR05_56 :
    Dense.pack ((R.drop 56).take 8) 2007 11 0 5 vR05_64 = vR05_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_56 : Dense.pack (R.drop 56) 2007 11 0 5 0 = vR05_56 :=
  Dense.suffix (start := 56) (count := 8) qR05_64 pR05_56

private noncomputable def vR05_48 : Nat :=
  sevenBlock! R 2007 11 0 5 48 8 vR05_56

private theorem pR05_48 :
    Dense.pack ((R.drop 48).take 8) 2007 11 0 5 vR05_56 = vR05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_48 : Dense.pack (R.drop 48) 2007 11 0 5 0 = vR05_48 :=
  Dense.suffix (start := 48) (count := 8) qR05_56 pR05_48

private noncomputable def vR05_40 : Nat :=
  sevenBlock! R 2007 11 0 5 40 8 vR05_48

private theorem pR05_40 :
    Dense.pack ((R.drop 40).take 8) 2007 11 0 5 vR05_48 = vR05_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_40 : Dense.pack (R.drop 40) 2007 11 0 5 0 = vR05_40 :=
  Dense.suffix (start := 40) (count := 8) qR05_48 pR05_40

private noncomputable def vR05_32 : Nat :=
  sevenBlock! R 2007 11 0 5 32 8 vR05_40

private theorem pR05_32 :
    Dense.pack ((R.drop 32).take 8) 2007 11 0 5 vR05_40 = vR05_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_32 : Dense.pack (R.drop 32) 2007 11 0 5 0 = vR05_32 :=
  Dense.suffix (start := 32) (count := 8) qR05_40 pR05_32

private noncomputable def vR05_24 : Nat :=
  sevenBlock! R 2007 11 0 5 24 8 vR05_32

private theorem pR05_24 :
    Dense.pack ((R.drop 24).take 8) 2007 11 0 5 vR05_32 = vR05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_24 : Dense.pack (R.drop 24) 2007 11 0 5 0 = vR05_24 :=
  Dense.suffix (start := 24) (count := 8) qR05_32 pR05_24

private noncomputable def vR05_16 : Nat :=
  sevenBlock! R 2007 11 0 5 16 8 vR05_24

private theorem pR05_16 :
    Dense.pack ((R.drop 16).take 8) 2007 11 0 5 vR05_24 = vR05_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_16 : Dense.pack (R.drop 16) 2007 11 0 5 0 = vR05_16 :=
  Dense.suffix (start := 16) (count := 8) qR05_24 pR05_16

private noncomputable def vR05_8 : Nat :=
  sevenBlock! R 2007 11 0 5 8 8 vR05_16

private theorem pR05_8 :
    Dense.pack ((R.drop 8).take 8) 2007 11 0 5 vR05_16 = vR05_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_8 : Dense.pack (R.drop 8) 2007 11 0 5 0 = vR05_8 :=
  Dense.suffix (start := 8) (count := 8) qR05_16 pR05_8

private theorem pR05_0 : Dense.pack (R.take 8) 2007 11 0 5 vR05_8 = vL05_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR05_0 : Dense.pack R 2007 11 0 5 0 = vL05_0 :=
  Dense.first (count := 8) qR05_8 pR05_0

theorem joinedA05 : Dense.widePack L 2007 11 0 5 0 = Dense.widePack R 2007 11 0 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL05_0.trans qR05_0.symm

private noncomputable def vL06_104 : Nat :=
  sevenBlock! L 2007 6 0 6 104 3 0

private theorem qL06_104 : Dense.pack (L.drop 104) 2007 6 0 6 0 = vL06_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL06_96 : Nat :=
  sevenBlock! L 2007 6 0 6 96 8 vL06_104

private theorem pL06_96 :
    Dense.pack ((L.drop 96).take 8) 2007 6 0 6 vL06_104 = vL06_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_96 : Dense.pack (L.drop 96) 2007 6 0 6 0 = vL06_96 :=
  Dense.suffix (start := 96) (count := 8) qL06_104 pL06_96

private noncomputable def vL06_88 : Nat :=
  sevenBlock! L 2007 6 0 6 88 8 vL06_96

private theorem pL06_88 :
    Dense.pack ((L.drop 88).take 8) 2007 6 0 6 vL06_96 = vL06_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_88 : Dense.pack (L.drop 88) 2007 6 0 6 0 = vL06_88 :=
  Dense.suffix (start := 88) (count := 8) qL06_96 pL06_88

private noncomputable def vL06_80 : Nat :=
  sevenBlock! L 2007 6 0 6 80 8 vL06_88

private theorem pL06_80 :
    Dense.pack ((L.drop 80).take 8) 2007 6 0 6 vL06_88 = vL06_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_80 : Dense.pack (L.drop 80) 2007 6 0 6 0 = vL06_80 :=
  Dense.suffix (start := 80) (count := 8) qL06_88 pL06_80

private noncomputable def vL06_72 : Nat :=
  sevenBlock! L 2007 6 0 6 72 8 vL06_80

private theorem pL06_72 :
    Dense.pack ((L.drop 72).take 8) 2007 6 0 6 vL06_80 = vL06_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_72 : Dense.pack (L.drop 72) 2007 6 0 6 0 = vL06_72 :=
  Dense.suffix (start := 72) (count := 8) qL06_80 pL06_72

private noncomputable def vL06_64 : Nat :=
  sevenBlock! L 2007 6 0 6 64 8 vL06_72

private theorem pL06_64 :
    Dense.pack ((L.drop 64).take 8) 2007 6 0 6 vL06_72 = vL06_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_64 : Dense.pack (L.drop 64) 2007 6 0 6 0 = vL06_64 :=
  Dense.suffix (start := 64) (count := 8) qL06_72 pL06_64

private noncomputable def vL06_56 : Nat :=
  sevenBlock! L 2007 6 0 6 56 8 vL06_64

private theorem pL06_56 :
    Dense.pack ((L.drop 56).take 8) 2007 6 0 6 vL06_64 = vL06_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_56 : Dense.pack (L.drop 56) 2007 6 0 6 0 = vL06_56 :=
  Dense.suffix (start := 56) (count := 8) qL06_64 pL06_56

private noncomputable def vL06_48 : Nat :=
  sevenBlock! L 2007 6 0 6 48 8 vL06_56

private theorem pL06_48 :
    Dense.pack ((L.drop 48).take 8) 2007 6 0 6 vL06_56 = vL06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_48 : Dense.pack (L.drop 48) 2007 6 0 6 0 = vL06_48 :=
  Dense.suffix (start := 48) (count := 8) qL06_56 pL06_48

private noncomputable def vL06_40 : Nat :=
  sevenBlock! L 2007 6 0 6 40 8 vL06_48

private theorem pL06_40 :
    Dense.pack ((L.drop 40).take 8) 2007 6 0 6 vL06_48 = vL06_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_40 : Dense.pack (L.drop 40) 2007 6 0 6 0 = vL06_40 :=
  Dense.suffix (start := 40) (count := 8) qL06_48 pL06_40

private noncomputable def vL06_32 : Nat :=
  sevenBlock! L 2007 6 0 6 32 8 vL06_40

private theorem pL06_32 :
    Dense.pack ((L.drop 32).take 8) 2007 6 0 6 vL06_40 = vL06_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_32 : Dense.pack (L.drop 32) 2007 6 0 6 0 = vL06_32 :=
  Dense.suffix (start := 32) (count := 8) qL06_40 pL06_32

private noncomputable def vL06_24 : Nat :=
  sevenBlock! L 2007 6 0 6 24 8 vL06_32

private theorem pL06_24 :
    Dense.pack ((L.drop 24).take 8) 2007 6 0 6 vL06_32 = vL06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_24 : Dense.pack (L.drop 24) 2007 6 0 6 0 = vL06_24 :=
  Dense.suffix (start := 24) (count := 8) qL06_32 pL06_24

private noncomputable def vL06_16 : Nat :=
  sevenBlock! L 2007 6 0 6 16 8 vL06_24

private theorem pL06_16 :
    Dense.pack ((L.drop 16).take 8) 2007 6 0 6 vL06_24 = vL06_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_16 : Dense.pack (L.drop 16) 2007 6 0 6 0 = vL06_16 :=
  Dense.suffix (start := 16) (count := 8) qL06_24 pL06_16

private noncomputable def vL06_8 : Nat :=
  sevenBlock! L 2007 6 0 6 8 8 vL06_16

private theorem pL06_8 :
    Dense.pack ((L.drop 8).take 8) 2007 6 0 6 vL06_16 = vL06_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_8 : Dense.pack (L.drop 8) 2007 6 0 6 0 = vL06_8 :=
  Dense.suffix (start := 8) (count := 8) qL06_16 pL06_8

private noncomputable def vL06_0 : Nat :=
  sevenBlock! L 2007 6 0 6 0 8 vL06_8

private theorem pL06_0 : Dense.pack (L.take 8) 2007 6 0 6 vL06_8 = vL06_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL06_0 : Dense.pack L 2007 6 0 6 0 = vL06_0 :=
  Dense.first (count := 8) qL06_8 pL06_0

private noncomputable def vR06_104 : Nat :=
  sevenBlock! R 2007 6 0 6 104 3 0

private theorem qR06_104 : Dense.pack (R.drop 104) 2007 6 0 6 0 = vR06_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR06_96 : Nat :=
  sevenBlock! R 2007 6 0 6 96 8 vR06_104

private theorem pR06_96 :
    Dense.pack ((R.drop 96).take 8) 2007 6 0 6 vR06_104 = vR06_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_96 : Dense.pack (R.drop 96) 2007 6 0 6 0 = vR06_96 :=
  Dense.suffix (start := 96) (count := 8) qR06_104 pR06_96

private noncomputable def vR06_88 : Nat :=
  sevenBlock! R 2007 6 0 6 88 8 vR06_96

private theorem pR06_88 :
    Dense.pack ((R.drop 88).take 8) 2007 6 0 6 vR06_96 = vR06_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_88 : Dense.pack (R.drop 88) 2007 6 0 6 0 = vR06_88 :=
  Dense.suffix (start := 88) (count := 8) qR06_96 pR06_88

private noncomputable def vR06_80 : Nat :=
  sevenBlock! R 2007 6 0 6 80 8 vR06_88

private theorem pR06_80 :
    Dense.pack ((R.drop 80).take 8) 2007 6 0 6 vR06_88 = vR06_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_80 : Dense.pack (R.drop 80) 2007 6 0 6 0 = vR06_80 :=
  Dense.suffix (start := 80) (count := 8) qR06_88 pR06_80

private noncomputable def vR06_72 : Nat :=
  sevenBlock! R 2007 6 0 6 72 8 vR06_80

private theorem pR06_72 :
    Dense.pack ((R.drop 72).take 8) 2007 6 0 6 vR06_80 = vR06_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_72 : Dense.pack (R.drop 72) 2007 6 0 6 0 = vR06_72 :=
  Dense.suffix (start := 72) (count := 8) qR06_80 pR06_72

private noncomputable def vR06_64 : Nat :=
  sevenBlock! R 2007 6 0 6 64 8 vR06_72

private theorem pR06_64 :
    Dense.pack ((R.drop 64).take 8) 2007 6 0 6 vR06_72 = vR06_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_64 : Dense.pack (R.drop 64) 2007 6 0 6 0 = vR06_64 :=
  Dense.suffix (start := 64) (count := 8) qR06_72 pR06_64

private noncomputable def vR06_56 : Nat :=
  sevenBlock! R 2007 6 0 6 56 8 vR06_64

private theorem pR06_56 :
    Dense.pack ((R.drop 56).take 8) 2007 6 0 6 vR06_64 = vR06_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_56 : Dense.pack (R.drop 56) 2007 6 0 6 0 = vR06_56 :=
  Dense.suffix (start := 56) (count := 8) qR06_64 pR06_56

private noncomputable def vR06_48 : Nat :=
  sevenBlock! R 2007 6 0 6 48 8 vR06_56

private theorem pR06_48 :
    Dense.pack ((R.drop 48).take 8) 2007 6 0 6 vR06_56 = vR06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_48 : Dense.pack (R.drop 48) 2007 6 0 6 0 = vR06_48 :=
  Dense.suffix (start := 48) (count := 8) qR06_56 pR06_48

private noncomputable def vR06_40 : Nat :=
  sevenBlock! R 2007 6 0 6 40 8 vR06_48

private theorem pR06_40 :
    Dense.pack ((R.drop 40).take 8) 2007 6 0 6 vR06_48 = vR06_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_40 : Dense.pack (R.drop 40) 2007 6 0 6 0 = vR06_40 :=
  Dense.suffix (start := 40) (count := 8) qR06_48 pR06_40

private noncomputable def vR06_32 : Nat :=
  sevenBlock! R 2007 6 0 6 32 8 vR06_40

private theorem pR06_32 :
    Dense.pack ((R.drop 32).take 8) 2007 6 0 6 vR06_40 = vR06_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_32 : Dense.pack (R.drop 32) 2007 6 0 6 0 = vR06_32 :=
  Dense.suffix (start := 32) (count := 8) qR06_40 pR06_32

private noncomputable def vR06_24 : Nat :=
  sevenBlock! R 2007 6 0 6 24 8 vR06_32

private theorem pR06_24 :
    Dense.pack ((R.drop 24).take 8) 2007 6 0 6 vR06_32 = vR06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_24 : Dense.pack (R.drop 24) 2007 6 0 6 0 = vR06_24 :=
  Dense.suffix (start := 24) (count := 8) qR06_32 pR06_24

private noncomputable def vR06_16 : Nat :=
  sevenBlock! R 2007 6 0 6 16 8 vR06_24

private theorem pR06_16 :
    Dense.pack ((R.drop 16).take 8) 2007 6 0 6 vR06_24 = vR06_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_16 : Dense.pack (R.drop 16) 2007 6 0 6 0 = vR06_16 :=
  Dense.suffix (start := 16) (count := 8) qR06_24 pR06_16

private noncomputable def vR06_8 : Nat :=
  sevenBlock! R 2007 6 0 6 8 8 vR06_16

private theorem pR06_8 :
    Dense.pack ((R.drop 8).take 8) 2007 6 0 6 vR06_16 = vR06_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_8 : Dense.pack (R.drop 8) 2007 6 0 6 0 = vR06_8 :=
  Dense.suffix (start := 8) (count := 8) qR06_16 pR06_8

private theorem pR06_0 : Dense.pack (R.take 8) 2007 6 0 6 vR06_8 = vL06_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR06_0 : Dense.pack R 2007 6 0 6 0 = vL06_0 :=
  Dense.first (count := 8) qR06_8 pR06_0

theorem joinedA06 : Dense.widePack L 2007 6 0 6 0 = Dense.widePack R 2007 6 0 6 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL06_0.trans qR06_0.symm

private noncomputable def vL07_104 : Nat :=
  sevenBlock! L 2007 2 0 7 104 3 0

private theorem qL07_104 : Dense.pack (L.drop 104) 2007 2 0 7 0 = vL07_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL07_96 : Nat :=
  sevenBlock! L 2007 2 0 7 96 8 vL07_104

private theorem pL07_96 :
    Dense.pack ((L.drop 96).take 8) 2007 2 0 7 vL07_104 = vL07_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_96 : Dense.pack (L.drop 96) 2007 2 0 7 0 = vL07_96 :=
  Dense.suffix (start := 96) (count := 8) qL07_104 pL07_96

private noncomputable def vL07_88 : Nat :=
  sevenBlock! L 2007 2 0 7 88 8 vL07_96

private theorem pL07_88 :
    Dense.pack ((L.drop 88).take 8) 2007 2 0 7 vL07_96 = vL07_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_88 : Dense.pack (L.drop 88) 2007 2 0 7 0 = vL07_88 :=
  Dense.suffix (start := 88) (count := 8) qL07_96 pL07_88

private noncomputable def vL07_80 : Nat :=
  sevenBlock! L 2007 2 0 7 80 8 vL07_88

private theorem pL07_80 :
    Dense.pack ((L.drop 80).take 8) 2007 2 0 7 vL07_88 = vL07_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_80 : Dense.pack (L.drop 80) 2007 2 0 7 0 = vL07_80 :=
  Dense.suffix (start := 80) (count := 8) qL07_88 pL07_80

private noncomputable def vL07_72 : Nat :=
  sevenBlock! L 2007 2 0 7 72 8 vL07_80

private theorem pL07_72 :
    Dense.pack ((L.drop 72).take 8) 2007 2 0 7 vL07_80 = vL07_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_72 : Dense.pack (L.drop 72) 2007 2 0 7 0 = vL07_72 :=
  Dense.suffix (start := 72) (count := 8) qL07_80 pL07_72

private noncomputable def vL07_64 : Nat :=
  sevenBlock! L 2007 2 0 7 64 8 vL07_72

private theorem pL07_64 :
    Dense.pack ((L.drop 64).take 8) 2007 2 0 7 vL07_72 = vL07_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_64 : Dense.pack (L.drop 64) 2007 2 0 7 0 = vL07_64 :=
  Dense.suffix (start := 64) (count := 8) qL07_72 pL07_64

private noncomputable def vL07_56 : Nat :=
  sevenBlock! L 2007 2 0 7 56 8 vL07_64

private theorem pL07_56 :
    Dense.pack ((L.drop 56).take 8) 2007 2 0 7 vL07_64 = vL07_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_56 : Dense.pack (L.drop 56) 2007 2 0 7 0 = vL07_56 :=
  Dense.suffix (start := 56) (count := 8) qL07_64 pL07_56

private noncomputable def vL07_48 : Nat :=
  sevenBlock! L 2007 2 0 7 48 8 vL07_56

private theorem pL07_48 :
    Dense.pack ((L.drop 48).take 8) 2007 2 0 7 vL07_56 = vL07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_48 : Dense.pack (L.drop 48) 2007 2 0 7 0 = vL07_48 :=
  Dense.suffix (start := 48) (count := 8) qL07_56 pL07_48

private noncomputable def vL07_40 : Nat :=
  sevenBlock! L 2007 2 0 7 40 8 vL07_48

private theorem pL07_40 :
    Dense.pack ((L.drop 40).take 8) 2007 2 0 7 vL07_48 = vL07_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_40 : Dense.pack (L.drop 40) 2007 2 0 7 0 = vL07_40 :=
  Dense.suffix (start := 40) (count := 8) qL07_48 pL07_40

private noncomputable def vL07_32 : Nat :=
  sevenBlock! L 2007 2 0 7 32 8 vL07_40

private theorem pL07_32 :
    Dense.pack ((L.drop 32).take 8) 2007 2 0 7 vL07_40 = vL07_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_32 : Dense.pack (L.drop 32) 2007 2 0 7 0 = vL07_32 :=
  Dense.suffix (start := 32) (count := 8) qL07_40 pL07_32

private noncomputable def vL07_24 : Nat :=
  sevenBlock! L 2007 2 0 7 24 8 vL07_32

private theorem pL07_24 :
    Dense.pack ((L.drop 24).take 8) 2007 2 0 7 vL07_32 = vL07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_24 : Dense.pack (L.drop 24) 2007 2 0 7 0 = vL07_24 :=
  Dense.suffix (start := 24) (count := 8) qL07_32 pL07_24

private noncomputable def vL07_16 : Nat :=
  sevenBlock! L 2007 2 0 7 16 8 vL07_24

private theorem pL07_16 :
    Dense.pack ((L.drop 16).take 8) 2007 2 0 7 vL07_24 = vL07_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_16 : Dense.pack (L.drop 16) 2007 2 0 7 0 = vL07_16 :=
  Dense.suffix (start := 16) (count := 8) qL07_24 pL07_16

private noncomputable def vL07_8 : Nat :=
  sevenBlock! L 2007 2 0 7 8 8 vL07_16

private theorem pL07_8 :
    Dense.pack ((L.drop 8).take 8) 2007 2 0 7 vL07_16 = vL07_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_8 : Dense.pack (L.drop 8) 2007 2 0 7 0 = vL07_8 :=
  Dense.suffix (start := 8) (count := 8) qL07_16 pL07_8

private noncomputable def vL07_0 : Nat :=
  sevenBlock! L 2007 2 0 7 0 8 vL07_8

private theorem pL07_0 : Dense.pack (L.take 8) 2007 2 0 7 vL07_8 = vL07_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL07_0 : Dense.pack L 2007 2 0 7 0 = vL07_0 :=
  Dense.first (count := 8) qL07_8 pL07_0

private noncomputable def vR07_104 : Nat :=
  sevenBlock! R 2007 2 0 7 104 3 0

private theorem qR07_104 : Dense.pack (R.drop 104) 2007 2 0 7 0 = vR07_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR07_96 : Nat :=
  sevenBlock! R 2007 2 0 7 96 8 vR07_104

private theorem pR07_96 :
    Dense.pack ((R.drop 96).take 8) 2007 2 0 7 vR07_104 = vR07_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_96 : Dense.pack (R.drop 96) 2007 2 0 7 0 = vR07_96 :=
  Dense.suffix (start := 96) (count := 8) qR07_104 pR07_96

private noncomputable def vR07_88 : Nat :=
  sevenBlock! R 2007 2 0 7 88 8 vR07_96

private theorem pR07_88 :
    Dense.pack ((R.drop 88).take 8) 2007 2 0 7 vR07_96 = vR07_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_88 : Dense.pack (R.drop 88) 2007 2 0 7 0 = vR07_88 :=
  Dense.suffix (start := 88) (count := 8) qR07_96 pR07_88

private noncomputable def vR07_80 : Nat :=
  sevenBlock! R 2007 2 0 7 80 8 vR07_88

private theorem pR07_80 :
    Dense.pack ((R.drop 80).take 8) 2007 2 0 7 vR07_88 = vR07_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_80 : Dense.pack (R.drop 80) 2007 2 0 7 0 = vR07_80 :=
  Dense.suffix (start := 80) (count := 8) qR07_88 pR07_80

private noncomputable def vR07_72 : Nat :=
  sevenBlock! R 2007 2 0 7 72 8 vR07_80

private theorem pR07_72 :
    Dense.pack ((R.drop 72).take 8) 2007 2 0 7 vR07_80 = vR07_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_72 : Dense.pack (R.drop 72) 2007 2 0 7 0 = vR07_72 :=
  Dense.suffix (start := 72) (count := 8) qR07_80 pR07_72

private noncomputable def vR07_64 : Nat :=
  sevenBlock! R 2007 2 0 7 64 8 vR07_72

private theorem pR07_64 :
    Dense.pack ((R.drop 64).take 8) 2007 2 0 7 vR07_72 = vR07_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_64 : Dense.pack (R.drop 64) 2007 2 0 7 0 = vR07_64 :=
  Dense.suffix (start := 64) (count := 8) qR07_72 pR07_64

private noncomputable def vR07_56 : Nat :=
  sevenBlock! R 2007 2 0 7 56 8 vR07_64

private theorem pR07_56 :
    Dense.pack ((R.drop 56).take 8) 2007 2 0 7 vR07_64 = vR07_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_56 : Dense.pack (R.drop 56) 2007 2 0 7 0 = vR07_56 :=
  Dense.suffix (start := 56) (count := 8) qR07_64 pR07_56

private noncomputable def vR07_48 : Nat :=
  sevenBlock! R 2007 2 0 7 48 8 vR07_56

private theorem pR07_48 :
    Dense.pack ((R.drop 48).take 8) 2007 2 0 7 vR07_56 = vR07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_48 : Dense.pack (R.drop 48) 2007 2 0 7 0 = vR07_48 :=
  Dense.suffix (start := 48) (count := 8) qR07_56 pR07_48

private noncomputable def vR07_40 : Nat :=
  sevenBlock! R 2007 2 0 7 40 8 vR07_48

private theorem pR07_40 :
    Dense.pack ((R.drop 40).take 8) 2007 2 0 7 vR07_48 = vR07_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_40 : Dense.pack (R.drop 40) 2007 2 0 7 0 = vR07_40 :=
  Dense.suffix (start := 40) (count := 8) qR07_48 pR07_40

private noncomputable def vR07_32 : Nat :=
  sevenBlock! R 2007 2 0 7 32 8 vR07_40

private theorem pR07_32 :
    Dense.pack ((R.drop 32).take 8) 2007 2 0 7 vR07_40 = vR07_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_32 : Dense.pack (R.drop 32) 2007 2 0 7 0 = vR07_32 :=
  Dense.suffix (start := 32) (count := 8) qR07_40 pR07_32

private noncomputable def vR07_24 : Nat :=
  sevenBlock! R 2007 2 0 7 24 8 vR07_32

private theorem pR07_24 :
    Dense.pack ((R.drop 24).take 8) 2007 2 0 7 vR07_32 = vR07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_24 : Dense.pack (R.drop 24) 2007 2 0 7 0 = vR07_24 :=
  Dense.suffix (start := 24) (count := 8) qR07_32 pR07_24

private noncomputable def vR07_16 : Nat :=
  sevenBlock! R 2007 2 0 7 16 8 vR07_24

private theorem pR07_16 :
    Dense.pack ((R.drop 16).take 8) 2007 2 0 7 vR07_24 = vR07_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_16 : Dense.pack (R.drop 16) 2007 2 0 7 0 = vR07_16 :=
  Dense.suffix (start := 16) (count := 8) qR07_24 pR07_16

private noncomputable def vR07_8 : Nat :=
  sevenBlock! R 2007 2 0 7 8 8 vR07_16

private theorem pR07_8 :
    Dense.pack ((R.drop 8).take 8) 2007 2 0 7 vR07_16 = vR07_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_8 : Dense.pack (R.drop 8) 2007 2 0 7 0 = vR07_8 :=
  Dense.suffix (start := 8) (count := 8) qR07_16 pR07_8

private theorem pR07_0 : Dense.pack (R.take 8) 2007 2 0 7 vR07_8 = vL07_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR07_0 : Dense.pack R 2007 2 0 7 0 = vL07_0 :=
  Dense.first (count := 8) qR07_8 pR07_0

theorem joinedA07 : Dense.widePack L 2007 2 0 7 0 = Dense.widePack R 2007 2 0 7 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL07_0.trans qR07_0.symm

end Erdos699.Peaks.Eight.P1304Case106
