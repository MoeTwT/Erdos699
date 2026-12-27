module

public import Erdos699.EightPoly1304AData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinates 4, 5, 6, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P1304Case106
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL40_104 : Nat :=
  sevenBlock! L 2007 4 4 0 104 3 0

private theorem qL40_104 : Dense.pack (L.drop 104) 2007 4 4 0 0 = vL40_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL40_96 : Nat :=
  sevenBlock! L 2007 4 4 0 96 8 vL40_104

private theorem pL40_96 :
    Dense.pack ((L.drop 96).take 8) 2007 4 4 0 vL40_104 = vL40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_96 : Dense.pack (L.drop 96) 2007 4 4 0 0 = vL40_96 :=
  Dense.suffix (start := 96) (count := 8) qL40_104 pL40_96

private noncomputable def vL40_88 : Nat :=
  sevenBlock! L 2007 4 4 0 88 8 vL40_96

private theorem pL40_88 :
    Dense.pack ((L.drop 88).take 8) 2007 4 4 0 vL40_96 = vL40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_88 : Dense.pack (L.drop 88) 2007 4 4 0 0 = vL40_88 :=
  Dense.suffix (start := 88) (count := 8) qL40_96 pL40_88

private noncomputable def vL40_80 : Nat :=
  sevenBlock! L 2007 4 4 0 80 8 vL40_88

private theorem pL40_80 :
    Dense.pack ((L.drop 80).take 8) 2007 4 4 0 vL40_88 = vL40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_80 : Dense.pack (L.drop 80) 2007 4 4 0 0 = vL40_80 :=
  Dense.suffix (start := 80) (count := 8) qL40_88 pL40_80

private noncomputable def vL40_72 : Nat :=
  sevenBlock! L 2007 4 4 0 72 8 vL40_80

private theorem pL40_72 :
    Dense.pack ((L.drop 72).take 8) 2007 4 4 0 vL40_80 = vL40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_72 : Dense.pack (L.drop 72) 2007 4 4 0 0 = vL40_72 :=
  Dense.suffix (start := 72) (count := 8) qL40_80 pL40_72

private noncomputable def vL40_64 : Nat :=
  sevenBlock! L 2007 4 4 0 64 8 vL40_72

private theorem pL40_64 :
    Dense.pack ((L.drop 64).take 8) 2007 4 4 0 vL40_72 = vL40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_64 : Dense.pack (L.drop 64) 2007 4 4 0 0 = vL40_64 :=
  Dense.suffix (start := 64) (count := 8) qL40_72 pL40_64

private noncomputable def vL40_56 : Nat :=
  sevenBlock! L 2007 4 4 0 56 8 vL40_64

private theorem pL40_56 :
    Dense.pack ((L.drop 56).take 8) 2007 4 4 0 vL40_64 = vL40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_56 : Dense.pack (L.drop 56) 2007 4 4 0 0 = vL40_56 :=
  Dense.suffix (start := 56) (count := 8) qL40_64 pL40_56

private noncomputable def vL40_48 : Nat :=
  sevenBlock! L 2007 4 4 0 48 8 vL40_56

private theorem pL40_48 :
    Dense.pack ((L.drop 48).take 8) 2007 4 4 0 vL40_56 = vL40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_48 : Dense.pack (L.drop 48) 2007 4 4 0 0 = vL40_48 :=
  Dense.suffix (start := 48) (count := 8) qL40_56 pL40_48

private noncomputable def vL40_40 : Nat :=
  sevenBlock! L 2007 4 4 0 40 8 vL40_48

private theorem pL40_40 :
    Dense.pack ((L.drop 40).take 8) 2007 4 4 0 vL40_48 = vL40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_40 : Dense.pack (L.drop 40) 2007 4 4 0 0 = vL40_40 :=
  Dense.suffix (start := 40) (count := 8) qL40_48 pL40_40

private noncomputable def vL40_32 : Nat :=
  sevenBlock! L 2007 4 4 0 32 8 vL40_40

private theorem pL40_32 :
    Dense.pack ((L.drop 32).take 8) 2007 4 4 0 vL40_40 = vL40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_32 : Dense.pack (L.drop 32) 2007 4 4 0 0 = vL40_32 :=
  Dense.suffix (start := 32) (count := 8) qL40_40 pL40_32

private noncomputable def vL40_24 : Nat :=
  sevenBlock! L 2007 4 4 0 24 8 vL40_32

private theorem pL40_24 :
    Dense.pack ((L.drop 24).take 8) 2007 4 4 0 vL40_32 = vL40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_24 : Dense.pack (L.drop 24) 2007 4 4 0 0 = vL40_24 :=
  Dense.suffix (start := 24) (count := 8) qL40_32 pL40_24

private noncomputable def vL40_16 : Nat :=
  sevenBlock! L 2007 4 4 0 16 8 vL40_24

private theorem pL40_16 :
    Dense.pack ((L.drop 16).take 8) 2007 4 4 0 vL40_24 = vL40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_16 : Dense.pack (L.drop 16) 2007 4 4 0 0 = vL40_16 :=
  Dense.suffix (start := 16) (count := 8) qL40_24 pL40_16

private noncomputable def vL40_8 : Nat :=
  sevenBlock! L 2007 4 4 0 8 8 vL40_16

private theorem pL40_8 :
    Dense.pack ((L.drop 8).take 8) 2007 4 4 0 vL40_16 = vL40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_8 : Dense.pack (L.drop 8) 2007 4 4 0 0 = vL40_8 :=
  Dense.suffix (start := 8) (count := 8) qL40_16 pL40_8

private noncomputable def vL40_0 : Nat :=
  sevenBlock! L 2007 4 4 0 0 8 vL40_8

private theorem pL40_0 : Dense.pack (L.take 8) 2007 4 4 0 vL40_8 = vL40_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL40_0 : Dense.pack L 2007 4 4 0 0 = vL40_0 :=
  Dense.first (count := 8) qL40_8 pL40_0

private noncomputable def vR40_104 : Nat :=
  sevenBlock! R 2007 4 4 0 104 3 0

private theorem qR40_104 : Dense.pack (R.drop 104) 2007 4 4 0 0 = vR40_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR40_96 : Nat :=
  sevenBlock! R 2007 4 4 0 96 8 vR40_104

private theorem pR40_96 :
    Dense.pack ((R.drop 96).take 8) 2007 4 4 0 vR40_104 = vR40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_96 : Dense.pack (R.drop 96) 2007 4 4 0 0 = vR40_96 :=
  Dense.suffix (start := 96) (count := 8) qR40_104 pR40_96

private noncomputable def vR40_88 : Nat :=
  sevenBlock! R 2007 4 4 0 88 8 vR40_96

private theorem pR40_88 :
    Dense.pack ((R.drop 88).take 8) 2007 4 4 0 vR40_96 = vR40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_88 : Dense.pack (R.drop 88) 2007 4 4 0 0 = vR40_88 :=
  Dense.suffix (start := 88) (count := 8) qR40_96 pR40_88

private noncomputable def vR40_80 : Nat :=
  sevenBlock! R 2007 4 4 0 80 8 vR40_88

private theorem pR40_80 :
    Dense.pack ((R.drop 80).take 8) 2007 4 4 0 vR40_88 = vR40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_80 : Dense.pack (R.drop 80) 2007 4 4 0 0 = vR40_80 :=
  Dense.suffix (start := 80) (count := 8) qR40_88 pR40_80

private noncomputable def vR40_72 : Nat :=
  sevenBlock! R 2007 4 4 0 72 8 vR40_80

private theorem pR40_72 :
    Dense.pack ((R.drop 72).take 8) 2007 4 4 0 vR40_80 = vR40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_72 : Dense.pack (R.drop 72) 2007 4 4 0 0 = vR40_72 :=
  Dense.suffix (start := 72) (count := 8) qR40_80 pR40_72

private noncomputable def vR40_64 : Nat :=
  sevenBlock! R 2007 4 4 0 64 8 vR40_72

private theorem pR40_64 :
    Dense.pack ((R.drop 64).take 8) 2007 4 4 0 vR40_72 = vR40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_64 : Dense.pack (R.drop 64) 2007 4 4 0 0 = vR40_64 :=
  Dense.suffix (start := 64) (count := 8) qR40_72 pR40_64

private noncomputable def vR40_56 : Nat :=
  sevenBlock! R 2007 4 4 0 56 8 vR40_64

private theorem pR40_56 :
    Dense.pack ((R.drop 56).take 8) 2007 4 4 0 vR40_64 = vR40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_56 : Dense.pack (R.drop 56) 2007 4 4 0 0 = vR40_56 :=
  Dense.suffix (start := 56) (count := 8) qR40_64 pR40_56

private noncomputable def vR40_48 : Nat :=
  sevenBlock! R 2007 4 4 0 48 8 vR40_56

private theorem pR40_48 :
    Dense.pack ((R.drop 48).take 8) 2007 4 4 0 vR40_56 = vR40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_48 : Dense.pack (R.drop 48) 2007 4 4 0 0 = vR40_48 :=
  Dense.suffix (start := 48) (count := 8) qR40_56 pR40_48

private noncomputable def vR40_40 : Nat :=
  sevenBlock! R 2007 4 4 0 40 8 vR40_48

private theorem pR40_40 :
    Dense.pack ((R.drop 40).take 8) 2007 4 4 0 vR40_48 = vR40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_40 : Dense.pack (R.drop 40) 2007 4 4 0 0 = vR40_40 :=
  Dense.suffix (start := 40) (count := 8) qR40_48 pR40_40

private noncomputable def vR40_32 : Nat :=
  sevenBlock! R 2007 4 4 0 32 8 vR40_40

private theorem pR40_32 :
    Dense.pack ((R.drop 32).take 8) 2007 4 4 0 vR40_40 = vR40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_32 : Dense.pack (R.drop 32) 2007 4 4 0 0 = vR40_32 :=
  Dense.suffix (start := 32) (count := 8) qR40_40 pR40_32

private noncomputable def vR40_24 : Nat :=
  sevenBlock! R 2007 4 4 0 24 8 vR40_32

private theorem pR40_24 :
    Dense.pack ((R.drop 24).take 8) 2007 4 4 0 vR40_32 = vR40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_24 : Dense.pack (R.drop 24) 2007 4 4 0 0 = vR40_24 :=
  Dense.suffix (start := 24) (count := 8) qR40_32 pR40_24

private noncomputable def vR40_16 : Nat :=
  sevenBlock! R 2007 4 4 0 16 8 vR40_24

private theorem pR40_16 :
    Dense.pack ((R.drop 16).take 8) 2007 4 4 0 vR40_24 = vR40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_16 : Dense.pack (R.drop 16) 2007 4 4 0 0 = vR40_16 :=
  Dense.suffix (start := 16) (count := 8) qR40_24 pR40_16

private noncomputable def vR40_8 : Nat :=
  sevenBlock! R 2007 4 4 0 8 8 vR40_16

private theorem pR40_8 :
    Dense.pack ((R.drop 8).take 8) 2007 4 4 0 vR40_16 = vR40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_8 : Dense.pack (R.drop 8) 2007 4 4 0 0 = vR40_8 :=
  Dense.suffix (start := 8) (count := 8) qR40_16 pR40_8

private theorem pR40_0 : Dense.pack (R.take 8) 2007 4 4 0 vR40_8 = vL40_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR40_0 : Dense.pack R 2007 4 4 0 0 = vL40_0 :=
  Dense.first (count := 8) qR40_8 pR40_0

theorem joinedA40 : Dense.widePack L 2007 4 4 0 0 = Dense.widePack R 2007 4 4 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL40_0.trans qR40_0.symm

private noncomputable def vL41_104 : Nat :=
  sevenBlock! L 2007 17 4 1 104 3 0

private theorem qL41_104 : Dense.pack (L.drop 104) 2007 17 4 1 0 = vL41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL41_96 : Nat :=
  sevenBlock! L 2007 17 4 1 96 8 vL41_104

private theorem pL41_96 :
    Dense.pack ((L.drop 96).take 8) 2007 17 4 1 vL41_104 = vL41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_96 : Dense.pack (L.drop 96) 2007 17 4 1 0 = vL41_96 :=
  Dense.suffix (start := 96) (count := 8) qL41_104 pL41_96

private noncomputable def vL41_88 : Nat :=
  sevenBlock! L 2007 17 4 1 88 8 vL41_96

private theorem pL41_88 :
    Dense.pack ((L.drop 88).take 8) 2007 17 4 1 vL41_96 = vL41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_88 : Dense.pack (L.drop 88) 2007 17 4 1 0 = vL41_88 :=
  Dense.suffix (start := 88) (count := 8) qL41_96 pL41_88

private noncomputable def vL41_80 : Nat :=
  sevenBlock! L 2007 17 4 1 80 8 vL41_88

private theorem pL41_80 :
    Dense.pack ((L.drop 80).take 8) 2007 17 4 1 vL41_88 = vL41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_80 : Dense.pack (L.drop 80) 2007 17 4 1 0 = vL41_80 :=
  Dense.suffix (start := 80) (count := 8) qL41_88 pL41_80

private noncomputable def vL41_72 : Nat :=
  sevenBlock! L 2007 17 4 1 72 8 vL41_80

private theorem pL41_72 :
    Dense.pack ((L.drop 72).take 8) 2007 17 4 1 vL41_80 = vL41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_72 : Dense.pack (L.drop 72) 2007 17 4 1 0 = vL41_72 :=
  Dense.suffix (start := 72) (count := 8) qL41_80 pL41_72

private noncomputable def vL41_64 : Nat :=
  sevenBlock! L 2007 17 4 1 64 8 vL41_72

private theorem pL41_64 :
    Dense.pack ((L.drop 64).take 8) 2007 17 4 1 vL41_72 = vL41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_64 : Dense.pack (L.drop 64) 2007 17 4 1 0 = vL41_64 :=
  Dense.suffix (start := 64) (count := 8) qL41_72 pL41_64

private noncomputable def vL41_56 : Nat :=
  sevenBlock! L 2007 17 4 1 56 8 vL41_64

private theorem pL41_56 :
    Dense.pack ((L.drop 56).take 8) 2007 17 4 1 vL41_64 = vL41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_56 : Dense.pack (L.drop 56) 2007 17 4 1 0 = vL41_56 :=
  Dense.suffix (start := 56) (count := 8) qL41_64 pL41_56

private noncomputable def vL41_48 : Nat :=
  sevenBlock! L 2007 17 4 1 48 8 vL41_56

private theorem pL41_48 :
    Dense.pack ((L.drop 48).take 8) 2007 17 4 1 vL41_56 = vL41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_48 : Dense.pack (L.drop 48) 2007 17 4 1 0 = vL41_48 :=
  Dense.suffix (start := 48) (count := 8) qL41_56 pL41_48

private noncomputable def vL41_40 : Nat :=
  sevenBlock! L 2007 17 4 1 40 8 vL41_48

private theorem pL41_40 :
    Dense.pack ((L.drop 40).take 8) 2007 17 4 1 vL41_48 = vL41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_40 : Dense.pack (L.drop 40) 2007 17 4 1 0 = vL41_40 :=
  Dense.suffix (start := 40) (count := 8) qL41_48 pL41_40

private noncomputable def vL41_32 : Nat :=
  sevenBlock! L 2007 17 4 1 32 8 vL41_40

private theorem pL41_32 :
    Dense.pack ((L.drop 32).take 8) 2007 17 4 1 vL41_40 = vL41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_32 : Dense.pack (L.drop 32) 2007 17 4 1 0 = vL41_32 :=
  Dense.suffix (start := 32) (count := 8) qL41_40 pL41_32

private noncomputable def vL41_24 : Nat :=
  sevenBlock! L 2007 17 4 1 24 8 vL41_32

private theorem pL41_24 :
    Dense.pack ((L.drop 24).take 8) 2007 17 4 1 vL41_32 = vL41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_24 : Dense.pack (L.drop 24) 2007 17 4 1 0 = vL41_24 :=
  Dense.suffix (start := 24) (count := 8) qL41_32 pL41_24

private noncomputable def vL41_16 : Nat :=
  sevenBlock! L 2007 17 4 1 16 8 vL41_24

private theorem pL41_16 :
    Dense.pack ((L.drop 16).take 8) 2007 17 4 1 vL41_24 = vL41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_16 : Dense.pack (L.drop 16) 2007 17 4 1 0 = vL41_16 :=
  Dense.suffix (start := 16) (count := 8) qL41_24 pL41_16

private noncomputable def vL41_8 : Nat :=
  sevenBlock! L 2007 17 4 1 8 8 vL41_16

private theorem pL41_8 :
    Dense.pack ((L.drop 8).take 8) 2007 17 4 1 vL41_16 = vL41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_8 : Dense.pack (L.drop 8) 2007 17 4 1 0 = vL41_8 :=
  Dense.suffix (start := 8) (count := 8) qL41_16 pL41_8

private noncomputable def vL41_0 : Nat :=
  sevenBlock! L 2007 17 4 1 0 8 vL41_8

private theorem pL41_0 : Dense.pack (L.take 8) 2007 17 4 1 vL41_8 = vL41_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL41_0 : Dense.pack L 2007 17 4 1 0 = vL41_0 :=
  Dense.first (count := 8) qL41_8 pL41_0

private noncomputable def vR41_104 : Nat :=
  sevenBlock! R 2007 17 4 1 104 3 0

private theorem qR41_104 : Dense.pack (R.drop 104) 2007 17 4 1 0 = vR41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR41_96 : Nat :=
  sevenBlock! R 2007 17 4 1 96 8 vR41_104

private theorem pR41_96 :
    Dense.pack ((R.drop 96).take 8) 2007 17 4 1 vR41_104 = vR41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_96 : Dense.pack (R.drop 96) 2007 17 4 1 0 = vR41_96 :=
  Dense.suffix (start := 96) (count := 8) qR41_104 pR41_96

private noncomputable def vR41_88 : Nat :=
  sevenBlock! R 2007 17 4 1 88 8 vR41_96

private theorem pR41_88 :
    Dense.pack ((R.drop 88).take 8) 2007 17 4 1 vR41_96 = vR41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_88 : Dense.pack (R.drop 88) 2007 17 4 1 0 = vR41_88 :=
  Dense.suffix (start := 88) (count := 8) qR41_96 pR41_88

private noncomputable def vR41_80 : Nat :=
  sevenBlock! R 2007 17 4 1 80 8 vR41_88

private theorem pR41_80 :
    Dense.pack ((R.drop 80).take 8) 2007 17 4 1 vR41_88 = vR41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_80 : Dense.pack (R.drop 80) 2007 17 4 1 0 = vR41_80 :=
  Dense.suffix (start := 80) (count := 8) qR41_88 pR41_80

private noncomputable def vR41_72 : Nat :=
  sevenBlock! R 2007 17 4 1 72 8 vR41_80

private theorem pR41_72 :
    Dense.pack ((R.drop 72).take 8) 2007 17 4 1 vR41_80 = vR41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_72 : Dense.pack (R.drop 72) 2007 17 4 1 0 = vR41_72 :=
  Dense.suffix (start := 72) (count := 8) qR41_80 pR41_72

private noncomputable def vR41_64 : Nat :=
  sevenBlock! R 2007 17 4 1 64 8 vR41_72

private theorem pR41_64 :
    Dense.pack ((R.drop 64).take 8) 2007 17 4 1 vR41_72 = vR41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_64 : Dense.pack (R.drop 64) 2007 17 4 1 0 = vR41_64 :=
  Dense.suffix (start := 64) (count := 8) qR41_72 pR41_64

private noncomputable def vR41_56 : Nat :=
  sevenBlock! R 2007 17 4 1 56 8 vR41_64

private theorem pR41_56 :
    Dense.pack ((R.drop 56).take 8) 2007 17 4 1 vR41_64 = vR41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_56 : Dense.pack (R.drop 56) 2007 17 4 1 0 = vR41_56 :=
  Dense.suffix (start := 56) (count := 8) qR41_64 pR41_56

private noncomputable def vR41_48 : Nat :=
  sevenBlock! R 2007 17 4 1 48 8 vR41_56

private theorem pR41_48 :
    Dense.pack ((R.drop 48).take 8) 2007 17 4 1 vR41_56 = vR41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_48 : Dense.pack (R.drop 48) 2007 17 4 1 0 = vR41_48 :=
  Dense.suffix (start := 48) (count := 8) qR41_56 pR41_48

private noncomputable def vR41_40 : Nat :=
  sevenBlock! R 2007 17 4 1 40 8 vR41_48

private theorem pR41_40 :
    Dense.pack ((R.drop 40).take 8) 2007 17 4 1 vR41_48 = vR41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_40 : Dense.pack (R.drop 40) 2007 17 4 1 0 = vR41_40 :=
  Dense.suffix (start := 40) (count := 8) qR41_48 pR41_40

private noncomputable def vR41_32 : Nat :=
  sevenBlock! R 2007 17 4 1 32 8 vR41_40

private theorem pR41_32 :
    Dense.pack ((R.drop 32).take 8) 2007 17 4 1 vR41_40 = vR41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_32 : Dense.pack (R.drop 32) 2007 17 4 1 0 = vR41_32 :=
  Dense.suffix (start := 32) (count := 8) qR41_40 pR41_32

private noncomputable def vR41_24 : Nat :=
  sevenBlock! R 2007 17 4 1 24 8 vR41_32

private theorem pR41_24 :
    Dense.pack ((R.drop 24).take 8) 2007 17 4 1 vR41_32 = vR41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_24 : Dense.pack (R.drop 24) 2007 17 4 1 0 = vR41_24 :=
  Dense.suffix (start := 24) (count := 8) qR41_32 pR41_24

private noncomputable def vR41_16 : Nat :=
  sevenBlock! R 2007 17 4 1 16 8 vR41_24

private theorem pR41_16 :
    Dense.pack ((R.drop 16).take 8) 2007 17 4 1 vR41_24 = vR41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_16 : Dense.pack (R.drop 16) 2007 17 4 1 0 = vR41_16 :=
  Dense.suffix (start := 16) (count := 8) qR41_24 pR41_16

private noncomputable def vR41_8 : Nat :=
  sevenBlock! R 2007 17 4 1 8 8 vR41_16

private theorem pR41_8 :
    Dense.pack ((R.drop 8).take 8) 2007 17 4 1 vR41_16 = vR41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_8 : Dense.pack (R.drop 8) 2007 17 4 1 0 = vR41_8 :=
  Dense.suffix (start := 8) (count := 8) qR41_16 pR41_8

private theorem pR41_0 : Dense.pack (R.take 8) 2007 17 4 1 vR41_8 = vL41_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR41_0 : Dense.pack R 2007 17 4 1 0 = vL41_0 :=
  Dense.first (count := 8) qR41_8 pR41_0

theorem joinedA41 : Dense.widePack L 2007 17 4 1 0 = Dense.widePack R 2007 17 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL41_0.trans qR41_0.symm

private noncomputable def vL42_104 : Nat :=
  sevenBlock! L 2007 19 4 2 104 3 0

private theorem qL42_104 : Dense.pack (L.drop 104) 2007 19 4 2 0 = vL42_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL42_96 : Nat :=
  sevenBlock! L 2007 19 4 2 96 8 vL42_104

private theorem pL42_96 :
    Dense.pack ((L.drop 96).take 8) 2007 19 4 2 vL42_104 = vL42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_96 : Dense.pack (L.drop 96) 2007 19 4 2 0 = vL42_96 :=
  Dense.suffix (start := 96) (count := 8) qL42_104 pL42_96

private noncomputable def vL42_88 : Nat :=
  sevenBlock! L 2007 19 4 2 88 8 vL42_96

private theorem pL42_88 :
    Dense.pack ((L.drop 88).take 8) 2007 19 4 2 vL42_96 = vL42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_88 : Dense.pack (L.drop 88) 2007 19 4 2 0 = vL42_88 :=
  Dense.suffix (start := 88) (count := 8) qL42_96 pL42_88

private noncomputable def vL42_80 : Nat :=
  sevenBlock! L 2007 19 4 2 80 8 vL42_88

private theorem pL42_80 :
    Dense.pack ((L.drop 80).take 8) 2007 19 4 2 vL42_88 = vL42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_80 : Dense.pack (L.drop 80) 2007 19 4 2 0 = vL42_80 :=
  Dense.suffix (start := 80) (count := 8) qL42_88 pL42_80

private noncomputable def vL42_72 : Nat :=
  sevenBlock! L 2007 19 4 2 72 8 vL42_80

private theorem pL42_72 :
    Dense.pack ((L.drop 72).take 8) 2007 19 4 2 vL42_80 = vL42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_72 : Dense.pack (L.drop 72) 2007 19 4 2 0 = vL42_72 :=
  Dense.suffix (start := 72) (count := 8) qL42_80 pL42_72

private noncomputable def vL42_64 : Nat :=
  sevenBlock! L 2007 19 4 2 64 8 vL42_72

private theorem pL42_64 :
    Dense.pack ((L.drop 64).take 8) 2007 19 4 2 vL42_72 = vL42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_64 : Dense.pack (L.drop 64) 2007 19 4 2 0 = vL42_64 :=
  Dense.suffix (start := 64) (count := 8) qL42_72 pL42_64

private noncomputable def vL42_56 : Nat :=
  sevenBlock! L 2007 19 4 2 56 8 vL42_64

private theorem pL42_56 :
    Dense.pack ((L.drop 56).take 8) 2007 19 4 2 vL42_64 = vL42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_56 : Dense.pack (L.drop 56) 2007 19 4 2 0 = vL42_56 :=
  Dense.suffix (start := 56) (count := 8) qL42_64 pL42_56

private noncomputable def vL42_48 : Nat :=
  sevenBlock! L 2007 19 4 2 48 8 vL42_56

private theorem pL42_48 :
    Dense.pack ((L.drop 48).take 8) 2007 19 4 2 vL42_56 = vL42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_48 : Dense.pack (L.drop 48) 2007 19 4 2 0 = vL42_48 :=
  Dense.suffix (start := 48) (count := 8) qL42_56 pL42_48

private noncomputable def vL42_40 : Nat :=
  sevenBlock! L 2007 19 4 2 40 8 vL42_48

private theorem pL42_40 :
    Dense.pack ((L.drop 40).take 8) 2007 19 4 2 vL42_48 = vL42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_40 : Dense.pack (L.drop 40) 2007 19 4 2 0 = vL42_40 :=
  Dense.suffix (start := 40) (count := 8) qL42_48 pL42_40

private noncomputable def vL42_32 : Nat :=
  sevenBlock! L 2007 19 4 2 32 8 vL42_40

private theorem pL42_32 :
    Dense.pack ((L.drop 32).take 8) 2007 19 4 2 vL42_40 = vL42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_32 : Dense.pack (L.drop 32) 2007 19 4 2 0 = vL42_32 :=
  Dense.suffix (start := 32) (count := 8) qL42_40 pL42_32

private noncomputable def vL42_24 : Nat :=
  sevenBlock! L 2007 19 4 2 24 8 vL42_32

private theorem pL42_24 :
    Dense.pack ((L.drop 24).take 8) 2007 19 4 2 vL42_32 = vL42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_24 : Dense.pack (L.drop 24) 2007 19 4 2 0 = vL42_24 :=
  Dense.suffix (start := 24) (count := 8) qL42_32 pL42_24

private noncomputable def vL42_16 : Nat :=
  sevenBlock! L 2007 19 4 2 16 8 vL42_24

private theorem pL42_16 :
    Dense.pack ((L.drop 16).take 8) 2007 19 4 2 vL42_24 = vL42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_16 : Dense.pack (L.drop 16) 2007 19 4 2 0 = vL42_16 :=
  Dense.suffix (start := 16) (count := 8) qL42_24 pL42_16

private noncomputable def vL42_8 : Nat :=
  sevenBlock! L 2007 19 4 2 8 8 vL42_16

private theorem pL42_8 :
    Dense.pack ((L.drop 8).take 8) 2007 19 4 2 vL42_16 = vL42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_8 : Dense.pack (L.drop 8) 2007 19 4 2 0 = vL42_8 :=
  Dense.suffix (start := 8) (count := 8) qL42_16 pL42_8

private noncomputable def vL42_0 : Nat :=
  sevenBlock! L 2007 19 4 2 0 8 vL42_8

private theorem pL42_0 : Dense.pack (L.take 8) 2007 19 4 2 vL42_8 = vL42_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL42_0 : Dense.pack L 2007 19 4 2 0 = vL42_0 :=
  Dense.first (count := 8) qL42_8 pL42_0

private noncomputable def vR42_104 : Nat :=
  sevenBlock! R 2007 19 4 2 104 3 0

private theorem qR42_104 : Dense.pack (R.drop 104) 2007 19 4 2 0 = vR42_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR42_96 : Nat :=
  sevenBlock! R 2007 19 4 2 96 8 vR42_104

private theorem pR42_96 :
    Dense.pack ((R.drop 96).take 8) 2007 19 4 2 vR42_104 = vR42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_96 : Dense.pack (R.drop 96) 2007 19 4 2 0 = vR42_96 :=
  Dense.suffix (start := 96) (count := 8) qR42_104 pR42_96

private noncomputable def vR42_88 : Nat :=
  sevenBlock! R 2007 19 4 2 88 8 vR42_96

private theorem pR42_88 :
    Dense.pack ((R.drop 88).take 8) 2007 19 4 2 vR42_96 = vR42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_88 : Dense.pack (R.drop 88) 2007 19 4 2 0 = vR42_88 :=
  Dense.suffix (start := 88) (count := 8) qR42_96 pR42_88

private noncomputable def vR42_80 : Nat :=
  sevenBlock! R 2007 19 4 2 80 8 vR42_88

private theorem pR42_80 :
    Dense.pack ((R.drop 80).take 8) 2007 19 4 2 vR42_88 = vR42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_80 : Dense.pack (R.drop 80) 2007 19 4 2 0 = vR42_80 :=
  Dense.suffix (start := 80) (count := 8) qR42_88 pR42_80

private noncomputable def vR42_72 : Nat :=
  sevenBlock! R 2007 19 4 2 72 8 vR42_80

private theorem pR42_72 :
    Dense.pack ((R.drop 72).take 8) 2007 19 4 2 vR42_80 = vR42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_72 : Dense.pack (R.drop 72) 2007 19 4 2 0 = vR42_72 :=
  Dense.suffix (start := 72) (count := 8) qR42_80 pR42_72

private noncomputable def vR42_64 : Nat :=
  sevenBlock! R 2007 19 4 2 64 8 vR42_72

private theorem pR42_64 :
    Dense.pack ((R.drop 64).take 8) 2007 19 4 2 vR42_72 = vR42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_64 : Dense.pack (R.drop 64) 2007 19 4 2 0 = vR42_64 :=
  Dense.suffix (start := 64) (count := 8) qR42_72 pR42_64

private noncomputable def vR42_56 : Nat :=
  sevenBlock! R 2007 19 4 2 56 8 vR42_64

private theorem pR42_56 :
    Dense.pack ((R.drop 56).take 8) 2007 19 4 2 vR42_64 = vR42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_56 : Dense.pack (R.drop 56) 2007 19 4 2 0 = vR42_56 :=
  Dense.suffix (start := 56) (count := 8) qR42_64 pR42_56

private noncomputable def vR42_48 : Nat :=
  sevenBlock! R 2007 19 4 2 48 8 vR42_56

private theorem pR42_48 :
    Dense.pack ((R.drop 48).take 8) 2007 19 4 2 vR42_56 = vR42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_48 : Dense.pack (R.drop 48) 2007 19 4 2 0 = vR42_48 :=
  Dense.suffix (start := 48) (count := 8) qR42_56 pR42_48

private noncomputable def vR42_40 : Nat :=
  sevenBlock! R 2007 19 4 2 40 8 vR42_48

private theorem pR42_40 :
    Dense.pack ((R.drop 40).take 8) 2007 19 4 2 vR42_48 = vR42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_40 : Dense.pack (R.drop 40) 2007 19 4 2 0 = vR42_40 :=
  Dense.suffix (start := 40) (count := 8) qR42_48 pR42_40

private noncomputable def vR42_32 : Nat :=
  sevenBlock! R 2007 19 4 2 32 8 vR42_40

private theorem pR42_32 :
    Dense.pack ((R.drop 32).take 8) 2007 19 4 2 vR42_40 = vR42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_32 : Dense.pack (R.drop 32) 2007 19 4 2 0 = vR42_32 :=
  Dense.suffix (start := 32) (count := 8) qR42_40 pR42_32

private noncomputable def vR42_24 : Nat :=
  sevenBlock! R 2007 19 4 2 24 8 vR42_32

private theorem pR42_24 :
    Dense.pack ((R.drop 24).take 8) 2007 19 4 2 vR42_32 = vR42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_24 : Dense.pack (R.drop 24) 2007 19 4 2 0 = vR42_24 :=
  Dense.suffix (start := 24) (count := 8) qR42_32 pR42_24

private noncomputable def vR42_16 : Nat :=
  sevenBlock! R 2007 19 4 2 16 8 vR42_24

private theorem pR42_16 :
    Dense.pack ((R.drop 16).take 8) 2007 19 4 2 vR42_24 = vR42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_16 : Dense.pack (R.drop 16) 2007 19 4 2 0 = vR42_16 :=
  Dense.suffix (start := 16) (count := 8) qR42_24 pR42_16

private noncomputable def vR42_8 : Nat :=
  sevenBlock! R 2007 19 4 2 8 8 vR42_16

private theorem pR42_8 :
    Dense.pack ((R.drop 8).take 8) 2007 19 4 2 vR42_16 = vR42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_8 : Dense.pack (R.drop 8) 2007 19 4 2 0 = vR42_8 :=
  Dense.suffix (start := 8) (count := 8) qR42_16 pR42_8

private theorem pR42_0 : Dense.pack (R.take 8) 2007 19 4 2 vR42_8 = vL42_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR42_0 : Dense.pack R 2007 19 4 2 0 = vL42_0 :=
  Dense.first (count := 8) qR42_8 pR42_0

theorem joinedA42 : Dense.widePack L 2007 19 4 2 0 = Dense.widePack R 2007 19 4 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL42_0.trans qR42_0.symm

private noncomputable def vL43_104 : Nat :=
  sevenBlock! L 2007 26 4 3 104 3 0

private theorem qL43_104 : Dense.pack (L.drop 104) 2007 26 4 3 0 = vL43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL43_96 : Nat :=
  sevenBlock! L 2007 26 4 3 96 8 vL43_104

private theorem pL43_96 :
    Dense.pack ((L.drop 96).take 8) 2007 26 4 3 vL43_104 = vL43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_96 : Dense.pack (L.drop 96) 2007 26 4 3 0 = vL43_96 :=
  Dense.suffix (start := 96) (count := 8) qL43_104 pL43_96

private noncomputable def vL43_88 : Nat :=
  sevenBlock! L 2007 26 4 3 88 8 vL43_96

private theorem pL43_88 :
    Dense.pack ((L.drop 88).take 8) 2007 26 4 3 vL43_96 = vL43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_88 : Dense.pack (L.drop 88) 2007 26 4 3 0 = vL43_88 :=
  Dense.suffix (start := 88) (count := 8) qL43_96 pL43_88

private noncomputable def vL43_80 : Nat :=
  sevenBlock! L 2007 26 4 3 80 8 vL43_88

private theorem pL43_80 :
    Dense.pack ((L.drop 80).take 8) 2007 26 4 3 vL43_88 = vL43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_80 : Dense.pack (L.drop 80) 2007 26 4 3 0 = vL43_80 :=
  Dense.suffix (start := 80) (count := 8) qL43_88 pL43_80

private noncomputable def vL43_72 : Nat :=
  sevenBlock! L 2007 26 4 3 72 8 vL43_80

private theorem pL43_72 :
    Dense.pack ((L.drop 72).take 8) 2007 26 4 3 vL43_80 = vL43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_72 : Dense.pack (L.drop 72) 2007 26 4 3 0 = vL43_72 :=
  Dense.suffix (start := 72) (count := 8) qL43_80 pL43_72

private noncomputable def vL43_64 : Nat :=
  sevenBlock! L 2007 26 4 3 64 8 vL43_72

private theorem pL43_64 :
    Dense.pack ((L.drop 64).take 8) 2007 26 4 3 vL43_72 = vL43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_64 : Dense.pack (L.drop 64) 2007 26 4 3 0 = vL43_64 :=
  Dense.suffix (start := 64) (count := 8) qL43_72 pL43_64

private noncomputable def vL43_56 : Nat :=
  sevenBlock! L 2007 26 4 3 56 8 vL43_64

private theorem pL43_56 :
    Dense.pack ((L.drop 56).take 8) 2007 26 4 3 vL43_64 = vL43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_56 : Dense.pack (L.drop 56) 2007 26 4 3 0 = vL43_56 :=
  Dense.suffix (start := 56) (count := 8) qL43_64 pL43_56

private noncomputable def vL43_48 : Nat :=
  sevenBlock! L 2007 26 4 3 48 8 vL43_56

private theorem pL43_48 :
    Dense.pack ((L.drop 48).take 8) 2007 26 4 3 vL43_56 = vL43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_48 : Dense.pack (L.drop 48) 2007 26 4 3 0 = vL43_48 :=
  Dense.suffix (start := 48) (count := 8) qL43_56 pL43_48

private noncomputable def vL43_40 : Nat :=
  sevenBlock! L 2007 26 4 3 40 8 vL43_48

private theorem pL43_40 :
    Dense.pack ((L.drop 40).take 8) 2007 26 4 3 vL43_48 = vL43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_40 : Dense.pack (L.drop 40) 2007 26 4 3 0 = vL43_40 :=
  Dense.suffix (start := 40) (count := 8) qL43_48 pL43_40

private noncomputable def vL43_32 : Nat :=
  sevenBlock! L 2007 26 4 3 32 8 vL43_40

private theorem pL43_32 :
    Dense.pack ((L.drop 32).take 8) 2007 26 4 3 vL43_40 = vL43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_32 : Dense.pack (L.drop 32) 2007 26 4 3 0 = vL43_32 :=
  Dense.suffix (start := 32) (count := 8) qL43_40 pL43_32

private noncomputable def vL43_24 : Nat :=
  sevenBlock! L 2007 26 4 3 24 8 vL43_32

private theorem pL43_24 :
    Dense.pack ((L.drop 24).take 8) 2007 26 4 3 vL43_32 = vL43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_24 : Dense.pack (L.drop 24) 2007 26 4 3 0 = vL43_24 :=
  Dense.suffix (start := 24) (count := 8) qL43_32 pL43_24

private noncomputable def vL43_16 : Nat :=
  sevenBlock! L 2007 26 4 3 16 8 vL43_24

private theorem pL43_16 :
    Dense.pack ((L.drop 16).take 8) 2007 26 4 3 vL43_24 = vL43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_16 : Dense.pack (L.drop 16) 2007 26 4 3 0 = vL43_16 :=
  Dense.suffix (start := 16) (count := 8) qL43_24 pL43_16

private noncomputable def vL43_8 : Nat :=
  sevenBlock! L 2007 26 4 3 8 8 vL43_16

private theorem pL43_8 :
    Dense.pack ((L.drop 8).take 8) 2007 26 4 3 vL43_16 = vL43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_8 : Dense.pack (L.drop 8) 2007 26 4 3 0 = vL43_8 :=
  Dense.suffix (start := 8) (count := 8) qL43_16 pL43_8

private noncomputable def vL43_0 : Nat :=
  sevenBlock! L 2007 26 4 3 0 8 vL43_8

private theorem pL43_0 : Dense.pack (L.take 8) 2007 26 4 3 vL43_8 = vL43_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL43_0 : Dense.pack L 2007 26 4 3 0 = vL43_0 :=
  Dense.first (count := 8) qL43_8 pL43_0

private noncomputable def vR43_104 : Nat :=
  sevenBlock! R 2007 26 4 3 104 3 0

private theorem qR43_104 : Dense.pack (R.drop 104) 2007 26 4 3 0 = vR43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR43_96 : Nat :=
  sevenBlock! R 2007 26 4 3 96 8 vR43_104

private theorem pR43_96 :
    Dense.pack ((R.drop 96).take 8) 2007 26 4 3 vR43_104 = vR43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_96 : Dense.pack (R.drop 96) 2007 26 4 3 0 = vR43_96 :=
  Dense.suffix (start := 96) (count := 8) qR43_104 pR43_96

private noncomputable def vR43_88 : Nat :=
  sevenBlock! R 2007 26 4 3 88 8 vR43_96

private theorem pR43_88 :
    Dense.pack ((R.drop 88).take 8) 2007 26 4 3 vR43_96 = vR43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_88 : Dense.pack (R.drop 88) 2007 26 4 3 0 = vR43_88 :=
  Dense.suffix (start := 88) (count := 8) qR43_96 pR43_88

private noncomputable def vR43_80 : Nat :=
  sevenBlock! R 2007 26 4 3 80 8 vR43_88

private theorem pR43_80 :
    Dense.pack ((R.drop 80).take 8) 2007 26 4 3 vR43_88 = vR43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_80 : Dense.pack (R.drop 80) 2007 26 4 3 0 = vR43_80 :=
  Dense.suffix (start := 80) (count := 8) qR43_88 pR43_80

private noncomputable def vR43_72 : Nat :=
  sevenBlock! R 2007 26 4 3 72 8 vR43_80

private theorem pR43_72 :
    Dense.pack ((R.drop 72).take 8) 2007 26 4 3 vR43_80 = vR43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_72 : Dense.pack (R.drop 72) 2007 26 4 3 0 = vR43_72 :=
  Dense.suffix (start := 72) (count := 8) qR43_80 pR43_72

private noncomputable def vR43_64 : Nat :=
  sevenBlock! R 2007 26 4 3 64 8 vR43_72

private theorem pR43_64 :
    Dense.pack ((R.drop 64).take 8) 2007 26 4 3 vR43_72 = vR43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_64 : Dense.pack (R.drop 64) 2007 26 4 3 0 = vR43_64 :=
  Dense.suffix (start := 64) (count := 8) qR43_72 pR43_64

private noncomputable def vR43_56 : Nat :=
  sevenBlock! R 2007 26 4 3 56 8 vR43_64

private theorem pR43_56 :
    Dense.pack ((R.drop 56).take 8) 2007 26 4 3 vR43_64 = vR43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_56 : Dense.pack (R.drop 56) 2007 26 4 3 0 = vR43_56 :=
  Dense.suffix (start := 56) (count := 8) qR43_64 pR43_56

private noncomputable def vR43_48 : Nat :=
  sevenBlock! R 2007 26 4 3 48 8 vR43_56

private theorem pR43_48 :
    Dense.pack ((R.drop 48).take 8) 2007 26 4 3 vR43_56 = vR43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_48 : Dense.pack (R.drop 48) 2007 26 4 3 0 = vR43_48 :=
  Dense.suffix (start := 48) (count := 8) qR43_56 pR43_48

private noncomputable def vR43_40 : Nat :=
  sevenBlock! R 2007 26 4 3 40 8 vR43_48

private theorem pR43_40 :
    Dense.pack ((R.drop 40).take 8) 2007 26 4 3 vR43_48 = vR43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_40 : Dense.pack (R.drop 40) 2007 26 4 3 0 = vR43_40 :=
  Dense.suffix (start := 40) (count := 8) qR43_48 pR43_40

private noncomputable def vR43_32 : Nat :=
  sevenBlock! R 2007 26 4 3 32 8 vR43_40

private theorem pR43_32 :
    Dense.pack ((R.drop 32).take 8) 2007 26 4 3 vR43_40 = vR43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_32 : Dense.pack (R.drop 32) 2007 26 4 3 0 = vR43_32 :=
  Dense.suffix (start := 32) (count := 8) qR43_40 pR43_32

private noncomputable def vR43_24 : Nat :=
  sevenBlock! R 2007 26 4 3 24 8 vR43_32

private theorem pR43_24 :
    Dense.pack ((R.drop 24).take 8) 2007 26 4 3 vR43_32 = vR43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_24 : Dense.pack (R.drop 24) 2007 26 4 3 0 = vR43_24 :=
  Dense.suffix (start := 24) (count := 8) qR43_32 pR43_24

private noncomputable def vR43_16 : Nat :=
  sevenBlock! R 2007 26 4 3 16 8 vR43_24

private theorem pR43_16 :
    Dense.pack ((R.drop 16).take 8) 2007 26 4 3 vR43_24 = vR43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_16 : Dense.pack (R.drop 16) 2007 26 4 3 0 = vR43_16 :=
  Dense.suffix (start := 16) (count := 8) qR43_24 pR43_16

private noncomputable def vR43_8 : Nat :=
  sevenBlock! R 2007 26 4 3 8 8 vR43_16

private theorem pR43_8 :
    Dense.pack ((R.drop 8).take 8) 2007 26 4 3 vR43_16 = vR43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_8 : Dense.pack (R.drop 8) 2007 26 4 3 0 = vR43_8 :=
  Dense.suffix (start := 8) (count := 8) qR43_16 pR43_8

private theorem pR43_0 : Dense.pack (R.take 8) 2007 26 4 3 vR43_8 = vL43_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR43_0 : Dense.pack R 2007 26 4 3 0 = vL43_0 :=
  Dense.first (count := 8) qR43_8 pR43_0

theorem joinedA43 : Dense.widePack L 2007 26 4 3 0 = Dense.widePack R 2007 26 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL43_0.trans qR43_0.symm

private noncomputable def vL50_104 : Nat :=
  sevenBlock! L 2007 11 5 0 104 3 0

private theorem qL50_104 : Dense.pack (L.drop 104) 2007 11 5 0 0 = vL50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL50_96 : Nat :=
  sevenBlock! L 2007 11 5 0 96 8 vL50_104

private theorem pL50_96 :
    Dense.pack ((L.drop 96).take 8) 2007 11 5 0 vL50_104 = vL50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_96 : Dense.pack (L.drop 96) 2007 11 5 0 0 = vL50_96 :=
  Dense.suffix (start := 96) (count := 8) qL50_104 pL50_96

private noncomputable def vL50_88 : Nat :=
  sevenBlock! L 2007 11 5 0 88 8 vL50_96

private theorem pL50_88 :
    Dense.pack ((L.drop 88).take 8) 2007 11 5 0 vL50_96 = vL50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_88 : Dense.pack (L.drop 88) 2007 11 5 0 0 = vL50_88 :=
  Dense.suffix (start := 88) (count := 8) qL50_96 pL50_88

private noncomputable def vL50_80 : Nat :=
  sevenBlock! L 2007 11 5 0 80 8 vL50_88

private theorem pL50_80 :
    Dense.pack ((L.drop 80).take 8) 2007 11 5 0 vL50_88 = vL50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_80 : Dense.pack (L.drop 80) 2007 11 5 0 0 = vL50_80 :=
  Dense.suffix (start := 80) (count := 8) qL50_88 pL50_80

private noncomputable def vL50_72 : Nat :=
  sevenBlock! L 2007 11 5 0 72 8 vL50_80

private theorem pL50_72 :
    Dense.pack ((L.drop 72).take 8) 2007 11 5 0 vL50_80 = vL50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_72 : Dense.pack (L.drop 72) 2007 11 5 0 0 = vL50_72 :=
  Dense.suffix (start := 72) (count := 8) qL50_80 pL50_72

private noncomputable def vL50_64 : Nat :=
  sevenBlock! L 2007 11 5 0 64 8 vL50_72

private theorem pL50_64 :
    Dense.pack ((L.drop 64).take 8) 2007 11 5 0 vL50_72 = vL50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_64 : Dense.pack (L.drop 64) 2007 11 5 0 0 = vL50_64 :=
  Dense.suffix (start := 64) (count := 8) qL50_72 pL50_64

private noncomputable def vL50_56 : Nat :=
  sevenBlock! L 2007 11 5 0 56 8 vL50_64

private theorem pL50_56 :
    Dense.pack ((L.drop 56).take 8) 2007 11 5 0 vL50_64 = vL50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_56 : Dense.pack (L.drop 56) 2007 11 5 0 0 = vL50_56 :=
  Dense.suffix (start := 56) (count := 8) qL50_64 pL50_56

private noncomputable def vL50_48 : Nat :=
  sevenBlock! L 2007 11 5 0 48 8 vL50_56

private theorem pL50_48 :
    Dense.pack ((L.drop 48).take 8) 2007 11 5 0 vL50_56 = vL50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_48 : Dense.pack (L.drop 48) 2007 11 5 0 0 = vL50_48 :=
  Dense.suffix (start := 48) (count := 8) qL50_56 pL50_48

private noncomputable def vL50_40 : Nat :=
  sevenBlock! L 2007 11 5 0 40 8 vL50_48

private theorem pL50_40 :
    Dense.pack ((L.drop 40).take 8) 2007 11 5 0 vL50_48 = vL50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_40 : Dense.pack (L.drop 40) 2007 11 5 0 0 = vL50_40 :=
  Dense.suffix (start := 40) (count := 8) qL50_48 pL50_40

private noncomputable def vL50_32 : Nat :=
  sevenBlock! L 2007 11 5 0 32 8 vL50_40

private theorem pL50_32 :
    Dense.pack ((L.drop 32).take 8) 2007 11 5 0 vL50_40 = vL50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_32 : Dense.pack (L.drop 32) 2007 11 5 0 0 = vL50_32 :=
  Dense.suffix (start := 32) (count := 8) qL50_40 pL50_32

private noncomputable def vL50_24 : Nat :=
  sevenBlock! L 2007 11 5 0 24 8 vL50_32

private theorem pL50_24 :
    Dense.pack ((L.drop 24).take 8) 2007 11 5 0 vL50_32 = vL50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_24 : Dense.pack (L.drop 24) 2007 11 5 0 0 = vL50_24 :=
  Dense.suffix (start := 24) (count := 8) qL50_32 pL50_24

private noncomputable def vL50_16 : Nat :=
  sevenBlock! L 2007 11 5 0 16 8 vL50_24

private theorem pL50_16 :
    Dense.pack ((L.drop 16).take 8) 2007 11 5 0 vL50_24 = vL50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_16 : Dense.pack (L.drop 16) 2007 11 5 0 0 = vL50_16 :=
  Dense.suffix (start := 16) (count := 8) qL50_24 pL50_16

private noncomputable def vL50_8 : Nat :=
  sevenBlock! L 2007 11 5 0 8 8 vL50_16

private theorem pL50_8 :
    Dense.pack ((L.drop 8).take 8) 2007 11 5 0 vL50_16 = vL50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_8 : Dense.pack (L.drop 8) 2007 11 5 0 0 = vL50_8 :=
  Dense.suffix (start := 8) (count := 8) qL50_16 pL50_8

private noncomputable def vL50_0 : Nat :=
  sevenBlock! L 2007 11 5 0 0 8 vL50_8

private theorem pL50_0 : Dense.pack (L.take 8) 2007 11 5 0 vL50_8 = vL50_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_0 : Dense.pack L 2007 11 5 0 0 = vL50_0 :=
  Dense.first (count := 8) qL50_8 pL50_0

private noncomputable def vR50_104 : Nat :=
  sevenBlock! R 2007 11 5 0 104 3 0

private theorem qR50_104 : Dense.pack (R.drop 104) 2007 11 5 0 0 = vR50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR50_96 : Nat :=
  sevenBlock! R 2007 11 5 0 96 8 vR50_104

private theorem pR50_96 :
    Dense.pack ((R.drop 96).take 8) 2007 11 5 0 vR50_104 = vR50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_96 : Dense.pack (R.drop 96) 2007 11 5 0 0 = vR50_96 :=
  Dense.suffix (start := 96) (count := 8) qR50_104 pR50_96

private noncomputable def vR50_88 : Nat :=
  sevenBlock! R 2007 11 5 0 88 8 vR50_96

private theorem pR50_88 :
    Dense.pack ((R.drop 88).take 8) 2007 11 5 0 vR50_96 = vR50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_88 : Dense.pack (R.drop 88) 2007 11 5 0 0 = vR50_88 :=
  Dense.suffix (start := 88) (count := 8) qR50_96 pR50_88

private noncomputable def vR50_80 : Nat :=
  sevenBlock! R 2007 11 5 0 80 8 vR50_88

private theorem pR50_80 :
    Dense.pack ((R.drop 80).take 8) 2007 11 5 0 vR50_88 = vR50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_80 : Dense.pack (R.drop 80) 2007 11 5 0 0 = vR50_80 :=
  Dense.suffix (start := 80) (count := 8) qR50_88 pR50_80

private noncomputable def vR50_72 : Nat :=
  sevenBlock! R 2007 11 5 0 72 8 vR50_80

private theorem pR50_72 :
    Dense.pack ((R.drop 72).take 8) 2007 11 5 0 vR50_80 = vR50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_72 : Dense.pack (R.drop 72) 2007 11 5 0 0 = vR50_72 :=
  Dense.suffix (start := 72) (count := 8) qR50_80 pR50_72

private noncomputable def vR50_64 : Nat :=
  sevenBlock! R 2007 11 5 0 64 8 vR50_72

private theorem pR50_64 :
    Dense.pack ((R.drop 64).take 8) 2007 11 5 0 vR50_72 = vR50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_64 : Dense.pack (R.drop 64) 2007 11 5 0 0 = vR50_64 :=
  Dense.suffix (start := 64) (count := 8) qR50_72 pR50_64

private noncomputable def vR50_56 : Nat :=
  sevenBlock! R 2007 11 5 0 56 8 vR50_64

private theorem pR50_56 :
    Dense.pack ((R.drop 56).take 8) 2007 11 5 0 vR50_64 = vR50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_56 : Dense.pack (R.drop 56) 2007 11 5 0 0 = vR50_56 :=
  Dense.suffix (start := 56) (count := 8) qR50_64 pR50_56

private noncomputable def vR50_48 : Nat :=
  sevenBlock! R 2007 11 5 0 48 8 vR50_56

private theorem pR50_48 :
    Dense.pack ((R.drop 48).take 8) 2007 11 5 0 vR50_56 = vR50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_48 : Dense.pack (R.drop 48) 2007 11 5 0 0 = vR50_48 :=
  Dense.suffix (start := 48) (count := 8) qR50_56 pR50_48

private noncomputable def vR50_40 : Nat :=
  sevenBlock! R 2007 11 5 0 40 8 vR50_48

private theorem pR50_40 :
    Dense.pack ((R.drop 40).take 8) 2007 11 5 0 vR50_48 = vR50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_40 : Dense.pack (R.drop 40) 2007 11 5 0 0 = vR50_40 :=
  Dense.suffix (start := 40) (count := 8) qR50_48 pR50_40

private noncomputable def vR50_32 : Nat :=
  sevenBlock! R 2007 11 5 0 32 8 vR50_40

private theorem pR50_32 :
    Dense.pack ((R.drop 32).take 8) 2007 11 5 0 vR50_40 = vR50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_32 : Dense.pack (R.drop 32) 2007 11 5 0 0 = vR50_32 :=
  Dense.suffix (start := 32) (count := 8) qR50_40 pR50_32

private noncomputable def vR50_24 : Nat :=
  sevenBlock! R 2007 11 5 0 24 8 vR50_32

private theorem pR50_24 :
    Dense.pack ((R.drop 24).take 8) 2007 11 5 0 vR50_32 = vR50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_24 : Dense.pack (R.drop 24) 2007 11 5 0 0 = vR50_24 :=
  Dense.suffix (start := 24) (count := 8) qR50_32 pR50_24

private noncomputable def vR50_16 : Nat :=
  sevenBlock! R 2007 11 5 0 16 8 vR50_24

private theorem pR50_16 :
    Dense.pack ((R.drop 16).take 8) 2007 11 5 0 vR50_24 = vR50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_16 : Dense.pack (R.drop 16) 2007 11 5 0 0 = vR50_16 :=
  Dense.suffix (start := 16) (count := 8) qR50_24 pR50_16

private noncomputable def vR50_8 : Nat :=
  sevenBlock! R 2007 11 5 0 8 8 vR50_16

private theorem pR50_8 :
    Dense.pack ((R.drop 8).take 8) 2007 11 5 0 vR50_16 = vR50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_8 : Dense.pack (R.drop 8) 2007 11 5 0 0 = vR50_8 :=
  Dense.suffix (start := 8) (count := 8) qR50_16 pR50_8

private theorem pR50_0 : Dense.pack (R.take 8) 2007 11 5 0 vR50_8 = vL50_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_0 : Dense.pack R 2007 11 5 0 0 = vL50_0 :=
  Dense.first (count := 8) qR50_8 pR50_0

theorem joinedA50 : Dense.widePack L 2007 11 5 0 0 = Dense.widePack R 2007 11 5 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL50_0.trans qR50_0.symm

private noncomputable def vL51_104 : Nat :=
  sevenBlock! L 2007 12 5 1 104 3 0

private theorem qL51_104 : Dense.pack (L.drop 104) 2007 12 5 1 0 = vL51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL51_96 : Nat :=
  sevenBlock! L 2007 12 5 1 96 8 vL51_104

private theorem pL51_96 :
    Dense.pack ((L.drop 96).take 8) 2007 12 5 1 vL51_104 = vL51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_96 : Dense.pack (L.drop 96) 2007 12 5 1 0 = vL51_96 :=
  Dense.suffix (start := 96) (count := 8) qL51_104 pL51_96

private noncomputable def vL51_88 : Nat :=
  sevenBlock! L 2007 12 5 1 88 8 vL51_96

private theorem pL51_88 :
    Dense.pack ((L.drop 88).take 8) 2007 12 5 1 vL51_96 = vL51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_88 : Dense.pack (L.drop 88) 2007 12 5 1 0 = vL51_88 :=
  Dense.suffix (start := 88) (count := 8) qL51_96 pL51_88

private noncomputable def vL51_80 : Nat :=
  sevenBlock! L 2007 12 5 1 80 8 vL51_88

private theorem pL51_80 :
    Dense.pack ((L.drop 80).take 8) 2007 12 5 1 vL51_88 = vL51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_80 : Dense.pack (L.drop 80) 2007 12 5 1 0 = vL51_80 :=
  Dense.suffix (start := 80) (count := 8) qL51_88 pL51_80

private noncomputable def vL51_72 : Nat :=
  sevenBlock! L 2007 12 5 1 72 8 vL51_80

private theorem pL51_72 :
    Dense.pack ((L.drop 72).take 8) 2007 12 5 1 vL51_80 = vL51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_72 : Dense.pack (L.drop 72) 2007 12 5 1 0 = vL51_72 :=
  Dense.suffix (start := 72) (count := 8) qL51_80 pL51_72

private noncomputable def vL51_64 : Nat :=
  sevenBlock! L 2007 12 5 1 64 8 vL51_72

private theorem pL51_64 :
    Dense.pack ((L.drop 64).take 8) 2007 12 5 1 vL51_72 = vL51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_64 : Dense.pack (L.drop 64) 2007 12 5 1 0 = vL51_64 :=
  Dense.suffix (start := 64) (count := 8) qL51_72 pL51_64

private noncomputable def vL51_56 : Nat :=
  sevenBlock! L 2007 12 5 1 56 8 vL51_64

private theorem pL51_56 :
    Dense.pack ((L.drop 56).take 8) 2007 12 5 1 vL51_64 = vL51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_56 : Dense.pack (L.drop 56) 2007 12 5 1 0 = vL51_56 :=
  Dense.suffix (start := 56) (count := 8) qL51_64 pL51_56

private noncomputable def vL51_48 : Nat :=
  sevenBlock! L 2007 12 5 1 48 8 vL51_56

private theorem pL51_48 :
    Dense.pack ((L.drop 48).take 8) 2007 12 5 1 vL51_56 = vL51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_48 : Dense.pack (L.drop 48) 2007 12 5 1 0 = vL51_48 :=
  Dense.suffix (start := 48) (count := 8) qL51_56 pL51_48

private noncomputable def vL51_40 : Nat :=
  sevenBlock! L 2007 12 5 1 40 8 vL51_48

private theorem pL51_40 :
    Dense.pack ((L.drop 40).take 8) 2007 12 5 1 vL51_48 = vL51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_40 : Dense.pack (L.drop 40) 2007 12 5 1 0 = vL51_40 :=
  Dense.suffix (start := 40) (count := 8) qL51_48 pL51_40

private noncomputable def vL51_32 : Nat :=
  sevenBlock! L 2007 12 5 1 32 8 vL51_40

private theorem pL51_32 :
    Dense.pack ((L.drop 32).take 8) 2007 12 5 1 vL51_40 = vL51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_32 : Dense.pack (L.drop 32) 2007 12 5 1 0 = vL51_32 :=
  Dense.suffix (start := 32) (count := 8) qL51_40 pL51_32

private noncomputable def vL51_24 : Nat :=
  sevenBlock! L 2007 12 5 1 24 8 vL51_32

private theorem pL51_24 :
    Dense.pack ((L.drop 24).take 8) 2007 12 5 1 vL51_32 = vL51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_24 : Dense.pack (L.drop 24) 2007 12 5 1 0 = vL51_24 :=
  Dense.suffix (start := 24) (count := 8) qL51_32 pL51_24

private noncomputable def vL51_16 : Nat :=
  sevenBlock! L 2007 12 5 1 16 8 vL51_24

private theorem pL51_16 :
    Dense.pack ((L.drop 16).take 8) 2007 12 5 1 vL51_24 = vL51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_16 : Dense.pack (L.drop 16) 2007 12 5 1 0 = vL51_16 :=
  Dense.suffix (start := 16) (count := 8) qL51_24 pL51_16

private noncomputable def vL51_8 : Nat :=
  sevenBlock! L 2007 12 5 1 8 8 vL51_16

private theorem pL51_8 :
    Dense.pack ((L.drop 8).take 8) 2007 12 5 1 vL51_16 = vL51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_8 : Dense.pack (L.drop 8) 2007 12 5 1 0 = vL51_8 :=
  Dense.suffix (start := 8) (count := 8) qL51_16 pL51_8

private noncomputable def vL51_0 : Nat :=
  sevenBlock! L 2007 12 5 1 0 8 vL51_8

private theorem pL51_0 : Dense.pack (L.take 8) 2007 12 5 1 vL51_8 = vL51_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_0 : Dense.pack L 2007 12 5 1 0 = vL51_0 :=
  Dense.first (count := 8) qL51_8 pL51_0

private noncomputable def vR51_104 : Nat :=
  sevenBlock! R 2007 12 5 1 104 3 0

private theorem qR51_104 : Dense.pack (R.drop 104) 2007 12 5 1 0 = vR51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR51_96 : Nat :=
  sevenBlock! R 2007 12 5 1 96 8 vR51_104

private theorem pR51_96 :
    Dense.pack ((R.drop 96).take 8) 2007 12 5 1 vR51_104 = vR51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_96 : Dense.pack (R.drop 96) 2007 12 5 1 0 = vR51_96 :=
  Dense.suffix (start := 96) (count := 8) qR51_104 pR51_96

private noncomputable def vR51_88 : Nat :=
  sevenBlock! R 2007 12 5 1 88 8 vR51_96

private theorem pR51_88 :
    Dense.pack ((R.drop 88).take 8) 2007 12 5 1 vR51_96 = vR51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_88 : Dense.pack (R.drop 88) 2007 12 5 1 0 = vR51_88 :=
  Dense.suffix (start := 88) (count := 8) qR51_96 pR51_88

private noncomputable def vR51_80 : Nat :=
  sevenBlock! R 2007 12 5 1 80 8 vR51_88

private theorem pR51_80 :
    Dense.pack ((R.drop 80).take 8) 2007 12 5 1 vR51_88 = vR51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_80 : Dense.pack (R.drop 80) 2007 12 5 1 0 = vR51_80 :=
  Dense.suffix (start := 80) (count := 8) qR51_88 pR51_80

private noncomputable def vR51_72 : Nat :=
  sevenBlock! R 2007 12 5 1 72 8 vR51_80

private theorem pR51_72 :
    Dense.pack ((R.drop 72).take 8) 2007 12 5 1 vR51_80 = vR51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_72 : Dense.pack (R.drop 72) 2007 12 5 1 0 = vR51_72 :=
  Dense.suffix (start := 72) (count := 8) qR51_80 pR51_72

private noncomputable def vR51_64 : Nat :=
  sevenBlock! R 2007 12 5 1 64 8 vR51_72

private theorem pR51_64 :
    Dense.pack ((R.drop 64).take 8) 2007 12 5 1 vR51_72 = vR51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_64 : Dense.pack (R.drop 64) 2007 12 5 1 0 = vR51_64 :=
  Dense.suffix (start := 64) (count := 8) qR51_72 pR51_64

private noncomputable def vR51_56 : Nat :=
  sevenBlock! R 2007 12 5 1 56 8 vR51_64

private theorem pR51_56 :
    Dense.pack ((R.drop 56).take 8) 2007 12 5 1 vR51_64 = vR51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_56 : Dense.pack (R.drop 56) 2007 12 5 1 0 = vR51_56 :=
  Dense.suffix (start := 56) (count := 8) qR51_64 pR51_56

private noncomputable def vR51_48 : Nat :=
  sevenBlock! R 2007 12 5 1 48 8 vR51_56

private theorem pR51_48 :
    Dense.pack ((R.drop 48).take 8) 2007 12 5 1 vR51_56 = vR51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_48 : Dense.pack (R.drop 48) 2007 12 5 1 0 = vR51_48 :=
  Dense.suffix (start := 48) (count := 8) qR51_56 pR51_48

private noncomputable def vR51_40 : Nat :=
  sevenBlock! R 2007 12 5 1 40 8 vR51_48

private theorem pR51_40 :
    Dense.pack ((R.drop 40).take 8) 2007 12 5 1 vR51_48 = vR51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_40 : Dense.pack (R.drop 40) 2007 12 5 1 0 = vR51_40 :=
  Dense.suffix (start := 40) (count := 8) qR51_48 pR51_40

private noncomputable def vR51_32 : Nat :=
  sevenBlock! R 2007 12 5 1 32 8 vR51_40

private theorem pR51_32 :
    Dense.pack ((R.drop 32).take 8) 2007 12 5 1 vR51_40 = vR51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_32 : Dense.pack (R.drop 32) 2007 12 5 1 0 = vR51_32 :=
  Dense.suffix (start := 32) (count := 8) qR51_40 pR51_32

private noncomputable def vR51_24 : Nat :=
  sevenBlock! R 2007 12 5 1 24 8 vR51_32

private theorem pR51_24 :
    Dense.pack ((R.drop 24).take 8) 2007 12 5 1 vR51_32 = vR51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_24 : Dense.pack (R.drop 24) 2007 12 5 1 0 = vR51_24 :=
  Dense.suffix (start := 24) (count := 8) qR51_32 pR51_24

private noncomputable def vR51_16 : Nat :=
  sevenBlock! R 2007 12 5 1 16 8 vR51_24

private theorem pR51_16 :
    Dense.pack ((R.drop 16).take 8) 2007 12 5 1 vR51_24 = vR51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_16 : Dense.pack (R.drop 16) 2007 12 5 1 0 = vR51_16 :=
  Dense.suffix (start := 16) (count := 8) qR51_24 pR51_16

private noncomputable def vR51_8 : Nat :=
  sevenBlock! R 2007 12 5 1 8 8 vR51_16

private theorem pR51_8 :
    Dense.pack ((R.drop 8).take 8) 2007 12 5 1 vR51_16 = vR51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_8 : Dense.pack (R.drop 8) 2007 12 5 1 0 = vR51_8 :=
  Dense.suffix (start := 8) (count := 8) qR51_16 pR51_8

private theorem pR51_0 : Dense.pack (R.take 8) 2007 12 5 1 vR51_8 = vL51_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_0 : Dense.pack R 2007 12 5 1 0 = vL51_0 :=
  Dense.first (count := 8) qR51_8 pR51_0

theorem joinedA51 : Dense.widePack L 2007 12 5 1 0 = Dense.widePack R 2007 12 5 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL51_0.trans qR51_0.symm

private noncomputable def vL52_104 : Nat :=
  sevenBlock! L 2007 15 5 2 104 3 0

private theorem qL52_104 : Dense.pack (L.drop 104) 2007 15 5 2 0 = vL52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL52_96 : Nat :=
  sevenBlock! L 2007 15 5 2 96 8 vL52_104

private theorem pL52_96 :
    Dense.pack ((L.drop 96).take 8) 2007 15 5 2 vL52_104 = vL52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_96 : Dense.pack (L.drop 96) 2007 15 5 2 0 = vL52_96 :=
  Dense.suffix (start := 96) (count := 8) qL52_104 pL52_96

private noncomputable def vL52_88 : Nat :=
  sevenBlock! L 2007 15 5 2 88 8 vL52_96

private theorem pL52_88 :
    Dense.pack ((L.drop 88).take 8) 2007 15 5 2 vL52_96 = vL52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_88 : Dense.pack (L.drop 88) 2007 15 5 2 0 = vL52_88 :=
  Dense.suffix (start := 88) (count := 8) qL52_96 pL52_88

private noncomputable def vL52_80 : Nat :=
  sevenBlock! L 2007 15 5 2 80 8 vL52_88

private theorem pL52_80 :
    Dense.pack ((L.drop 80).take 8) 2007 15 5 2 vL52_88 = vL52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_80 : Dense.pack (L.drop 80) 2007 15 5 2 0 = vL52_80 :=
  Dense.suffix (start := 80) (count := 8) qL52_88 pL52_80

private noncomputable def vL52_72 : Nat :=
  sevenBlock! L 2007 15 5 2 72 8 vL52_80

private theorem pL52_72 :
    Dense.pack ((L.drop 72).take 8) 2007 15 5 2 vL52_80 = vL52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_72 : Dense.pack (L.drop 72) 2007 15 5 2 0 = vL52_72 :=
  Dense.suffix (start := 72) (count := 8) qL52_80 pL52_72

private noncomputable def vL52_64 : Nat :=
  sevenBlock! L 2007 15 5 2 64 8 vL52_72

private theorem pL52_64 :
    Dense.pack ((L.drop 64).take 8) 2007 15 5 2 vL52_72 = vL52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_64 : Dense.pack (L.drop 64) 2007 15 5 2 0 = vL52_64 :=
  Dense.suffix (start := 64) (count := 8) qL52_72 pL52_64

private noncomputable def vL52_56 : Nat :=
  sevenBlock! L 2007 15 5 2 56 8 vL52_64

private theorem pL52_56 :
    Dense.pack ((L.drop 56).take 8) 2007 15 5 2 vL52_64 = vL52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_56 : Dense.pack (L.drop 56) 2007 15 5 2 0 = vL52_56 :=
  Dense.suffix (start := 56) (count := 8) qL52_64 pL52_56

private noncomputable def vL52_48 : Nat :=
  sevenBlock! L 2007 15 5 2 48 8 vL52_56

private theorem pL52_48 :
    Dense.pack ((L.drop 48).take 8) 2007 15 5 2 vL52_56 = vL52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_48 : Dense.pack (L.drop 48) 2007 15 5 2 0 = vL52_48 :=
  Dense.suffix (start := 48) (count := 8) qL52_56 pL52_48

private noncomputable def vL52_40 : Nat :=
  sevenBlock! L 2007 15 5 2 40 8 vL52_48

private theorem pL52_40 :
    Dense.pack ((L.drop 40).take 8) 2007 15 5 2 vL52_48 = vL52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_40 : Dense.pack (L.drop 40) 2007 15 5 2 0 = vL52_40 :=
  Dense.suffix (start := 40) (count := 8) qL52_48 pL52_40

private noncomputable def vL52_32 : Nat :=
  sevenBlock! L 2007 15 5 2 32 8 vL52_40

private theorem pL52_32 :
    Dense.pack ((L.drop 32).take 8) 2007 15 5 2 vL52_40 = vL52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_32 : Dense.pack (L.drop 32) 2007 15 5 2 0 = vL52_32 :=
  Dense.suffix (start := 32) (count := 8) qL52_40 pL52_32

private noncomputable def vL52_24 : Nat :=
  sevenBlock! L 2007 15 5 2 24 8 vL52_32

private theorem pL52_24 :
    Dense.pack ((L.drop 24).take 8) 2007 15 5 2 vL52_32 = vL52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_24 : Dense.pack (L.drop 24) 2007 15 5 2 0 = vL52_24 :=
  Dense.suffix (start := 24) (count := 8) qL52_32 pL52_24

private noncomputable def vL52_16 : Nat :=
  sevenBlock! L 2007 15 5 2 16 8 vL52_24

private theorem pL52_16 :
    Dense.pack ((L.drop 16).take 8) 2007 15 5 2 vL52_24 = vL52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_16 : Dense.pack (L.drop 16) 2007 15 5 2 0 = vL52_16 :=
  Dense.suffix (start := 16) (count := 8) qL52_24 pL52_16

private noncomputable def vL52_8 : Nat :=
  sevenBlock! L 2007 15 5 2 8 8 vL52_16

private theorem pL52_8 :
    Dense.pack ((L.drop 8).take 8) 2007 15 5 2 vL52_16 = vL52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_8 : Dense.pack (L.drop 8) 2007 15 5 2 0 = vL52_8 :=
  Dense.suffix (start := 8) (count := 8) qL52_16 pL52_8

private noncomputable def vL52_0 : Nat :=
  sevenBlock! L 2007 15 5 2 0 8 vL52_8

private theorem pL52_0 : Dense.pack (L.take 8) 2007 15 5 2 vL52_8 = vL52_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_0 : Dense.pack L 2007 15 5 2 0 = vL52_0 :=
  Dense.first (count := 8) qL52_8 pL52_0

private noncomputable def vR52_104 : Nat :=
  sevenBlock! R 2007 15 5 2 104 3 0

private theorem qR52_104 : Dense.pack (R.drop 104) 2007 15 5 2 0 = vR52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR52_96 : Nat :=
  sevenBlock! R 2007 15 5 2 96 8 vR52_104

private theorem pR52_96 :
    Dense.pack ((R.drop 96).take 8) 2007 15 5 2 vR52_104 = vR52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_96 : Dense.pack (R.drop 96) 2007 15 5 2 0 = vR52_96 :=
  Dense.suffix (start := 96) (count := 8) qR52_104 pR52_96

private noncomputable def vR52_88 : Nat :=
  sevenBlock! R 2007 15 5 2 88 8 vR52_96

private theorem pR52_88 :
    Dense.pack ((R.drop 88).take 8) 2007 15 5 2 vR52_96 = vR52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_88 : Dense.pack (R.drop 88) 2007 15 5 2 0 = vR52_88 :=
  Dense.suffix (start := 88) (count := 8) qR52_96 pR52_88

private noncomputable def vR52_80 : Nat :=
  sevenBlock! R 2007 15 5 2 80 8 vR52_88

private theorem pR52_80 :
    Dense.pack ((R.drop 80).take 8) 2007 15 5 2 vR52_88 = vR52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_80 : Dense.pack (R.drop 80) 2007 15 5 2 0 = vR52_80 :=
  Dense.suffix (start := 80) (count := 8) qR52_88 pR52_80

private noncomputable def vR52_72 : Nat :=
  sevenBlock! R 2007 15 5 2 72 8 vR52_80

private theorem pR52_72 :
    Dense.pack ((R.drop 72).take 8) 2007 15 5 2 vR52_80 = vR52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_72 : Dense.pack (R.drop 72) 2007 15 5 2 0 = vR52_72 :=
  Dense.suffix (start := 72) (count := 8) qR52_80 pR52_72

private noncomputable def vR52_64 : Nat :=
  sevenBlock! R 2007 15 5 2 64 8 vR52_72

private theorem pR52_64 :
    Dense.pack ((R.drop 64).take 8) 2007 15 5 2 vR52_72 = vR52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_64 : Dense.pack (R.drop 64) 2007 15 5 2 0 = vR52_64 :=
  Dense.suffix (start := 64) (count := 8) qR52_72 pR52_64

private noncomputable def vR52_56 : Nat :=
  sevenBlock! R 2007 15 5 2 56 8 vR52_64

private theorem pR52_56 :
    Dense.pack ((R.drop 56).take 8) 2007 15 5 2 vR52_64 = vR52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_56 : Dense.pack (R.drop 56) 2007 15 5 2 0 = vR52_56 :=
  Dense.suffix (start := 56) (count := 8) qR52_64 pR52_56

private noncomputable def vR52_48 : Nat :=
  sevenBlock! R 2007 15 5 2 48 8 vR52_56

private theorem pR52_48 :
    Dense.pack ((R.drop 48).take 8) 2007 15 5 2 vR52_56 = vR52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_48 : Dense.pack (R.drop 48) 2007 15 5 2 0 = vR52_48 :=
  Dense.suffix (start := 48) (count := 8) qR52_56 pR52_48

private noncomputable def vR52_40 : Nat :=
  sevenBlock! R 2007 15 5 2 40 8 vR52_48

private theorem pR52_40 :
    Dense.pack ((R.drop 40).take 8) 2007 15 5 2 vR52_48 = vR52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_40 : Dense.pack (R.drop 40) 2007 15 5 2 0 = vR52_40 :=
  Dense.suffix (start := 40) (count := 8) qR52_48 pR52_40

private noncomputable def vR52_32 : Nat :=
  sevenBlock! R 2007 15 5 2 32 8 vR52_40

private theorem pR52_32 :
    Dense.pack ((R.drop 32).take 8) 2007 15 5 2 vR52_40 = vR52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_32 : Dense.pack (R.drop 32) 2007 15 5 2 0 = vR52_32 :=
  Dense.suffix (start := 32) (count := 8) qR52_40 pR52_32

private noncomputable def vR52_24 : Nat :=
  sevenBlock! R 2007 15 5 2 24 8 vR52_32

private theorem pR52_24 :
    Dense.pack ((R.drop 24).take 8) 2007 15 5 2 vR52_32 = vR52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_24 : Dense.pack (R.drop 24) 2007 15 5 2 0 = vR52_24 :=
  Dense.suffix (start := 24) (count := 8) qR52_32 pR52_24

private noncomputable def vR52_16 : Nat :=
  sevenBlock! R 2007 15 5 2 16 8 vR52_24

private theorem pR52_16 :
    Dense.pack ((R.drop 16).take 8) 2007 15 5 2 vR52_24 = vR52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_16 : Dense.pack (R.drop 16) 2007 15 5 2 0 = vR52_16 :=
  Dense.suffix (start := 16) (count := 8) qR52_24 pR52_16

private noncomputable def vR52_8 : Nat :=
  sevenBlock! R 2007 15 5 2 8 8 vR52_16

private theorem pR52_8 :
    Dense.pack ((R.drop 8).take 8) 2007 15 5 2 vR52_16 = vR52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_8 : Dense.pack (R.drop 8) 2007 15 5 2 0 = vR52_8 :=
  Dense.suffix (start := 8) (count := 8) qR52_16 pR52_8

private theorem pR52_0 : Dense.pack (R.take 8) 2007 15 5 2 vR52_8 = vL52_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_0 : Dense.pack R 2007 15 5 2 0 = vL52_0 :=
  Dense.first (count := 8) qR52_8 pR52_0

theorem joinedA52 : Dense.widePack L 2007 15 5 2 0 = Dense.widePack R 2007 15 5 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL52_0.trans qR52_0.symm

private noncomputable def vL60_104 : Nat :=
  sevenBlock! L 2007 6 6 0 104 3 0

private theorem qL60_104 : Dense.pack (L.drop 104) 2007 6 6 0 0 = vL60_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL60_96 : Nat :=
  sevenBlock! L 2007 6 6 0 96 8 vL60_104

private theorem pL60_96 :
    Dense.pack ((L.drop 96).take 8) 2007 6 6 0 vL60_104 = vL60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_96 : Dense.pack (L.drop 96) 2007 6 6 0 0 = vL60_96 :=
  Dense.suffix (start := 96) (count := 8) qL60_104 pL60_96

private noncomputable def vL60_88 : Nat :=
  sevenBlock! L 2007 6 6 0 88 8 vL60_96

private theorem pL60_88 :
    Dense.pack ((L.drop 88).take 8) 2007 6 6 0 vL60_96 = vL60_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_88 : Dense.pack (L.drop 88) 2007 6 6 0 0 = vL60_88 :=
  Dense.suffix (start := 88) (count := 8) qL60_96 pL60_88

private noncomputable def vL60_80 : Nat :=
  sevenBlock! L 2007 6 6 0 80 8 vL60_88

private theorem pL60_80 :
    Dense.pack ((L.drop 80).take 8) 2007 6 6 0 vL60_88 = vL60_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_80 : Dense.pack (L.drop 80) 2007 6 6 0 0 = vL60_80 :=
  Dense.suffix (start := 80) (count := 8) qL60_88 pL60_80

private noncomputable def vL60_72 : Nat :=
  sevenBlock! L 2007 6 6 0 72 8 vL60_80

private theorem pL60_72 :
    Dense.pack ((L.drop 72).take 8) 2007 6 6 0 vL60_80 = vL60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_72 : Dense.pack (L.drop 72) 2007 6 6 0 0 = vL60_72 :=
  Dense.suffix (start := 72) (count := 8) qL60_80 pL60_72

private noncomputable def vL60_64 : Nat :=
  sevenBlock! L 2007 6 6 0 64 8 vL60_72

private theorem pL60_64 :
    Dense.pack ((L.drop 64).take 8) 2007 6 6 0 vL60_72 = vL60_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_64 : Dense.pack (L.drop 64) 2007 6 6 0 0 = vL60_64 :=
  Dense.suffix (start := 64) (count := 8) qL60_72 pL60_64

private noncomputable def vL60_56 : Nat :=
  sevenBlock! L 2007 6 6 0 56 8 vL60_64

private theorem pL60_56 :
    Dense.pack ((L.drop 56).take 8) 2007 6 6 0 vL60_64 = vL60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_56 : Dense.pack (L.drop 56) 2007 6 6 0 0 = vL60_56 :=
  Dense.suffix (start := 56) (count := 8) qL60_64 pL60_56

private noncomputable def vL60_48 : Nat :=
  sevenBlock! L 2007 6 6 0 48 8 vL60_56

private theorem pL60_48 :
    Dense.pack ((L.drop 48).take 8) 2007 6 6 0 vL60_56 = vL60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_48 : Dense.pack (L.drop 48) 2007 6 6 0 0 = vL60_48 :=
  Dense.suffix (start := 48) (count := 8) qL60_56 pL60_48

private noncomputable def vL60_40 : Nat :=
  sevenBlock! L 2007 6 6 0 40 8 vL60_48

private theorem pL60_40 :
    Dense.pack ((L.drop 40).take 8) 2007 6 6 0 vL60_48 = vL60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_40 : Dense.pack (L.drop 40) 2007 6 6 0 0 = vL60_40 :=
  Dense.suffix (start := 40) (count := 8) qL60_48 pL60_40

private noncomputable def vL60_32 : Nat :=
  sevenBlock! L 2007 6 6 0 32 8 vL60_40

private theorem pL60_32 :
    Dense.pack ((L.drop 32).take 8) 2007 6 6 0 vL60_40 = vL60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_32 : Dense.pack (L.drop 32) 2007 6 6 0 0 = vL60_32 :=
  Dense.suffix (start := 32) (count := 8) qL60_40 pL60_32

private noncomputable def vL60_24 : Nat :=
  sevenBlock! L 2007 6 6 0 24 8 vL60_32

private theorem pL60_24 :
    Dense.pack ((L.drop 24).take 8) 2007 6 6 0 vL60_32 = vL60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_24 : Dense.pack (L.drop 24) 2007 6 6 0 0 = vL60_24 :=
  Dense.suffix (start := 24) (count := 8) qL60_32 pL60_24

private noncomputable def vL60_16 : Nat :=
  sevenBlock! L 2007 6 6 0 16 8 vL60_24

private theorem pL60_16 :
    Dense.pack ((L.drop 16).take 8) 2007 6 6 0 vL60_24 = vL60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_16 : Dense.pack (L.drop 16) 2007 6 6 0 0 = vL60_16 :=
  Dense.suffix (start := 16) (count := 8) qL60_24 pL60_16

private noncomputable def vL60_8 : Nat :=
  sevenBlock! L 2007 6 6 0 8 8 vL60_16

private theorem pL60_8 :
    Dense.pack ((L.drop 8).take 8) 2007 6 6 0 vL60_16 = vL60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_8 : Dense.pack (L.drop 8) 2007 6 6 0 0 = vL60_8 :=
  Dense.suffix (start := 8) (count := 8) qL60_16 pL60_8

private noncomputable def vL60_0 : Nat :=
  sevenBlock! L 2007 6 6 0 0 8 vL60_8

private theorem pL60_0 : Dense.pack (L.take 8) 2007 6 6 0 vL60_8 = vL60_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL60_0 : Dense.pack L 2007 6 6 0 0 = vL60_0 :=
  Dense.first (count := 8) qL60_8 pL60_0

private noncomputable def vR60_104 : Nat :=
  sevenBlock! R 2007 6 6 0 104 3 0

private theorem qR60_104 : Dense.pack (R.drop 104) 2007 6 6 0 0 = vR60_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR60_96 : Nat :=
  sevenBlock! R 2007 6 6 0 96 8 vR60_104

private theorem pR60_96 :
    Dense.pack ((R.drop 96).take 8) 2007 6 6 0 vR60_104 = vR60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_96 : Dense.pack (R.drop 96) 2007 6 6 0 0 = vR60_96 :=
  Dense.suffix (start := 96) (count := 8) qR60_104 pR60_96

private noncomputable def vR60_88 : Nat :=
  sevenBlock! R 2007 6 6 0 88 8 vR60_96

private theorem pR60_88 :
    Dense.pack ((R.drop 88).take 8) 2007 6 6 0 vR60_96 = vR60_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_88 : Dense.pack (R.drop 88) 2007 6 6 0 0 = vR60_88 :=
  Dense.suffix (start := 88) (count := 8) qR60_96 pR60_88

private noncomputable def vR60_80 : Nat :=
  sevenBlock! R 2007 6 6 0 80 8 vR60_88

private theorem pR60_80 :
    Dense.pack ((R.drop 80).take 8) 2007 6 6 0 vR60_88 = vR60_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_80 : Dense.pack (R.drop 80) 2007 6 6 0 0 = vR60_80 :=
  Dense.suffix (start := 80) (count := 8) qR60_88 pR60_80

private noncomputable def vR60_72 : Nat :=
  sevenBlock! R 2007 6 6 0 72 8 vR60_80

private theorem pR60_72 :
    Dense.pack ((R.drop 72).take 8) 2007 6 6 0 vR60_80 = vR60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_72 : Dense.pack (R.drop 72) 2007 6 6 0 0 = vR60_72 :=
  Dense.suffix (start := 72) (count := 8) qR60_80 pR60_72

private noncomputable def vR60_64 : Nat :=
  sevenBlock! R 2007 6 6 0 64 8 vR60_72

private theorem pR60_64 :
    Dense.pack ((R.drop 64).take 8) 2007 6 6 0 vR60_72 = vR60_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_64 : Dense.pack (R.drop 64) 2007 6 6 0 0 = vR60_64 :=
  Dense.suffix (start := 64) (count := 8) qR60_72 pR60_64

private noncomputable def vR60_56 : Nat :=
  sevenBlock! R 2007 6 6 0 56 8 vR60_64

private theorem pR60_56 :
    Dense.pack ((R.drop 56).take 8) 2007 6 6 0 vR60_64 = vR60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_56 : Dense.pack (R.drop 56) 2007 6 6 0 0 = vR60_56 :=
  Dense.suffix (start := 56) (count := 8) qR60_64 pR60_56

private noncomputable def vR60_48 : Nat :=
  sevenBlock! R 2007 6 6 0 48 8 vR60_56

private theorem pR60_48 :
    Dense.pack ((R.drop 48).take 8) 2007 6 6 0 vR60_56 = vR60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_48 : Dense.pack (R.drop 48) 2007 6 6 0 0 = vR60_48 :=
  Dense.suffix (start := 48) (count := 8) qR60_56 pR60_48

private noncomputable def vR60_40 : Nat :=
  sevenBlock! R 2007 6 6 0 40 8 vR60_48

private theorem pR60_40 :
    Dense.pack ((R.drop 40).take 8) 2007 6 6 0 vR60_48 = vR60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_40 : Dense.pack (R.drop 40) 2007 6 6 0 0 = vR60_40 :=
  Dense.suffix (start := 40) (count := 8) qR60_48 pR60_40

private noncomputable def vR60_32 : Nat :=
  sevenBlock! R 2007 6 6 0 32 8 vR60_40

private theorem pR60_32 :
    Dense.pack ((R.drop 32).take 8) 2007 6 6 0 vR60_40 = vR60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_32 : Dense.pack (R.drop 32) 2007 6 6 0 0 = vR60_32 :=
  Dense.suffix (start := 32) (count := 8) qR60_40 pR60_32

private noncomputable def vR60_24 : Nat :=
  sevenBlock! R 2007 6 6 0 24 8 vR60_32

private theorem pR60_24 :
    Dense.pack ((R.drop 24).take 8) 2007 6 6 0 vR60_32 = vR60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_24 : Dense.pack (R.drop 24) 2007 6 6 0 0 = vR60_24 :=
  Dense.suffix (start := 24) (count := 8) qR60_32 pR60_24

private noncomputable def vR60_16 : Nat :=
  sevenBlock! R 2007 6 6 0 16 8 vR60_24

private theorem pR60_16 :
    Dense.pack ((R.drop 16).take 8) 2007 6 6 0 vR60_24 = vR60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_16 : Dense.pack (R.drop 16) 2007 6 6 0 0 = vR60_16 :=
  Dense.suffix (start := 16) (count := 8) qR60_24 pR60_16

private noncomputable def vR60_8 : Nat :=
  sevenBlock! R 2007 6 6 0 8 8 vR60_16

private theorem pR60_8 :
    Dense.pack ((R.drop 8).take 8) 2007 6 6 0 vR60_16 = vR60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_8 : Dense.pack (R.drop 8) 2007 6 6 0 0 = vR60_8 :=
  Dense.suffix (start := 8) (count := 8) qR60_16 pR60_8

private theorem pR60_0 : Dense.pack (R.take 8) 2007 6 6 0 vR60_8 = vL60_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR60_0 : Dense.pack R 2007 6 6 0 0 = vL60_0 :=
  Dense.first (count := 8) qR60_8 pR60_0

theorem joinedA60 : Dense.widePack L 2007 6 6 0 0 = Dense.widePack R 2007 6 6 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL60_0.trans qR60_0.symm

private noncomputable def vL61_104 : Nat :=
  sevenBlock! L 2007 8 6 1 104 3 0

private theorem qL61_104 : Dense.pack (L.drop 104) 2007 8 6 1 0 = vL61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL61_96 : Nat :=
  sevenBlock! L 2007 8 6 1 96 8 vL61_104

private theorem pL61_96 :
    Dense.pack ((L.drop 96).take 8) 2007 8 6 1 vL61_104 = vL61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_96 : Dense.pack (L.drop 96) 2007 8 6 1 0 = vL61_96 :=
  Dense.suffix (start := 96) (count := 8) qL61_104 pL61_96

private noncomputable def vL61_88 : Nat :=
  sevenBlock! L 2007 8 6 1 88 8 vL61_96

private theorem pL61_88 :
    Dense.pack ((L.drop 88).take 8) 2007 8 6 1 vL61_96 = vL61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_88 : Dense.pack (L.drop 88) 2007 8 6 1 0 = vL61_88 :=
  Dense.suffix (start := 88) (count := 8) qL61_96 pL61_88

private noncomputable def vL61_80 : Nat :=
  sevenBlock! L 2007 8 6 1 80 8 vL61_88

private theorem pL61_80 :
    Dense.pack ((L.drop 80).take 8) 2007 8 6 1 vL61_88 = vL61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_80 : Dense.pack (L.drop 80) 2007 8 6 1 0 = vL61_80 :=
  Dense.suffix (start := 80) (count := 8) qL61_88 pL61_80

private noncomputable def vL61_72 : Nat :=
  sevenBlock! L 2007 8 6 1 72 8 vL61_80

private theorem pL61_72 :
    Dense.pack ((L.drop 72).take 8) 2007 8 6 1 vL61_80 = vL61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_72 : Dense.pack (L.drop 72) 2007 8 6 1 0 = vL61_72 :=
  Dense.suffix (start := 72) (count := 8) qL61_80 pL61_72

private noncomputable def vL61_64 : Nat :=
  sevenBlock! L 2007 8 6 1 64 8 vL61_72

private theorem pL61_64 :
    Dense.pack ((L.drop 64).take 8) 2007 8 6 1 vL61_72 = vL61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_64 : Dense.pack (L.drop 64) 2007 8 6 1 0 = vL61_64 :=
  Dense.suffix (start := 64) (count := 8) qL61_72 pL61_64

private noncomputable def vL61_56 : Nat :=
  sevenBlock! L 2007 8 6 1 56 8 vL61_64

private theorem pL61_56 :
    Dense.pack ((L.drop 56).take 8) 2007 8 6 1 vL61_64 = vL61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_56 : Dense.pack (L.drop 56) 2007 8 6 1 0 = vL61_56 :=
  Dense.suffix (start := 56) (count := 8) qL61_64 pL61_56

private noncomputable def vL61_48 : Nat :=
  sevenBlock! L 2007 8 6 1 48 8 vL61_56

private theorem pL61_48 :
    Dense.pack ((L.drop 48).take 8) 2007 8 6 1 vL61_56 = vL61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_48 : Dense.pack (L.drop 48) 2007 8 6 1 0 = vL61_48 :=
  Dense.suffix (start := 48) (count := 8) qL61_56 pL61_48

private noncomputable def vL61_40 : Nat :=
  sevenBlock! L 2007 8 6 1 40 8 vL61_48

private theorem pL61_40 :
    Dense.pack ((L.drop 40).take 8) 2007 8 6 1 vL61_48 = vL61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_40 : Dense.pack (L.drop 40) 2007 8 6 1 0 = vL61_40 :=
  Dense.suffix (start := 40) (count := 8) qL61_48 pL61_40

private noncomputable def vL61_32 : Nat :=
  sevenBlock! L 2007 8 6 1 32 8 vL61_40

private theorem pL61_32 :
    Dense.pack ((L.drop 32).take 8) 2007 8 6 1 vL61_40 = vL61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_32 : Dense.pack (L.drop 32) 2007 8 6 1 0 = vL61_32 :=
  Dense.suffix (start := 32) (count := 8) qL61_40 pL61_32

private noncomputable def vL61_24 : Nat :=
  sevenBlock! L 2007 8 6 1 24 8 vL61_32

private theorem pL61_24 :
    Dense.pack ((L.drop 24).take 8) 2007 8 6 1 vL61_32 = vL61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_24 : Dense.pack (L.drop 24) 2007 8 6 1 0 = vL61_24 :=
  Dense.suffix (start := 24) (count := 8) qL61_32 pL61_24

private noncomputable def vL61_16 : Nat :=
  sevenBlock! L 2007 8 6 1 16 8 vL61_24

private theorem pL61_16 :
    Dense.pack ((L.drop 16).take 8) 2007 8 6 1 vL61_24 = vL61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_16 : Dense.pack (L.drop 16) 2007 8 6 1 0 = vL61_16 :=
  Dense.suffix (start := 16) (count := 8) qL61_24 pL61_16

private noncomputable def vL61_8 : Nat :=
  sevenBlock! L 2007 8 6 1 8 8 vL61_16

private theorem pL61_8 :
    Dense.pack ((L.drop 8).take 8) 2007 8 6 1 vL61_16 = vL61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_8 : Dense.pack (L.drop 8) 2007 8 6 1 0 = vL61_8 :=
  Dense.suffix (start := 8) (count := 8) qL61_16 pL61_8

private noncomputable def vL61_0 : Nat :=
  sevenBlock! L 2007 8 6 1 0 8 vL61_8

private theorem pL61_0 : Dense.pack (L.take 8) 2007 8 6 1 vL61_8 = vL61_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL61_0 : Dense.pack L 2007 8 6 1 0 = vL61_0 :=
  Dense.first (count := 8) qL61_8 pL61_0

private noncomputable def vR61_104 : Nat :=
  sevenBlock! R 2007 8 6 1 104 3 0

private theorem qR61_104 : Dense.pack (R.drop 104) 2007 8 6 1 0 = vR61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR61_96 : Nat :=
  sevenBlock! R 2007 8 6 1 96 8 vR61_104

private theorem pR61_96 :
    Dense.pack ((R.drop 96).take 8) 2007 8 6 1 vR61_104 = vR61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_96 : Dense.pack (R.drop 96) 2007 8 6 1 0 = vR61_96 :=
  Dense.suffix (start := 96) (count := 8) qR61_104 pR61_96

private noncomputable def vR61_88 : Nat :=
  sevenBlock! R 2007 8 6 1 88 8 vR61_96

private theorem pR61_88 :
    Dense.pack ((R.drop 88).take 8) 2007 8 6 1 vR61_96 = vR61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_88 : Dense.pack (R.drop 88) 2007 8 6 1 0 = vR61_88 :=
  Dense.suffix (start := 88) (count := 8) qR61_96 pR61_88

private noncomputable def vR61_80 : Nat :=
  sevenBlock! R 2007 8 6 1 80 8 vR61_88

private theorem pR61_80 :
    Dense.pack ((R.drop 80).take 8) 2007 8 6 1 vR61_88 = vR61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_80 : Dense.pack (R.drop 80) 2007 8 6 1 0 = vR61_80 :=
  Dense.suffix (start := 80) (count := 8) qR61_88 pR61_80

private noncomputable def vR61_72 : Nat :=
  sevenBlock! R 2007 8 6 1 72 8 vR61_80

private theorem pR61_72 :
    Dense.pack ((R.drop 72).take 8) 2007 8 6 1 vR61_80 = vR61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_72 : Dense.pack (R.drop 72) 2007 8 6 1 0 = vR61_72 :=
  Dense.suffix (start := 72) (count := 8) qR61_80 pR61_72

private noncomputable def vR61_64 : Nat :=
  sevenBlock! R 2007 8 6 1 64 8 vR61_72

private theorem pR61_64 :
    Dense.pack ((R.drop 64).take 8) 2007 8 6 1 vR61_72 = vR61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_64 : Dense.pack (R.drop 64) 2007 8 6 1 0 = vR61_64 :=
  Dense.suffix (start := 64) (count := 8) qR61_72 pR61_64

private noncomputable def vR61_56 : Nat :=
  sevenBlock! R 2007 8 6 1 56 8 vR61_64

private theorem pR61_56 :
    Dense.pack ((R.drop 56).take 8) 2007 8 6 1 vR61_64 = vR61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_56 : Dense.pack (R.drop 56) 2007 8 6 1 0 = vR61_56 :=
  Dense.suffix (start := 56) (count := 8) qR61_64 pR61_56

private noncomputable def vR61_48 : Nat :=
  sevenBlock! R 2007 8 6 1 48 8 vR61_56

private theorem pR61_48 :
    Dense.pack ((R.drop 48).take 8) 2007 8 6 1 vR61_56 = vR61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_48 : Dense.pack (R.drop 48) 2007 8 6 1 0 = vR61_48 :=
  Dense.suffix (start := 48) (count := 8) qR61_56 pR61_48

private noncomputable def vR61_40 : Nat :=
  sevenBlock! R 2007 8 6 1 40 8 vR61_48

private theorem pR61_40 :
    Dense.pack ((R.drop 40).take 8) 2007 8 6 1 vR61_48 = vR61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_40 : Dense.pack (R.drop 40) 2007 8 6 1 0 = vR61_40 :=
  Dense.suffix (start := 40) (count := 8) qR61_48 pR61_40

private noncomputable def vR61_32 : Nat :=
  sevenBlock! R 2007 8 6 1 32 8 vR61_40

private theorem pR61_32 :
    Dense.pack ((R.drop 32).take 8) 2007 8 6 1 vR61_40 = vR61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_32 : Dense.pack (R.drop 32) 2007 8 6 1 0 = vR61_32 :=
  Dense.suffix (start := 32) (count := 8) qR61_40 pR61_32

private noncomputable def vR61_24 : Nat :=
  sevenBlock! R 2007 8 6 1 24 8 vR61_32

private theorem pR61_24 :
    Dense.pack ((R.drop 24).take 8) 2007 8 6 1 vR61_32 = vR61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_24 : Dense.pack (R.drop 24) 2007 8 6 1 0 = vR61_24 :=
  Dense.suffix (start := 24) (count := 8) qR61_32 pR61_24

private noncomputable def vR61_16 : Nat :=
  sevenBlock! R 2007 8 6 1 16 8 vR61_24

private theorem pR61_16 :
    Dense.pack ((R.drop 16).take 8) 2007 8 6 1 vR61_24 = vR61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_16 : Dense.pack (R.drop 16) 2007 8 6 1 0 = vR61_16 :=
  Dense.suffix (start := 16) (count := 8) qR61_24 pR61_16

private noncomputable def vR61_8 : Nat :=
  sevenBlock! R 2007 8 6 1 8 8 vR61_16

private theorem pR61_8 :
    Dense.pack ((R.drop 8).take 8) 2007 8 6 1 vR61_16 = vR61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_8 : Dense.pack (R.drop 8) 2007 8 6 1 0 = vR61_8 :=
  Dense.suffix (start := 8) (count := 8) qR61_16 pR61_8

private theorem pR61_0 : Dense.pack (R.take 8) 2007 8 6 1 vR61_8 = vL61_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR61_0 : Dense.pack R 2007 8 6 1 0 = vL61_0 :=
  Dense.first (count := 8) qR61_8 pR61_0

theorem joinedA61 : Dense.widePack L 2007 8 6 1 0 = Dense.widePack R 2007 8 6 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL61_0.trans qR61_0.symm

private noncomputable def vL70_104 : Nat :=
  sevenBlock! L 2007 2 7 0 104 3 0

private theorem qL70_104 : Dense.pack (L.drop 104) 2007 2 7 0 0 = vL70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL70_96 : Nat :=
  sevenBlock! L 2007 2 7 0 96 8 vL70_104

private theorem pL70_96 :
    Dense.pack ((L.drop 96).take 8) 2007 2 7 0 vL70_104 = vL70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_96 : Dense.pack (L.drop 96) 2007 2 7 0 0 = vL70_96 :=
  Dense.suffix (start := 96) (count := 8) qL70_104 pL70_96

private noncomputable def vL70_88 : Nat :=
  sevenBlock! L 2007 2 7 0 88 8 vL70_96

private theorem pL70_88 :
    Dense.pack ((L.drop 88).take 8) 2007 2 7 0 vL70_96 = vL70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_88 : Dense.pack (L.drop 88) 2007 2 7 0 0 = vL70_88 :=
  Dense.suffix (start := 88) (count := 8) qL70_96 pL70_88

private noncomputable def vL70_80 : Nat :=
  sevenBlock! L 2007 2 7 0 80 8 vL70_88

private theorem pL70_80 :
    Dense.pack ((L.drop 80).take 8) 2007 2 7 0 vL70_88 = vL70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_80 : Dense.pack (L.drop 80) 2007 2 7 0 0 = vL70_80 :=
  Dense.suffix (start := 80) (count := 8) qL70_88 pL70_80

private noncomputable def vL70_72 : Nat :=
  sevenBlock! L 2007 2 7 0 72 8 vL70_80

private theorem pL70_72 :
    Dense.pack ((L.drop 72).take 8) 2007 2 7 0 vL70_80 = vL70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_72 : Dense.pack (L.drop 72) 2007 2 7 0 0 = vL70_72 :=
  Dense.suffix (start := 72) (count := 8) qL70_80 pL70_72

private noncomputable def vL70_64 : Nat :=
  sevenBlock! L 2007 2 7 0 64 8 vL70_72

private theorem pL70_64 :
    Dense.pack ((L.drop 64).take 8) 2007 2 7 0 vL70_72 = vL70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_64 : Dense.pack (L.drop 64) 2007 2 7 0 0 = vL70_64 :=
  Dense.suffix (start := 64) (count := 8) qL70_72 pL70_64

private noncomputable def vL70_56 : Nat :=
  sevenBlock! L 2007 2 7 0 56 8 vL70_64

private theorem pL70_56 :
    Dense.pack ((L.drop 56).take 8) 2007 2 7 0 vL70_64 = vL70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_56 : Dense.pack (L.drop 56) 2007 2 7 0 0 = vL70_56 :=
  Dense.suffix (start := 56) (count := 8) qL70_64 pL70_56

private noncomputable def vL70_48 : Nat :=
  sevenBlock! L 2007 2 7 0 48 8 vL70_56

private theorem pL70_48 :
    Dense.pack ((L.drop 48).take 8) 2007 2 7 0 vL70_56 = vL70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_48 : Dense.pack (L.drop 48) 2007 2 7 0 0 = vL70_48 :=
  Dense.suffix (start := 48) (count := 8) qL70_56 pL70_48

private noncomputable def vL70_40 : Nat :=
  sevenBlock! L 2007 2 7 0 40 8 vL70_48

private theorem pL70_40 :
    Dense.pack ((L.drop 40).take 8) 2007 2 7 0 vL70_48 = vL70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_40 : Dense.pack (L.drop 40) 2007 2 7 0 0 = vL70_40 :=
  Dense.suffix (start := 40) (count := 8) qL70_48 pL70_40

private noncomputable def vL70_32 : Nat :=
  sevenBlock! L 2007 2 7 0 32 8 vL70_40

private theorem pL70_32 :
    Dense.pack ((L.drop 32).take 8) 2007 2 7 0 vL70_40 = vL70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_32 : Dense.pack (L.drop 32) 2007 2 7 0 0 = vL70_32 :=
  Dense.suffix (start := 32) (count := 8) qL70_40 pL70_32

private noncomputable def vL70_24 : Nat :=
  sevenBlock! L 2007 2 7 0 24 8 vL70_32

private theorem pL70_24 :
    Dense.pack ((L.drop 24).take 8) 2007 2 7 0 vL70_32 = vL70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_24 : Dense.pack (L.drop 24) 2007 2 7 0 0 = vL70_24 :=
  Dense.suffix (start := 24) (count := 8) qL70_32 pL70_24

private noncomputable def vL70_16 : Nat :=
  sevenBlock! L 2007 2 7 0 16 8 vL70_24

private theorem pL70_16 :
    Dense.pack ((L.drop 16).take 8) 2007 2 7 0 vL70_24 = vL70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_16 : Dense.pack (L.drop 16) 2007 2 7 0 0 = vL70_16 :=
  Dense.suffix (start := 16) (count := 8) qL70_24 pL70_16

private noncomputable def vL70_8 : Nat :=
  sevenBlock! L 2007 2 7 0 8 8 vL70_16

private theorem pL70_8 :
    Dense.pack ((L.drop 8).take 8) 2007 2 7 0 vL70_16 = vL70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_8 : Dense.pack (L.drop 8) 2007 2 7 0 0 = vL70_8 :=
  Dense.suffix (start := 8) (count := 8) qL70_16 pL70_8

private noncomputable def vL70_0 : Nat :=
  sevenBlock! L 2007 2 7 0 0 8 vL70_8

private theorem pL70_0 : Dense.pack (L.take 8) 2007 2 7 0 vL70_8 = vL70_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL70_0 : Dense.pack L 2007 2 7 0 0 = vL70_0 :=
  Dense.first (count := 8) qL70_8 pL70_0

private noncomputable def vR70_104 : Nat :=
  sevenBlock! R 2007 2 7 0 104 3 0

private theorem qR70_104 : Dense.pack (R.drop 104) 2007 2 7 0 0 = vR70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR70_96 : Nat :=
  sevenBlock! R 2007 2 7 0 96 8 vR70_104

private theorem pR70_96 :
    Dense.pack ((R.drop 96).take 8) 2007 2 7 0 vR70_104 = vR70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_96 : Dense.pack (R.drop 96) 2007 2 7 0 0 = vR70_96 :=
  Dense.suffix (start := 96) (count := 8) qR70_104 pR70_96

private noncomputable def vR70_88 : Nat :=
  sevenBlock! R 2007 2 7 0 88 8 vR70_96

private theorem pR70_88 :
    Dense.pack ((R.drop 88).take 8) 2007 2 7 0 vR70_96 = vR70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_88 : Dense.pack (R.drop 88) 2007 2 7 0 0 = vR70_88 :=
  Dense.suffix (start := 88) (count := 8) qR70_96 pR70_88

private noncomputable def vR70_80 : Nat :=
  sevenBlock! R 2007 2 7 0 80 8 vR70_88

private theorem pR70_80 :
    Dense.pack ((R.drop 80).take 8) 2007 2 7 0 vR70_88 = vR70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_80 : Dense.pack (R.drop 80) 2007 2 7 0 0 = vR70_80 :=
  Dense.suffix (start := 80) (count := 8) qR70_88 pR70_80

private noncomputable def vR70_72 : Nat :=
  sevenBlock! R 2007 2 7 0 72 8 vR70_80

private theorem pR70_72 :
    Dense.pack ((R.drop 72).take 8) 2007 2 7 0 vR70_80 = vR70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_72 : Dense.pack (R.drop 72) 2007 2 7 0 0 = vR70_72 :=
  Dense.suffix (start := 72) (count := 8) qR70_80 pR70_72

private noncomputable def vR70_64 : Nat :=
  sevenBlock! R 2007 2 7 0 64 8 vR70_72

private theorem pR70_64 :
    Dense.pack ((R.drop 64).take 8) 2007 2 7 0 vR70_72 = vR70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_64 : Dense.pack (R.drop 64) 2007 2 7 0 0 = vR70_64 :=
  Dense.suffix (start := 64) (count := 8) qR70_72 pR70_64

private noncomputable def vR70_56 : Nat :=
  sevenBlock! R 2007 2 7 0 56 8 vR70_64

private theorem pR70_56 :
    Dense.pack ((R.drop 56).take 8) 2007 2 7 0 vR70_64 = vR70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_56 : Dense.pack (R.drop 56) 2007 2 7 0 0 = vR70_56 :=
  Dense.suffix (start := 56) (count := 8) qR70_64 pR70_56

private noncomputable def vR70_48 : Nat :=
  sevenBlock! R 2007 2 7 0 48 8 vR70_56

private theorem pR70_48 :
    Dense.pack ((R.drop 48).take 8) 2007 2 7 0 vR70_56 = vR70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_48 : Dense.pack (R.drop 48) 2007 2 7 0 0 = vR70_48 :=
  Dense.suffix (start := 48) (count := 8) qR70_56 pR70_48

private noncomputable def vR70_40 : Nat :=
  sevenBlock! R 2007 2 7 0 40 8 vR70_48

private theorem pR70_40 :
    Dense.pack ((R.drop 40).take 8) 2007 2 7 0 vR70_48 = vR70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_40 : Dense.pack (R.drop 40) 2007 2 7 0 0 = vR70_40 :=
  Dense.suffix (start := 40) (count := 8) qR70_48 pR70_40

private noncomputable def vR70_32 : Nat :=
  sevenBlock! R 2007 2 7 0 32 8 vR70_40

private theorem pR70_32 :
    Dense.pack ((R.drop 32).take 8) 2007 2 7 0 vR70_40 = vR70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_32 : Dense.pack (R.drop 32) 2007 2 7 0 0 = vR70_32 :=
  Dense.suffix (start := 32) (count := 8) qR70_40 pR70_32

private noncomputable def vR70_24 : Nat :=
  sevenBlock! R 2007 2 7 0 24 8 vR70_32

private theorem pR70_24 :
    Dense.pack ((R.drop 24).take 8) 2007 2 7 0 vR70_32 = vR70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_24 : Dense.pack (R.drop 24) 2007 2 7 0 0 = vR70_24 :=
  Dense.suffix (start := 24) (count := 8) qR70_32 pR70_24

private noncomputable def vR70_16 : Nat :=
  sevenBlock! R 2007 2 7 0 16 8 vR70_24

private theorem pR70_16 :
    Dense.pack ((R.drop 16).take 8) 2007 2 7 0 vR70_24 = vR70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_16 : Dense.pack (R.drop 16) 2007 2 7 0 0 = vR70_16 :=
  Dense.suffix (start := 16) (count := 8) qR70_24 pR70_16

private noncomputable def vR70_8 : Nat :=
  sevenBlock! R 2007 2 7 0 8 8 vR70_16

private theorem pR70_8 :
    Dense.pack ((R.drop 8).take 8) 2007 2 7 0 vR70_16 = vR70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_8 : Dense.pack (R.drop 8) 2007 2 7 0 0 = vR70_8 :=
  Dense.suffix (start := 8) (count := 8) qR70_16 pR70_8

private theorem pR70_0 : Dense.pack (R.take 8) 2007 2 7 0 vR70_8 = vL70_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR70_0 : Dense.pack R 2007 2 7 0 0 = vL70_0 :=
  Dense.first (count := 8) qR70_8 pR70_0

theorem joinedA70 : Dense.widePack L 2007 2 7 0 0 = Dense.widePack R 2007 2 7 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL70_0.trans qR70_0.symm

end Erdos699.Peaks.Eight.P1304Case106
