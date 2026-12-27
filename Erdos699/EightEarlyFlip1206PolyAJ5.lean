module

public import Erdos699.EightEarlyFlip1206PolyAData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 5
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip1206.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vL50_104 : Nat :=
  sevenBlock! L 4549 9 5 0 104 5 0

private theorem qL50_104 : Dense.pack (L.drop 104) 4549 9 5 0 0 = vL50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL50_96 : Nat :=
  sevenBlock! L 4549 9 5 0 96 8 vL50_104

private theorem pL50_96 :
    Dense.pack ((L.drop 96).take 8) 4549 9 5 0 vL50_104 = vL50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_96 : Dense.pack (L.drop 96) 4549 9 5 0 0 = vL50_96 :=
  Dense.suffix (start := 96) (count := 8) qL50_104 pL50_96

private noncomputable def vL50_88 : Nat :=
  sevenBlock! L 4549 9 5 0 88 8 vL50_96

private theorem pL50_88 :
    Dense.pack ((L.drop 88).take 8) 4549 9 5 0 vL50_96 = vL50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_88 : Dense.pack (L.drop 88) 4549 9 5 0 0 = vL50_88 :=
  Dense.suffix (start := 88) (count := 8) qL50_96 pL50_88

private noncomputable def vL50_80 : Nat :=
  sevenBlock! L 4549 9 5 0 80 8 vL50_88

private theorem pL50_80 :
    Dense.pack ((L.drop 80).take 8) 4549 9 5 0 vL50_88 = vL50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_80 : Dense.pack (L.drop 80) 4549 9 5 0 0 = vL50_80 :=
  Dense.suffix (start := 80) (count := 8) qL50_88 pL50_80

private noncomputable def vL50_72 : Nat :=
  sevenBlock! L 4549 9 5 0 72 8 vL50_80

private theorem pL50_72 :
    Dense.pack ((L.drop 72).take 8) 4549 9 5 0 vL50_80 = vL50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_72 : Dense.pack (L.drop 72) 4549 9 5 0 0 = vL50_72 :=
  Dense.suffix (start := 72) (count := 8) qL50_80 pL50_72

private noncomputable def vL50_64 : Nat :=
  sevenBlock! L 4549 9 5 0 64 8 vL50_72

private theorem pL50_64 :
    Dense.pack ((L.drop 64).take 8) 4549 9 5 0 vL50_72 = vL50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_64 : Dense.pack (L.drop 64) 4549 9 5 0 0 = vL50_64 :=
  Dense.suffix (start := 64) (count := 8) qL50_72 pL50_64

private noncomputable def vL50_56 : Nat :=
  sevenBlock! L 4549 9 5 0 56 8 vL50_64

private theorem pL50_56 :
    Dense.pack ((L.drop 56).take 8) 4549 9 5 0 vL50_64 = vL50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_56 : Dense.pack (L.drop 56) 4549 9 5 0 0 = vL50_56 :=
  Dense.suffix (start := 56) (count := 8) qL50_64 pL50_56

private noncomputable def vL50_48 : Nat :=
  sevenBlock! L 4549 9 5 0 48 8 vL50_56

private theorem pL50_48 :
    Dense.pack ((L.drop 48).take 8) 4549 9 5 0 vL50_56 = vL50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_48 : Dense.pack (L.drop 48) 4549 9 5 0 0 = vL50_48 :=
  Dense.suffix (start := 48) (count := 8) qL50_56 pL50_48

private noncomputable def vL50_40 : Nat :=
  sevenBlock! L 4549 9 5 0 40 8 vL50_48

private theorem pL50_40 :
    Dense.pack ((L.drop 40).take 8) 4549 9 5 0 vL50_48 = vL50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_40 : Dense.pack (L.drop 40) 4549 9 5 0 0 = vL50_40 :=
  Dense.suffix (start := 40) (count := 8) qL50_48 pL50_40

private noncomputable def vL50_32 : Nat :=
  sevenBlock! L 4549 9 5 0 32 8 vL50_40

private theorem pL50_32 :
    Dense.pack ((L.drop 32).take 8) 4549 9 5 0 vL50_40 = vL50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_32 : Dense.pack (L.drop 32) 4549 9 5 0 0 = vL50_32 :=
  Dense.suffix (start := 32) (count := 8) qL50_40 pL50_32

private noncomputable def vL50_24 : Nat :=
  sevenBlock! L 4549 9 5 0 24 8 vL50_32

private theorem pL50_24 :
    Dense.pack ((L.drop 24).take 8) 4549 9 5 0 vL50_32 = vL50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_24 : Dense.pack (L.drop 24) 4549 9 5 0 0 = vL50_24 :=
  Dense.suffix (start := 24) (count := 8) qL50_32 pL50_24

private noncomputable def vL50_16 : Nat :=
  sevenBlock! L 4549 9 5 0 16 8 vL50_24

private theorem pL50_16 :
    Dense.pack ((L.drop 16).take 8) 4549 9 5 0 vL50_24 = vL50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_16 : Dense.pack (L.drop 16) 4549 9 5 0 0 = vL50_16 :=
  Dense.suffix (start := 16) (count := 8) qL50_24 pL50_16

private noncomputable def vL50_8 : Nat :=
  sevenBlock! L 4549 9 5 0 8 8 vL50_16

private theorem pL50_8 :
    Dense.pack ((L.drop 8).take 8) 4549 9 5 0 vL50_16 = vL50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_8 : Dense.pack (L.drop 8) 4549 9 5 0 0 = vL50_8 :=
  Dense.suffix (start := 8) (count := 8) qL50_16 pL50_8

private noncomputable def vL50_0 : Nat :=
  sevenBlock! L 4549 9 5 0 0 8 vL50_8

private theorem pL50_0 : Dense.pack (L.take 8) 4549 9 5 0 vL50_8 = vL50_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL50_0 : Dense.pack L 4549 9 5 0 0 = vL50_0 :=
  Dense.first (count := 8) qL50_8 pL50_0

private noncomputable def vR50_104 : Nat :=
  sevenBlock! R 4549 9 5 0 104 5 0

private theorem qR50_104 : Dense.pack (R.drop 104) 4549 9 5 0 0 = vR50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR50_96 : Nat :=
  sevenBlock! R 4549 9 5 0 96 8 vR50_104

private theorem pR50_96 :
    Dense.pack ((R.drop 96).take 8) 4549 9 5 0 vR50_104 = vR50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_96 : Dense.pack (R.drop 96) 4549 9 5 0 0 = vR50_96 :=
  Dense.suffix (start := 96) (count := 8) qR50_104 pR50_96

private noncomputable def vR50_88 : Nat :=
  sevenBlock! R 4549 9 5 0 88 8 vR50_96

private theorem pR50_88 :
    Dense.pack ((R.drop 88).take 8) 4549 9 5 0 vR50_96 = vR50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_88 : Dense.pack (R.drop 88) 4549 9 5 0 0 = vR50_88 :=
  Dense.suffix (start := 88) (count := 8) qR50_96 pR50_88

private noncomputable def vR50_80 : Nat :=
  sevenBlock! R 4549 9 5 0 80 8 vR50_88

private theorem pR50_80 :
    Dense.pack ((R.drop 80).take 8) 4549 9 5 0 vR50_88 = vR50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_80 : Dense.pack (R.drop 80) 4549 9 5 0 0 = vR50_80 :=
  Dense.suffix (start := 80) (count := 8) qR50_88 pR50_80

private noncomputable def vR50_72 : Nat :=
  sevenBlock! R 4549 9 5 0 72 8 vR50_80

private theorem pR50_72 :
    Dense.pack ((R.drop 72).take 8) 4549 9 5 0 vR50_80 = vR50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_72 : Dense.pack (R.drop 72) 4549 9 5 0 0 = vR50_72 :=
  Dense.suffix (start := 72) (count := 8) qR50_80 pR50_72

private noncomputable def vR50_64 : Nat :=
  sevenBlock! R 4549 9 5 0 64 8 vR50_72

private theorem pR50_64 :
    Dense.pack ((R.drop 64).take 8) 4549 9 5 0 vR50_72 = vR50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_64 : Dense.pack (R.drop 64) 4549 9 5 0 0 = vR50_64 :=
  Dense.suffix (start := 64) (count := 8) qR50_72 pR50_64

private noncomputable def vR50_56 : Nat :=
  sevenBlock! R 4549 9 5 0 56 8 vR50_64

private theorem pR50_56 :
    Dense.pack ((R.drop 56).take 8) 4549 9 5 0 vR50_64 = vR50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_56 : Dense.pack (R.drop 56) 4549 9 5 0 0 = vR50_56 :=
  Dense.suffix (start := 56) (count := 8) qR50_64 pR50_56

private noncomputable def vR50_48 : Nat :=
  sevenBlock! R 4549 9 5 0 48 8 vR50_56

private theorem pR50_48 :
    Dense.pack ((R.drop 48).take 8) 4549 9 5 0 vR50_56 = vR50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_48 : Dense.pack (R.drop 48) 4549 9 5 0 0 = vR50_48 :=
  Dense.suffix (start := 48) (count := 8) qR50_56 pR50_48

private noncomputable def vR50_40 : Nat :=
  sevenBlock! R 4549 9 5 0 40 8 vR50_48

private theorem pR50_40 :
    Dense.pack ((R.drop 40).take 8) 4549 9 5 0 vR50_48 = vR50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_40 : Dense.pack (R.drop 40) 4549 9 5 0 0 = vR50_40 :=
  Dense.suffix (start := 40) (count := 8) qR50_48 pR50_40

private noncomputable def vR50_32 : Nat :=
  sevenBlock! R 4549 9 5 0 32 8 vR50_40

private theorem pR50_32 :
    Dense.pack ((R.drop 32).take 8) 4549 9 5 0 vR50_40 = vR50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_32 : Dense.pack (R.drop 32) 4549 9 5 0 0 = vR50_32 :=
  Dense.suffix (start := 32) (count := 8) qR50_40 pR50_32

private noncomputable def vR50_24 : Nat :=
  sevenBlock! R 4549 9 5 0 24 8 vR50_32

private theorem pR50_24 :
    Dense.pack ((R.drop 24).take 8) 4549 9 5 0 vR50_32 = vR50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_24 : Dense.pack (R.drop 24) 4549 9 5 0 0 = vR50_24 :=
  Dense.suffix (start := 24) (count := 8) qR50_32 pR50_24

private noncomputable def vR50_16 : Nat :=
  sevenBlock! R 4549 9 5 0 16 8 vR50_24

private theorem pR50_16 :
    Dense.pack ((R.drop 16).take 8) 4549 9 5 0 vR50_24 = vR50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_16 : Dense.pack (R.drop 16) 4549 9 5 0 0 = vR50_16 :=
  Dense.suffix (start := 16) (count := 8) qR50_24 pR50_16

private noncomputable def vR50_8 : Nat :=
  sevenBlock! R 4549 9 5 0 8 8 vR50_16

private theorem pR50_8 :
    Dense.pack ((R.drop 8).take 8) 4549 9 5 0 vR50_16 = vR50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_8 : Dense.pack (R.drop 8) 4549 9 5 0 0 = vR50_8 :=
  Dense.suffix (start := 8) (count := 8) qR50_16 pR50_8

private theorem pR50_0 : Dense.pack (R.take 8) 4549 9 5 0 vR50_8 = vL50_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR50_0 : Dense.pack R 4549 9 5 0 0 = vL50_0 :=
  Dense.first (count := 8) qR50_8 pR50_0

theorem joinedA50 : Dense.widePack L 4549 9 5 0 0 = Dense.widePack R 4549 9 5 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL50_0.trans qR50_0.symm

private noncomputable def vL51_104 : Nat :=
  sevenBlock! L 4549 1 5 1 104 5 0

private theorem qL51_104 : Dense.pack (L.drop 104) 4549 1 5 1 0 = vL51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL51_96 : Nat :=
  sevenBlock! L 4549 1 5 1 96 8 vL51_104

private theorem pL51_96 :
    Dense.pack ((L.drop 96).take 8) 4549 1 5 1 vL51_104 = vL51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_96 : Dense.pack (L.drop 96) 4549 1 5 1 0 = vL51_96 :=
  Dense.suffix (start := 96) (count := 8) qL51_104 pL51_96

private noncomputable def vL51_88 : Nat :=
  sevenBlock! L 4549 1 5 1 88 8 vL51_96

private theorem pL51_88 :
    Dense.pack ((L.drop 88).take 8) 4549 1 5 1 vL51_96 = vL51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_88 : Dense.pack (L.drop 88) 4549 1 5 1 0 = vL51_88 :=
  Dense.suffix (start := 88) (count := 8) qL51_96 pL51_88

private noncomputable def vL51_80 : Nat :=
  sevenBlock! L 4549 1 5 1 80 8 vL51_88

private theorem pL51_80 :
    Dense.pack ((L.drop 80).take 8) 4549 1 5 1 vL51_88 = vL51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_80 : Dense.pack (L.drop 80) 4549 1 5 1 0 = vL51_80 :=
  Dense.suffix (start := 80) (count := 8) qL51_88 pL51_80

private noncomputable def vL51_72 : Nat :=
  sevenBlock! L 4549 1 5 1 72 8 vL51_80

private theorem pL51_72 :
    Dense.pack ((L.drop 72).take 8) 4549 1 5 1 vL51_80 = vL51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_72 : Dense.pack (L.drop 72) 4549 1 5 1 0 = vL51_72 :=
  Dense.suffix (start := 72) (count := 8) qL51_80 pL51_72

private noncomputable def vL51_64 : Nat :=
  sevenBlock! L 4549 1 5 1 64 8 vL51_72

private theorem pL51_64 :
    Dense.pack ((L.drop 64).take 8) 4549 1 5 1 vL51_72 = vL51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_64 : Dense.pack (L.drop 64) 4549 1 5 1 0 = vL51_64 :=
  Dense.suffix (start := 64) (count := 8) qL51_72 pL51_64

private noncomputable def vL51_56 : Nat :=
  sevenBlock! L 4549 1 5 1 56 8 vL51_64

private theorem pL51_56 :
    Dense.pack ((L.drop 56).take 8) 4549 1 5 1 vL51_64 = vL51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_56 : Dense.pack (L.drop 56) 4549 1 5 1 0 = vL51_56 :=
  Dense.suffix (start := 56) (count := 8) qL51_64 pL51_56

private noncomputable def vL51_48 : Nat :=
  sevenBlock! L 4549 1 5 1 48 8 vL51_56

private theorem pL51_48 :
    Dense.pack ((L.drop 48).take 8) 4549 1 5 1 vL51_56 = vL51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_48 : Dense.pack (L.drop 48) 4549 1 5 1 0 = vL51_48 :=
  Dense.suffix (start := 48) (count := 8) qL51_56 pL51_48

private noncomputable def vL51_40 : Nat :=
  sevenBlock! L 4549 1 5 1 40 8 vL51_48

private theorem pL51_40 :
    Dense.pack ((L.drop 40).take 8) 4549 1 5 1 vL51_48 = vL51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_40 : Dense.pack (L.drop 40) 4549 1 5 1 0 = vL51_40 :=
  Dense.suffix (start := 40) (count := 8) qL51_48 pL51_40

private noncomputable def vL51_32 : Nat :=
  sevenBlock! L 4549 1 5 1 32 8 vL51_40

private theorem pL51_32 :
    Dense.pack ((L.drop 32).take 8) 4549 1 5 1 vL51_40 = vL51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_32 : Dense.pack (L.drop 32) 4549 1 5 1 0 = vL51_32 :=
  Dense.suffix (start := 32) (count := 8) qL51_40 pL51_32

private noncomputable def vL51_24 : Nat :=
  sevenBlock! L 4549 1 5 1 24 8 vL51_32

private theorem pL51_24 :
    Dense.pack ((L.drop 24).take 8) 4549 1 5 1 vL51_32 = vL51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_24 : Dense.pack (L.drop 24) 4549 1 5 1 0 = vL51_24 :=
  Dense.suffix (start := 24) (count := 8) qL51_32 pL51_24

private noncomputable def vL51_16 : Nat :=
  sevenBlock! L 4549 1 5 1 16 8 vL51_24

private theorem pL51_16 :
    Dense.pack ((L.drop 16).take 8) 4549 1 5 1 vL51_24 = vL51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_16 : Dense.pack (L.drop 16) 4549 1 5 1 0 = vL51_16 :=
  Dense.suffix (start := 16) (count := 8) qL51_24 pL51_16

private noncomputable def vL51_8 : Nat :=
  sevenBlock! L 4549 1 5 1 8 8 vL51_16

private theorem pL51_8 :
    Dense.pack ((L.drop 8).take 8) 4549 1 5 1 vL51_16 = vL51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_8 : Dense.pack (L.drop 8) 4549 1 5 1 0 = vL51_8 :=
  Dense.suffix (start := 8) (count := 8) qL51_16 pL51_8

private noncomputable def vL51_0 : Nat :=
  sevenBlock! L 4549 1 5 1 0 8 vL51_8

private theorem pL51_0 : Dense.pack (L.take 8) 4549 1 5 1 vL51_8 = vL51_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL51_0 : Dense.pack L 4549 1 5 1 0 = vL51_0 :=
  Dense.first (count := 8) qL51_8 pL51_0

private noncomputable def vR51_104 : Nat :=
  sevenBlock! R 4549 1 5 1 104 5 0

private theorem qR51_104 : Dense.pack (R.drop 104) 4549 1 5 1 0 = vR51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR51_96 : Nat :=
  sevenBlock! R 4549 1 5 1 96 8 vR51_104

private theorem pR51_96 :
    Dense.pack ((R.drop 96).take 8) 4549 1 5 1 vR51_104 = vR51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_96 : Dense.pack (R.drop 96) 4549 1 5 1 0 = vR51_96 :=
  Dense.suffix (start := 96) (count := 8) qR51_104 pR51_96

private noncomputable def vR51_88 : Nat :=
  sevenBlock! R 4549 1 5 1 88 8 vR51_96

private theorem pR51_88 :
    Dense.pack ((R.drop 88).take 8) 4549 1 5 1 vR51_96 = vR51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_88 : Dense.pack (R.drop 88) 4549 1 5 1 0 = vR51_88 :=
  Dense.suffix (start := 88) (count := 8) qR51_96 pR51_88

private noncomputable def vR51_80 : Nat :=
  sevenBlock! R 4549 1 5 1 80 8 vR51_88

private theorem pR51_80 :
    Dense.pack ((R.drop 80).take 8) 4549 1 5 1 vR51_88 = vR51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_80 : Dense.pack (R.drop 80) 4549 1 5 1 0 = vR51_80 :=
  Dense.suffix (start := 80) (count := 8) qR51_88 pR51_80

private noncomputable def vR51_72 : Nat :=
  sevenBlock! R 4549 1 5 1 72 8 vR51_80

private theorem pR51_72 :
    Dense.pack ((R.drop 72).take 8) 4549 1 5 1 vR51_80 = vR51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_72 : Dense.pack (R.drop 72) 4549 1 5 1 0 = vR51_72 :=
  Dense.suffix (start := 72) (count := 8) qR51_80 pR51_72

private noncomputable def vR51_64 : Nat :=
  sevenBlock! R 4549 1 5 1 64 8 vR51_72

private theorem pR51_64 :
    Dense.pack ((R.drop 64).take 8) 4549 1 5 1 vR51_72 = vR51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_64 : Dense.pack (R.drop 64) 4549 1 5 1 0 = vR51_64 :=
  Dense.suffix (start := 64) (count := 8) qR51_72 pR51_64

private noncomputable def vR51_56 : Nat :=
  sevenBlock! R 4549 1 5 1 56 8 vR51_64

private theorem pR51_56 :
    Dense.pack ((R.drop 56).take 8) 4549 1 5 1 vR51_64 = vR51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_56 : Dense.pack (R.drop 56) 4549 1 5 1 0 = vR51_56 :=
  Dense.suffix (start := 56) (count := 8) qR51_64 pR51_56

private noncomputable def vR51_48 : Nat :=
  sevenBlock! R 4549 1 5 1 48 8 vR51_56

private theorem pR51_48 :
    Dense.pack ((R.drop 48).take 8) 4549 1 5 1 vR51_56 = vR51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_48 : Dense.pack (R.drop 48) 4549 1 5 1 0 = vR51_48 :=
  Dense.suffix (start := 48) (count := 8) qR51_56 pR51_48

private noncomputable def vR51_40 : Nat :=
  sevenBlock! R 4549 1 5 1 40 8 vR51_48

private theorem pR51_40 :
    Dense.pack ((R.drop 40).take 8) 4549 1 5 1 vR51_48 = vR51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_40 : Dense.pack (R.drop 40) 4549 1 5 1 0 = vR51_40 :=
  Dense.suffix (start := 40) (count := 8) qR51_48 pR51_40

private noncomputable def vR51_32 : Nat :=
  sevenBlock! R 4549 1 5 1 32 8 vR51_40

private theorem pR51_32 :
    Dense.pack ((R.drop 32).take 8) 4549 1 5 1 vR51_40 = vR51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_32 : Dense.pack (R.drop 32) 4549 1 5 1 0 = vR51_32 :=
  Dense.suffix (start := 32) (count := 8) qR51_40 pR51_32

private noncomputable def vR51_24 : Nat :=
  sevenBlock! R 4549 1 5 1 24 8 vR51_32

private theorem pR51_24 :
    Dense.pack ((R.drop 24).take 8) 4549 1 5 1 vR51_32 = vR51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_24 : Dense.pack (R.drop 24) 4549 1 5 1 0 = vR51_24 :=
  Dense.suffix (start := 24) (count := 8) qR51_32 pR51_24

private noncomputable def vR51_16 : Nat :=
  sevenBlock! R 4549 1 5 1 16 8 vR51_24

private theorem pR51_16 :
    Dense.pack ((R.drop 16).take 8) 4549 1 5 1 vR51_24 = vR51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_16 : Dense.pack (R.drop 16) 4549 1 5 1 0 = vR51_16 :=
  Dense.suffix (start := 16) (count := 8) qR51_24 pR51_16

private noncomputable def vR51_8 : Nat :=
  sevenBlock! R 4549 1 5 1 8 8 vR51_16

private theorem pR51_8 :
    Dense.pack ((R.drop 8).take 8) 4549 1 5 1 vR51_16 = vR51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_8 : Dense.pack (R.drop 8) 4549 1 5 1 0 = vR51_8 :=
  Dense.suffix (start := 8) (count := 8) qR51_16 pR51_8

private theorem pR51_0 : Dense.pack (R.take 8) 4549 1 5 1 vR51_8 = vL51_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR51_0 : Dense.pack R 4549 1 5 1 0 = vL51_0 :=
  Dense.first (count := 8) qR51_8 pR51_0

theorem joinedA51 : Dense.widePack L 4549 1 5 1 0 = Dense.widePack R 4549 1 5 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL51_0.trans qR51_0.symm

private noncomputable def vL52_104 : Nat :=
  sevenBlock! L 4549 17 5 2 104 5 0

private theorem qL52_104 : Dense.pack (L.drop 104) 4549 17 5 2 0 = vL52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vL52_96 : Nat :=
  sevenBlock! L 4549 17 5 2 96 8 vL52_104

private theorem pL52_96 :
    Dense.pack ((L.drop 96).take 8) 4549 17 5 2 vL52_104 = vL52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_96 : Dense.pack (L.drop 96) 4549 17 5 2 0 = vL52_96 :=
  Dense.suffix (start := 96) (count := 8) qL52_104 pL52_96

private noncomputable def vL52_88 : Nat :=
  sevenBlock! L 4549 17 5 2 88 8 vL52_96

private theorem pL52_88 :
    Dense.pack ((L.drop 88).take 8) 4549 17 5 2 vL52_96 = vL52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_88 : Dense.pack (L.drop 88) 4549 17 5 2 0 = vL52_88 :=
  Dense.suffix (start := 88) (count := 8) qL52_96 pL52_88

private noncomputable def vL52_80 : Nat :=
  sevenBlock! L 4549 17 5 2 80 8 vL52_88

private theorem pL52_80 :
    Dense.pack ((L.drop 80).take 8) 4549 17 5 2 vL52_88 = vL52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_80 : Dense.pack (L.drop 80) 4549 17 5 2 0 = vL52_80 :=
  Dense.suffix (start := 80) (count := 8) qL52_88 pL52_80

private noncomputable def vL52_72 : Nat :=
  sevenBlock! L 4549 17 5 2 72 8 vL52_80

private theorem pL52_72 :
    Dense.pack ((L.drop 72).take 8) 4549 17 5 2 vL52_80 = vL52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_72 : Dense.pack (L.drop 72) 4549 17 5 2 0 = vL52_72 :=
  Dense.suffix (start := 72) (count := 8) qL52_80 pL52_72

private noncomputable def vL52_64 : Nat :=
  sevenBlock! L 4549 17 5 2 64 8 vL52_72

private theorem pL52_64 :
    Dense.pack ((L.drop 64).take 8) 4549 17 5 2 vL52_72 = vL52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_64 : Dense.pack (L.drop 64) 4549 17 5 2 0 = vL52_64 :=
  Dense.suffix (start := 64) (count := 8) qL52_72 pL52_64

private noncomputable def vL52_56 : Nat :=
  sevenBlock! L 4549 17 5 2 56 8 vL52_64

private theorem pL52_56 :
    Dense.pack ((L.drop 56).take 8) 4549 17 5 2 vL52_64 = vL52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_56 : Dense.pack (L.drop 56) 4549 17 5 2 0 = vL52_56 :=
  Dense.suffix (start := 56) (count := 8) qL52_64 pL52_56

private noncomputable def vL52_48 : Nat :=
  sevenBlock! L 4549 17 5 2 48 8 vL52_56

private theorem pL52_48 :
    Dense.pack ((L.drop 48).take 8) 4549 17 5 2 vL52_56 = vL52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_48 : Dense.pack (L.drop 48) 4549 17 5 2 0 = vL52_48 :=
  Dense.suffix (start := 48) (count := 8) qL52_56 pL52_48

private noncomputable def vL52_40 : Nat :=
  sevenBlock! L 4549 17 5 2 40 8 vL52_48

private theorem pL52_40 :
    Dense.pack ((L.drop 40).take 8) 4549 17 5 2 vL52_48 = vL52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_40 : Dense.pack (L.drop 40) 4549 17 5 2 0 = vL52_40 :=
  Dense.suffix (start := 40) (count := 8) qL52_48 pL52_40

private noncomputable def vL52_32 : Nat :=
  sevenBlock! L 4549 17 5 2 32 8 vL52_40

private theorem pL52_32 :
    Dense.pack ((L.drop 32).take 8) 4549 17 5 2 vL52_40 = vL52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_32 : Dense.pack (L.drop 32) 4549 17 5 2 0 = vL52_32 :=
  Dense.suffix (start := 32) (count := 8) qL52_40 pL52_32

private noncomputable def vL52_24 : Nat :=
  sevenBlock! L 4549 17 5 2 24 8 vL52_32

private theorem pL52_24 :
    Dense.pack ((L.drop 24).take 8) 4549 17 5 2 vL52_32 = vL52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_24 : Dense.pack (L.drop 24) 4549 17 5 2 0 = vL52_24 :=
  Dense.suffix (start := 24) (count := 8) qL52_32 pL52_24

private noncomputable def vL52_16 : Nat :=
  sevenBlock! L 4549 17 5 2 16 8 vL52_24

private theorem pL52_16 :
    Dense.pack ((L.drop 16).take 8) 4549 17 5 2 vL52_24 = vL52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_16 : Dense.pack (L.drop 16) 4549 17 5 2 0 = vL52_16 :=
  Dense.suffix (start := 16) (count := 8) qL52_24 pL52_16

private noncomputable def vL52_8 : Nat :=
  sevenBlock! L 4549 17 5 2 8 8 vL52_16

private theorem pL52_8 :
    Dense.pack ((L.drop 8).take 8) 4549 17 5 2 vL52_16 = vL52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_8 : Dense.pack (L.drop 8) 4549 17 5 2 0 = vL52_8 :=
  Dense.suffix (start := 8) (count := 8) qL52_16 pL52_8

private noncomputable def vL52_0 : Nat :=
  sevenBlock! L 4549 17 5 2 0 8 vL52_8

private theorem pL52_0 : Dense.pack (L.take 8) 4549 17 5 2 vL52_8 = vL52_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qL52_0 : Dense.pack L 4549 17 5 2 0 = vL52_0 :=
  Dense.first (count := 8) qL52_8 pL52_0

private noncomputable def vR52_104 : Nat :=
  sevenBlock! R 4549 17 5 2 104 5 0

private theorem qR52_104 : Dense.pack (R.drop 104) 4549 17 5 2 0 = vR52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vR52_96 : Nat :=
  sevenBlock! R 4549 17 5 2 96 8 vR52_104

private theorem pR52_96 :
    Dense.pack ((R.drop 96).take 8) 4549 17 5 2 vR52_104 = vR52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_96 : Dense.pack (R.drop 96) 4549 17 5 2 0 = vR52_96 :=
  Dense.suffix (start := 96) (count := 8) qR52_104 pR52_96

private noncomputable def vR52_88 : Nat :=
  sevenBlock! R 4549 17 5 2 88 8 vR52_96

private theorem pR52_88 :
    Dense.pack ((R.drop 88).take 8) 4549 17 5 2 vR52_96 = vR52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_88 : Dense.pack (R.drop 88) 4549 17 5 2 0 = vR52_88 :=
  Dense.suffix (start := 88) (count := 8) qR52_96 pR52_88

private noncomputable def vR52_80 : Nat :=
  sevenBlock! R 4549 17 5 2 80 8 vR52_88

private theorem pR52_80 :
    Dense.pack ((R.drop 80).take 8) 4549 17 5 2 vR52_88 = vR52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_80 : Dense.pack (R.drop 80) 4549 17 5 2 0 = vR52_80 :=
  Dense.suffix (start := 80) (count := 8) qR52_88 pR52_80

private noncomputable def vR52_72 : Nat :=
  sevenBlock! R 4549 17 5 2 72 8 vR52_80

private theorem pR52_72 :
    Dense.pack ((R.drop 72).take 8) 4549 17 5 2 vR52_80 = vR52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_72 : Dense.pack (R.drop 72) 4549 17 5 2 0 = vR52_72 :=
  Dense.suffix (start := 72) (count := 8) qR52_80 pR52_72

private noncomputable def vR52_64 : Nat :=
  sevenBlock! R 4549 17 5 2 64 8 vR52_72

private theorem pR52_64 :
    Dense.pack ((R.drop 64).take 8) 4549 17 5 2 vR52_72 = vR52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_64 : Dense.pack (R.drop 64) 4549 17 5 2 0 = vR52_64 :=
  Dense.suffix (start := 64) (count := 8) qR52_72 pR52_64

private noncomputable def vR52_56 : Nat :=
  sevenBlock! R 4549 17 5 2 56 8 vR52_64

private theorem pR52_56 :
    Dense.pack ((R.drop 56).take 8) 4549 17 5 2 vR52_64 = vR52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_56 : Dense.pack (R.drop 56) 4549 17 5 2 0 = vR52_56 :=
  Dense.suffix (start := 56) (count := 8) qR52_64 pR52_56

private noncomputable def vR52_48 : Nat :=
  sevenBlock! R 4549 17 5 2 48 8 vR52_56

private theorem pR52_48 :
    Dense.pack ((R.drop 48).take 8) 4549 17 5 2 vR52_56 = vR52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_48 : Dense.pack (R.drop 48) 4549 17 5 2 0 = vR52_48 :=
  Dense.suffix (start := 48) (count := 8) qR52_56 pR52_48

private noncomputable def vR52_40 : Nat :=
  sevenBlock! R 4549 17 5 2 40 8 vR52_48

private theorem pR52_40 :
    Dense.pack ((R.drop 40).take 8) 4549 17 5 2 vR52_48 = vR52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_40 : Dense.pack (R.drop 40) 4549 17 5 2 0 = vR52_40 :=
  Dense.suffix (start := 40) (count := 8) qR52_48 pR52_40

private noncomputable def vR52_32 : Nat :=
  sevenBlock! R 4549 17 5 2 32 8 vR52_40

private theorem pR52_32 :
    Dense.pack ((R.drop 32).take 8) 4549 17 5 2 vR52_40 = vR52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_32 : Dense.pack (R.drop 32) 4549 17 5 2 0 = vR52_32 :=
  Dense.suffix (start := 32) (count := 8) qR52_40 pR52_32

private noncomputable def vR52_24 : Nat :=
  sevenBlock! R 4549 17 5 2 24 8 vR52_32

private theorem pR52_24 :
    Dense.pack ((R.drop 24).take 8) 4549 17 5 2 vR52_32 = vR52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_24 : Dense.pack (R.drop 24) 4549 17 5 2 0 = vR52_24 :=
  Dense.suffix (start := 24) (count := 8) qR52_32 pR52_24

private noncomputable def vR52_16 : Nat :=
  sevenBlock! R 4549 17 5 2 16 8 vR52_24

private theorem pR52_16 :
    Dense.pack ((R.drop 16).take 8) 4549 17 5 2 vR52_24 = vR52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_16 : Dense.pack (R.drop 16) 4549 17 5 2 0 = vR52_16 :=
  Dense.suffix (start := 16) (count := 8) qR52_24 pR52_16

private noncomputable def vR52_8 : Nat :=
  sevenBlock! R 4549 17 5 2 8 8 vR52_16

private theorem pR52_8 :
    Dense.pack ((R.drop 8).take 8) 4549 17 5 2 vR52_16 = vR52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_8 : Dense.pack (R.drop 8) 4549 17 5 2 0 = vR52_8 :=
  Dense.suffix (start := 8) (count := 8) qR52_16 pR52_8

private theorem pR52_0 : Dense.pack (R.take 8) 4549 17 5 2 vR52_8 = vL52_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qR52_0 : Dense.pack R 4549 17 5 2 0 = vL52_0 :=
  Dense.first (count := 8) qR52_8 pR52_0

theorem joinedA52 : Dense.widePack L 4549 17 5 2 0 = Dense.widePack R 4549 17 5 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qL52_0.trans qR52_0.symm

end Erdos699.Peaks.Eight.Flip1206.Poly
