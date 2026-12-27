module

public import Erdos699.EightPoly1304BData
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

private noncomputable def vP40_104 : Nat :=
  sevenBlock! P 2007 4 4 0 104 3 0

private theorem qP40_104 : Dense.pack (P.drop 104) 2007 4 4 0 0 = vP40_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP40_96 : Nat :=
  sevenBlock! P 2007 4 4 0 96 8 vP40_104

private theorem pP40_96 :
    Dense.pack ((P.drop 96).take 8) 2007 4 4 0 vP40_104 = vP40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_96 : Dense.pack (P.drop 96) 2007 4 4 0 0 = vP40_96 :=
  Dense.suffix (start := 96) (count := 8) qP40_104 pP40_96

private noncomputable def vP40_88 : Nat :=
  sevenBlock! P 2007 4 4 0 88 8 vP40_96

private theorem pP40_88 :
    Dense.pack ((P.drop 88).take 8) 2007 4 4 0 vP40_96 = vP40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_88 : Dense.pack (P.drop 88) 2007 4 4 0 0 = vP40_88 :=
  Dense.suffix (start := 88) (count := 8) qP40_96 pP40_88

private noncomputable def vP40_80 : Nat :=
  sevenBlock! P 2007 4 4 0 80 8 vP40_88

private theorem pP40_80 :
    Dense.pack ((P.drop 80).take 8) 2007 4 4 0 vP40_88 = vP40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_80 : Dense.pack (P.drop 80) 2007 4 4 0 0 = vP40_80 :=
  Dense.suffix (start := 80) (count := 8) qP40_88 pP40_80

private noncomputable def vP40_72 : Nat :=
  sevenBlock! P 2007 4 4 0 72 8 vP40_80

private theorem pP40_72 :
    Dense.pack ((P.drop 72).take 8) 2007 4 4 0 vP40_80 = vP40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_72 : Dense.pack (P.drop 72) 2007 4 4 0 0 = vP40_72 :=
  Dense.suffix (start := 72) (count := 8) qP40_80 pP40_72

private noncomputable def vP40_64 : Nat :=
  sevenBlock! P 2007 4 4 0 64 8 vP40_72

private theorem pP40_64 :
    Dense.pack ((P.drop 64).take 8) 2007 4 4 0 vP40_72 = vP40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_64 : Dense.pack (P.drop 64) 2007 4 4 0 0 = vP40_64 :=
  Dense.suffix (start := 64) (count := 8) qP40_72 pP40_64

private noncomputable def vP40_56 : Nat :=
  sevenBlock! P 2007 4 4 0 56 8 vP40_64

private theorem pP40_56 :
    Dense.pack ((P.drop 56).take 8) 2007 4 4 0 vP40_64 = vP40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_56 : Dense.pack (P.drop 56) 2007 4 4 0 0 = vP40_56 :=
  Dense.suffix (start := 56) (count := 8) qP40_64 pP40_56

private noncomputable def vP40_48 : Nat :=
  sevenBlock! P 2007 4 4 0 48 8 vP40_56

private theorem pP40_48 :
    Dense.pack ((P.drop 48).take 8) 2007 4 4 0 vP40_56 = vP40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_48 : Dense.pack (P.drop 48) 2007 4 4 0 0 = vP40_48 :=
  Dense.suffix (start := 48) (count := 8) qP40_56 pP40_48

private noncomputable def vP40_40 : Nat :=
  sevenBlock! P 2007 4 4 0 40 8 vP40_48

private theorem pP40_40 :
    Dense.pack ((P.drop 40).take 8) 2007 4 4 0 vP40_48 = vP40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_40 : Dense.pack (P.drop 40) 2007 4 4 0 0 = vP40_40 :=
  Dense.suffix (start := 40) (count := 8) qP40_48 pP40_40

private noncomputable def vP40_32 : Nat :=
  sevenBlock! P 2007 4 4 0 32 8 vP40_40

private theorem pP40_32 :
    Dense.pack ((P.drop 32).take 8) 2007 4 4 0 vP40_40 = vP40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_32 : Dense.pack (P.drop 32) 2007 4 4 0 0 = vP40_32 :=
  Dense.suffix (start := 32) (count := 8) qP40_40 pP40_32

private noncomputable def vP40_24 : Nat :=
  sevenBlock! P 2007 4 4 0 24 8 vP40_32

private theorem pP40_24 :
    Dense.pack ((P.drop 24).take 8) 2007 4 4 0 vP40_32 = vP40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_24 : Dense.pack (P.drop 24) 2007 4 4 0 0 = vP40_24 :=
  Dense.suffix (start := 24) (count := 8) qP40_32 pP40_24

private noncomputable def vP40_16 : Nat :=
  sevenBlock! P 2007 4 4 0 16 8 vP40_24

private theorem pP40_16 :
    Dense.pack ((P.drop 16).take 8) 2007 4 4 0 vP40_24 = vP40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_16 : Dense.pack (P.drop 16) 2007 4 4 0 0 = vP40_16 :=
  Dense.suffix (start := 16) (count := 8) qP40_24 pP40_16

private noncomputable def vP40_8 : Nat :=
  sevenBlock! P 2007 4 4 0 8 8 vP40_16

private theorem pP40_8 :
    Dense.pack ((P.drop 8).take 8) 2007 4 4 0 vP40_16 = vP40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_8 : Dense.pack (P.drop 8) 2007 4 4 0 0 = vP40_8 :=
  Dense.suffix (start := 8) (count := 8) qP40_16 pP40_8

private noncomputable def vP40_0 : Nat :=
  sevenBlock! P 2007 4 4 0 0 8 vP40_8

private theorem pP40_0 : Dense.pack (P.take 8) 2007 4 4 0 vP40_8 = vP40_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_0 : Dense.pack P 2007 4 4 0 0 = vP40_0 :=
  Dense.first (count := 8) qP40_8 pP40_0

private noncomputable def vQ40_104 : Nat :=
  sevenBlock! Q 2007 4 4 0 104 3 0

private theorem qQ40_104 : Dense.pack (Q.drop 104) 2007 4 4 0 0 = vQ40_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ40_96 : Nat :=
  sevenBlock! Q 2007 4 4 0 96 8 vQ40_104

private theorem pQ40_96 :
    Dense.pack ((Q.drop 96).take 8) 2007 4 4 0 vQ40_104 = vQ40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_96 : Dense.pack (Q.drop 96) 2007 4 4 0 0 = vQ40_96 :=
  Dense.suffix (start := 96) (count := 8) qQ40_104 pQ40_96

private noncomputable def vQ40_88 : Nat :=
  sevenBlock! Q 2007 4 4 0 88 8 vQ40_96

private theorem pQ40_88 :
    Dense.pack ((Q.drop 88).take 8) 2007 4 4 0 vQ40_96 = vQ40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_88 : Dense.pack (Q.drop 88) 2007 4 4 0 0 = vQ40_88 :=
  Dense.suffix (start := 88) (count := 8) qQ40_96 pQ40_88

private noncomputable def vQ40_80 : Nat :=
  sevenBlock! Q 2007 4 4 0 80 8 vQ40_88

private theorem pQ40_80 :
    Dense.pack ((Q.drop 80).take 8) 2007 4 4 0 vQ40_88 = vQ40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_80 : Dense.pack (Q.drop 80) 2007 4 4 0 0 = vQ40_80 :=
  Dense.suffix (start := 80) (count := 8) qQ40_88 pQ40_80

private noncomputable def vQ40_72 : Nat :=
  sevenBlock! Q 2007 4 4 0 72 8 vQ40_80

private theorem pQ40_72 :
    Dense.pack ((Q.drop 72).take 8) 2007 4 4 0 vQ40_80 = vQ40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_72 : Dense.pack (Q.drop 72) 2007 4 4 0 0 = vQ40_72 :=
  Dense.suffix (start := 72) (count := 8) qQ40_80 pQ40_72

private noncomputable def vQ40_64 : Nat :=
  sevenBlock! Q 2007 4 4 0 64 8 vQ40_72

private theorem pQ40_64 :
    Dense.pack ((Q.drop 64).take 8) 2007 4 4 0 vQ40_72 = vQ40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_64 : Dense.pack (Q.drop 64) 2007 4 4 0 0 = vQ40_64 :=
  Dense.suffix (start := 64) (count := 8) qQ40_72 pQ40_64

private noncomputable def vQ40_56 : Nat :=
  sevenBlock! Q 2007 4 4 0 56 8 vQ40_64

private theorem pQ40_56 :
    Dense.pack ((Q.drop 56).take 8) 2007 4 4 0 vQ40_64 = vQ40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_56 : Dense.pack (Q.drop 56) 2007 4 4 0 0 = vQ40_56 :=
  Dense.suffix (start := 56) (count := 8) qQ40_64 pQ40_56

private noncomputable def vQ40_48 : Nat :=
  sevenBlock! Q 2007 4 4 0 48 8 vQ40_56

private theorem pQ40_48 :
    Dense.pack ((Q.drop 48).take 8) 2007 4 4 0 vQ40_56 = vQ40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_48 : Dense.pack (Q.drop 48) 2007 4 4 0 0 = vQ40_48 :=
  Dense.suffix (start := 48) (count := 8) qQ40_56 pQ40_48

private noncomputable def vQ40_40 : Nat :=
  sevenBlock! Q 2007 4 4 0 40 8 vQ40_48

private theorem pQ40_40 :
    Dense.pack ((Q.drop 40).take 8) 2007 4 4 0 vQ40_48 = vQ40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_40 : Dense.pack (Q.drop 40) 2007 4 4 0 0 = vQ40_40 :=
  Dense.suffix (start := 40) (count := 8) qQ40_48 pQ40_40

private noncomputable def vQ40_32 : Nat :=
  sevenBlock! Q 2007 4 4 0 32 8 vQ40_40

private theorem pQ40_32 :
    Dense.pack ((Q.drop 32).take 8) 2007 4 4 0 vQ40_40 = vQ40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_32 : Dense.pack (Q.drop 32) 2007 4 4 0 0 = vQ40_32 :=
  Dense.suffix (start := 32) (count := 8) qQ40_40 pQ40_32

private noncomputable def vQ40_24 : Nat :=
  sevenBlock! Q 2007 4 4 0 24 8 vQ40_32

private theorem pQ40_24 :
    Dense.pack ((Q.drop 24).take 8) 2007 4 4 0 vQ40_32 = vQ40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_24 : Dense.pack (Q.drop 24) 2007 4 4 0 0 = vQ40_24 :=
  Dense.suffix (start := 24) (count := 8) qQ40_32 pQ40_24

private noncomputable def vQ40_16 : Nat :=
  sevenBlock! Q 2007 4 4 0 16 8 vQ40_24

private theorem pQ40_16 :
    Dense.pack ((Q.drop 16).take 8) 2007 4 4 0 vQ40_24 = vQ40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_16 : Dense.pack (Q.drop 16) 2007 4 4 0 0 = vQ40_16 :=
  Dense.suffix (start := 16) (count := 8) qQ40_24 pQ40_16

private noncomputable def vQ40_8 : Nat :=
  sevenBlock! Q 2007 4 4 0 8 8 vQ40_16

private theorem pQ40_8 :
    Dense.pack ((Q.drop 8).take 8) 2007 4 4 0 vQ40_16 = vQ40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_8 : Dense.pack (Q.drop 8) 2007 4 4 0 0 = vQ40_8 :=
  Dense.suffix (start := 8) (count := 8) qQ40_16 pQ40_8

private theorem pQ40_0 : Dense.pack (Q.take 8) 2007 4 4 0 vQ40_8 = vP40_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_0 : Dense.pack Q 2007 4 4 0 0 = vP40_0 :=
  Dense.first (count := 8) qQ40_8 pQ40_0

theorem joinedB40 : Dense.widePack P 2007 4 4 0 0 = Dense.widePack Q 2007 4 4 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP40_0.trans qQ40_0.symm

private noncomputable def vP41_104 : Nat :=
  sevenBlock! P 2007 17 4 1 104 3 0

private theorem qP41_104 : Dense.pack (P.drop 104) 2007 17 4 1 0 = vP41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP41_96 : Nat :=
  sevenBlock! P 2007 17 4 1 96 8 vP41_104

private theorem pP41_96 :
    Dense.pack ((P.drop 96).take 8) 2007 17 4 1 vP41_104 = vP41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_96 : Dense.pack (P.drop 96) 2007 17 4 1 0 = vP41_96 :=
  Dense.suffix (start := 96) (count := 8) qP41_104 pP41_96

private noncomputable def vP41_88 : Nat :=
  sevenBlock! P 2007 17 4 1 88 8 vP41_96

private theorem pP41_88 :
    Dense.pack ((P.drop 88).take 8) 2007 17 4 1 vP41_96 = vP41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_88 : Dense.pack (P.drop 88) 2007 17 4 1 0 = vP41_88 :=
  Dense.suffix (start := 88) (count := 8) qP41_96 pP41_88

private noncomputable def vP41_80 : Nat :=
  sevenBlock! P 2007 17 4 1 80 8 vP41_88

private theorem pP41_80 :
    Dense.pack ((P.drop 80).take 8) 2007 17 4 1 vP41_88 = vP41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_80 : Dense.pack (P.drop 80) 2007 17 4 1 0 = vP41_80 :=
  Dense.suffix (start := 80) (count := 8) qP41_88 pP41_80

private noncomputable def vP41_72 : Nat :=
  sevenBlock! P 2007 17 4 1 72 8 vP41_80

private theorem pP41_72 :
    Dense.pack ((P.drop 72).take 8) 2007 17 4 1 vP41_80 = vP41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_72 : Dense.pack (P.drop 72) 2007 17 4 1 0 = vP41_72 :=
  Dense.suffix (start := 72) (count := 8) qP41_80 pP41_72

private noncomputable def vP41_64 : Nat :=
  sevenBlock! P 2007 17 4 1 64 8 vP41_72

private theorem pP41_64 :
    Dense.pack ((P.drop 64).take 8) 2007 17 4 1 vP41_72 = vP41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_64 : Dense.pack (P.drop 64) 2007 17 4 1 0 = vP41_64 :=
  Dense.suffix (start := 64) (count := 8) qP41_72 pP41_64

private noncomputable def vP41_56 : Nat :=
  sevenBlock! P 2007 17 4 1 56 8 vP41_64

private theorem pP41_56 :
    Dense.pack ((P.drop 56).take 8) 2007 17 4 1 vP41_64 = vP41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_56 : Dense.pack (P.drop 56) 2007 17 4 1 0 = vP41_56 :=
  Dense.suffix (start := 56) (count := 8) qP41_64 pP41_56

private noncomputable def vP41_48 : Nat :=
  sevenBlock! P 2007 17 4 1 48 8 vP41_56

private theorem pP41_48 :
    Dense.pack ((P.drop 48).take 8) 2007 17 4 1 vP41_56 = vP41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_48 : Dense.pack (P.drop 48) 2007 17 4 1 0 = vP41_48 :=
  Dense.suffix (start := 48) (count := 8) qP41_56 pP41_48

private noncomputable def vP41_40 : Nat :=
  sevenBlock! P 2007 17 4 1 40 8 vP41_48

private theorem pP41_40 :
    Dense.pack ((P.drop 40).take 8) 2007 17 4 1 vP41_48 = vP41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_40 : Dense.pack (P.drop 40) 2007 17 4 1 0 = vP41_40 :=
  Dense.suffix (start := 40) (count := 8) qP41_48 pP41_40

private noncomputable def vP41_32 : Nat :=
  sevenBlock! P 2007 17 4 1 32 8 vP41_40

private theorem pP41_32 :
    Dense.pack ((P.drop 32).take 8) 2007 17 4 1 vP41_40 = vP41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_32 : Dense.pack (P.drop 32) 2007 17 4 1 0 = vP41_32 :=
  Dense.suffix (start := 32) (count := 8) qP41_40 pP41_32

private noncomputable def vP41_24 : Nat :=
  sevenBlock! P 2007 17 4 1 24 8 vP41_32

private theorem pP41_24 :
    Dense.pack ((P.drop 24).take 8) 2007 17 4 1 vP41_32 = vP41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_24 : Dense.pack (P.drop 24) 2007 17 4 1 0 = vP41_24 :=
  Dense.suffix (start := 24) (count := 8) qP41_32 pP41_24

private noncomputable def vP41_16 : Nat :=
  sevenBlock! P 2007 17 4 1 16 8 vP41_24

private theorem pP41_16 :
    Dense.pack ((P.drop 16).take 8) 2007 17 4 1 vP41_24 = vP41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_16 : Dense.pack (P.drop 16) 2007 17 4 1 0 = vP41_16 :=
  Dense.suffix (start := 16) (count := 8) qP41_24 pP41_16

private noncomputable def vP41_8 : Nat :=
  sevenBlock! P 2007 17 4 1 8 8 vP41_16

private theorem pP41_8 :
    Dense.pack ((P.drop 8).take 8) 2007 17 4 1 vP41_16 = vP41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_8 : Dense.pack (P.drop 8) 2007 17 4 1 0 = vP41_8 :=
  Dense.suffix (start := 8) (count := 8) qP41_16 pP41_8

private noncomputable def vP41_0 : Nat :=
  sevenBlock! P 2007 17 4 1 0 8 vP41_8

private theorem pP41_0 : Dense.pack (P.take 8) 2007 17 4 1 vP41_8 = vP41_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_0 : Dense.pack P 2007 17 4 1 0 = vP41_0 :=
  Dense.first (count := 8) qP41_8 pP41_0

private noncomputable def vQ41_104 : Nat :=
  sevenBlock! Q 2007 17 4 1 104 3 0

private theorem qQ41_104 : Dense.pack (Q.drop 104) 2007 17 4 1 0 = vQ41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ41_96 : Nat :=
  sevenBlock! Q 2007 17 4 1 96 8 vQ41_104

private theorem pQ41_96 :
    Dense.pack ((Q.drop 96).take 8) 2007 17 4 1 vQ41_104 = vQ41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_96 : Dense.pack (Q.drop 96) 2007 17 4 1 0 = vQ41_96 :=
  Dense.suffix (start := 96) (count := 8) qQ41_104 pQ41_96

private noncomputable def vQ41_88 : Nat :=
  sevenBlock! Q 2007 17 4 1 88 8 vQ41_96

private theorem pQ41_88 :
    Dense.pack ((Q.drop 88).take 8) 2007 17 4 1 vQ41_96 = vQ41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_88 : Dense.pack (Q.drop 88) 2007 17 4 1 0 = vQ41_88 :=
  Dense.suffix (start := 88) (count := 8) qQ41_96 pQ41_88

private noncomputable def vQ41_80 : Nat :=
  sevenBlock! Q 2007 17 4 1 80 8 vQ41_88

private theorem pQ41_80 :
    Dense.pack ((Q.drop 80).take 8) 2007 17 4 1 vQ41_88 = vQ41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_80 : Dense.pack (Q.drop 80) 2007 17 4 1 0 = vQ41_80 :=
  Dense.suffix (start := 80) (count := 8) qQ41_88 pQ41_80

private noncomputable def vQ41_72 : Nat :=
  sevenBlock! Q 2007 17 4 1 72 8 vQ41_80

private theorem pQ41_72 :
    Dense.pack ((Q.drop 72).take 8) 2007 17 4 1 vQ41_80 = vQ41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_72 : Dense.pack (Q.drop 72) 2007 17 4 1 0 = vQ41_72 :=
  Dense.suffix (start := 72) (count := 8) qQ41_80 pQ41_72

private noncomputable def vQ41_64 : Nat :=
  sevenBlock! Q 2007 17 4 1 64 8 vQ41_72

private theorem pQ41_64 :
    Dense.pack ((Q.drop 64).take 8) 2007 17 4 1 vQ41_72 = vQ41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_64 : Dense.pack (Q.drop 64) 2007 17 4 1 0 = vQ41_64 :=
  Dense.suffix (start := 64) (count := 8) qQ41_72 pQ41_64

private noncomputable def vQ41_56 : Nat :=
  sevenBlock! Q 2007 17 4 1 56 8 vQ41_64

private theorem pQ41_56 :
    Dense.pack ((Q.drop 56).take 8) 2007 17 4 1 vQ41_64 = vQ41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_56 : Dense.pack (Q.drop 56) 2007 17 4 1 0 = vQ41_56 :=
  Dense.suffix (start := 56) (count := 8) qQ41_64 pQ41_56

private noncomputable def vQ41_48 : Nat :=
  sevenBlock! Q 2007 17 4 1 48 8 vQ41_56

private theorem pQ41_48 :
    Dense.pack ((Q.drop 48).take 8) 2007 17 4 1 vQ41_56 = vQ41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_48 : Dense.pack (Q.drop 48) 2007 17 4 1 0 = vQ41_48 :=
  Dense.suffix (start := 48) (count := 8) qQ41_56 pQ41_48

private noncomputable def vQ41_40 : Nat :=
  sevenBlock! Q 2007 17 4 1 40 8 vQ41_48

private theorem pQ41_40 :
    Dense.pack ((Q.drop 40).take 8) 2007 17 4 1 vQ41_48 = vQ41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_40 : Dense.pack (Q.drop 40) 2007 17 4 1 0 = vQ41_40 :=
  Dense.suffix (start := 40) (count := 8) qQ41_48 pQ41_40

private noncomputable def vQ41_32 : Nat :=
  sevenBlock! Q 2007 17 4 1 32 8 vQ41_40

private theorem pQ41_32 :
    Dense.pack ((Q.drop 32).take 8) 2007 17 4 1 vQ41_40 = vQ41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_32 : Dense.pack (Q.drop 32) 2007 17 4 1 0 = vQ41_32 :=
  Dense.suffix (start := 32) (count := 8) qQ41_40 pQ41_32

private noncomputable def vQ41_24 : Nat :=
  sevenBlock! Q 2007 17 4 1 24 8 vQ41_32

private theorem pQ41_24 :
    Dense.pack ((Q.drop 24).take 8) 2007 17 4 1 vQ41_32 = vQ41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_24 : Dense.pack (Q.drop 24) 2007 17 4 1 0 = vQ41_24 :=
  Dense.suffix (start := 24) (count := 8) qQ41_32 pQ41_24

private noncomputable def vQ41_16 : Nat :=
  sevenBlock! Q 2007 17 4 1 16 8 vQ41_24

private theorem pQ41_16 :
    Dense.pack ((Q.drop 16).take 8) 2007 17 4 1 vQ41_24 = vQ41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_16 : Dense.pack (Q.drop 16) 2007 17 4 1 0 = vQ41_16 :=
  Dense.suffix (start := 16) (count := 8) qQ41_24 pQ41_16

private noncomputable def vQ41_8 : Nat :=
  sevenBlock! Q 2007 17 4 1 8 8 vQ41_16

private theorem pQ41_8 :
    Dense.pack ((Q.drop 8).take 8) 2007 17 4 1 vQ41_16 = vQ41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_8 : Dense.pack (Q.drop 8) 2007 17 4 1 0 = vQ41_8 :=
  Dense.suffix (start := 8) (count := 8) qQ41_16 pQ41_8

private theorem pQ41_0 : Dense.pack (Q.take 8) 2007 17 4 1 vQ41_8 = vP41_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_0 : Dense.pack Q 2007 17 4 1 0 = vP41_0 :=
  Dense.first (count := 8) qQ41_8 pQ41_0

theorem joinedB41 : Dense.widePack P 2007 17 4 1 0 = Dense.widePack Q 2007 17 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP41_0.trans qQ41_0.symm

private noncomputable def vP42_104 : Nat :=
  sevenBlock! P 2007 19 4 2 104 3 0

private theorem qP42_104 : Dense.pack (P.drop 104) 2007 19 4 2 0 = vP42_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP42_96 : Nat :=
  sevenBlock! P 2007 19 4 2 96 8 vP42_104

private theorem pP42_96 :
    Dense.pack ((P.drop 96).take 8) 2007 19 4 2 vP42_104 = vP42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_96 : Dense.pack (P.drop 96) 2007 19 4 2 0 = vP42_96 :=
  Dense.suffix (start := 96) (count := 8) qP42_104 pP42_96

private noncomputable def vP42_88 : Nat :=
  sevenBlock! P 2007 19 4 2 88 8 vP42_96

private theorem pP42_88 :
    Dense.pack ((P.drop 88).take 8) 2007 19 4 2 vP42_96 = vP42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_88 : Dense.pack (P.drop 88) 2007 19 4 2 0 = vP42_88 :=
  Dense.suffix (start := 88) (count := 8) qP42_96 pP42_88

private noncomputable def vP42_80 : Nat :=
  sevenBlock! P 2007 19 4 2 80 8 vP42_88

private theorem pP42_80 :
    Dense.pack ((P.drop 80).take 8) 2007 19 4 2 vP42_88 = vP42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_80 : Dense.pack (P.drop 80) 2007 19 4 2 0 = vP42_80 :=
  Dense.suffix (start := 80) (count := 8) qP42_88 pP42_80

private noncomputable def vP42_72 : Nat :=
  sevenBlock! P 2007 19 4 2 72 8 vP42_80

private theorem pP42_72 :
    Dense.pack ((P.drop 72).take 8) 2007 19 4 2 vP42_80 = vP42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_72 : Dense.pack (P.drop 72) 2007 19 4 2 0 = vP42_72 :=
  Dense.suffix (start := 72) (count := 8) qP42_80 pP42_72

private noncomputable def vP42_64 : Nat :=
  sevenBlock! P 2007 19 4 2 64 8 vP42_72

private theorem pP42_64 :
    Dense.pack ((P.drop 64).take 8) 2007 19 4 2 vP42_72 = vP42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_64 : Dense.pack (P.drop 64) 2007 19 4 2 0 = vP42_64 :=
  Dense.suffix (start := 64) (count := 8) qP42_72 pP42_64

private noncomputable def vP42_56 : Nat :=
  sevenBlock! P 2007 19 4 2 56 8 vP42_64

private theorem pP42_56 :
    Dense.pack ((P.drop 56).take 8) 2007 19 4 2 vP42_64 = vP42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_56 : Dense.pack (P.drop 56) 2007 19 4 2 0 = vP42_56 :=
  Dense.suffix (start := 56) (count := 8) qP42_64 pP42_56

private noncomputable def vP42_48 : Nat :=
  sevenBlock! P 2007 19 4 2 48 8 vP42_56

private theorem pP42_48 :
    Dense.pack ((P.drop 48).take 8) 2007 19 4 2 vP42_56 = vP42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_48 : Dense.pack (P.drop 48) 2007 19 4 2 0 = vP42_48 :=
  Dense.suffix (start := 48) (count := 8) qP42_56 pP42_48

private noncomputable def vP42_40 : Nat :=
  sevenBlock! P 2007 19 4 2 40 8 vP42_48

private theorem pP42_40 :
    Dense.pack ((P.drop 40).take 8) 2007 19 4 2 vP42_48 = vP42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_40 : Dense.pack (P.drop 40) 2007 19 4 2 0 = vP42_40 :=
  Dense.suffix (start := 40) (count := 8) qP42_48 pP42_40

private noncomputable def vP42_32 : Nat :=
  sevenBlock! P 2007 19 4 2 32 8 vP42_40

private theorem pP42_32 :
    Dense.pack ((P.drop 32).take 8) 2007 19 4 2 vP42_40 = vP42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_32 : Dense.pack (P.drop 32) 2007 19 4 2 0 = vP42_32 :=
  Dense.suffix (start := 32) (count := 8) qP42_40 pP42_32

private noncomputable def vP42_24 : Nat :=
  sevenBlock! P 2007 19 4 2 24 8 vP42_32

private theorem pP42_24 :
    Dense.pack ((P.drop 24).take 8) 2007 19 4 2 vP42_32 = vP42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_24 : Dense.pack (P.drop 24) 2007 19 4 2 0 = vP42_24 :=
  Dense.suffix (start := 24) (count := 8) qP42_32 pP42_24

private noncomputable def vP42_16 : Nat :=
  sevenBlock! P 2007 19 4 2 16 8 vP42_24

private theorem pP42_16 :
    Dense.pack ((P.drop 16).take 8) 2007 19 4 2 vP42_24 = vP42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_16 : Dense.pack (P.drop 16) 2007 19 4 2 0 = vP42_16 :=
  Dense.suffix (start := 16) (count := 8) qP42_24 pP42_16

private noncomputable def vP42_8 : Nat :=
  sevenBlock! P 2007 19 4 2 8 8 vP42_16

private theorem pP42_8 :
    Dense.pack ((P.drop 8).take 8) 2007 19 4 2 vP42_16 = vP42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_8 : Dense.pack (P.drop 8) 2007 19 4 2 0 = vP42_8 :=
  Dense.suffix (start := 8) (count := 8) qP42_16 pP42_8

private noncomputable def vP42_0 : Nat :=
  sevenBlock! P 2007 19 4 2 0 8 vP42_8

private theorem pP42_0 : Dense.pack (P.take 8) 2007 19 4 2 vP42_8 = vP42_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_0 : Dense.pack P 2007 19 4 2 0 = vP42_0 :=
  Dense.first (count := 8) qP42_8 pP42_0

private noncomputable def vQ42_104 : Nat :=
  sevenBlock! Q 2007 19 4 2 104 3 0

private theorem qQ42_104 : Dense.pack (Q.drop 104) 2007 19 4 2 0 = vQ42_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ42_96 : Nat :=
  sevenBlock! Q 2007 19 4 2 96 8 vQ42_104

private theorem pQ42_96 :
    Dense.pack ((Q.drop 96).take 8) 2007 19 4 2 vQ42_104 = vQ42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_96 : Dense.pack (Q.drop 96) 2007 19 4 2 0 = vQ42_96 :=
  Dense.suffix (start := 96) (count := 8) qQ42_104 pQ42_96

private noncomputable def vQ42_88 : Nat :=
  sevenBlock! Q 2007 19 4 2 88 8 vQ42_96

private theorem pQ42_88 :
    Dense.pack ((Q.drop 88).take 8) 2007 19 4 2 vQ42_96 = vQ42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_88 : Dense.pack (Q.drop 88) 2007 19 4 2 0 = vQ42_88 :=
  Dense.suffix (start := 88) (count := 8) qQ42_96 pQ42_88

private noncomputable def vQ42_80 : Nat :=
  sevenBlock! Q 2007 19 4 2 80 8 vQ42_88

private theorem pQ42_80 :
    Dense.pack ((Q.drop 80).take 8) 2007 19 4 2 vQ42_88 = vQ42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_80 : Dense.pack (Q.drop 80) 2007 19 4 2 0 = vQ42_80 :=
  Dense.suffix (start := 80) (count := 8) qQ42_88 pQ42_80

private noncomputable def vQ42_72 : Nat :=
  sevenBlock! Q 2007 19 4 2 72 8 vQ42_80

private theorem pQ42_72 :
    Dense.pack ((Q.drop 72).take 8) 2007 19 4 2 vQ42_80 = vQ42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_72 : Dense.pack (Q.drop 72) 2007 19 4 2 0 = vQ42_72 :=
  Dense.suffix (start := 72) (count := 8) qQ42_80 pQ42_72

private noncomputable def vQ42_64 : Nat :=
  sevenBlock! Q 2007 19 4 2 64 8 vQ42_72

private theorem pQ42_64 :
    Dense.pack ((Q.drop 64).take 8) 2007 19 4 2 vQ42_72 = vQ42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_64 : Dense.pack (Q.drop 64) 2007 19 4 2 0 = vQ42_64 :=
  Dense.suffix (start := 64) (count := 8) qQ42_72 pQ42_64

private noncomputable def vQ42_56 : Nat :=
  sevenBlock! Q 2007 19 4 2 56 8 vQ42_64

private theorem pQ42_56 :
    Dense.pack ((Q.drop 56).take 8) 2007 19 4 2 vQ42_64 = vQ42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_56 : Dense.pack (Q.drop 56) 2007 19 4 2 0 = vQ42_56 :=
  Dense.suffix (start := 56) (count := 8) qQ42_64 pQ42_56

private noncomputable def vQ42_48 : Nat :=
  sevenBlock! Q 2007 19 4 2 48 8 vQ42_56

private theorem pQ42_48 :
    Dense.pack ((Q.drop 48).take 8) 2007 19 4 2 vQ42_56 = vQ42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_48 : Dense.pack (Q.drop 48) 2007 19 4 2 0 = vQ42_48 :=
  Dense.suffix (start := 48) (count := 8) qQ42_56 pQ42_48

private noncomputable def vQ42_40 : Nat :=
  sevenBlock! Q 2007 19 4 2 40 8 vQ42_48

private theorem pQ42_40 :
    Dense.pack ((Q.drop 40).take 8) 2007 19 4 2 vQ42_48 = vQ42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_40 : Dense.pack (Q.drop 40) 2007 19 4 2 0 = vQ42_40 :=
  Dense.suffix (start := 40) (count := 8) qQ42_48 pQ42_40

private noncomputable def vQ42_32 : Nat :=
  sevenBlock! Q 2007 19 4 2 32 8 vQ42_40

private theorem pQ42_32 :
    Dense.pack ((Q.drop 32).take 8) 2007 19 4 2 vQ42_40 = vQ42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_32 : Dense.pack (Q.drop 32) 2007 19 4 2 0 = vQ42_32 :=
  Dense.suffix (start := 32) (count := 8) qQ42_40 pQ42_32

private noncomputable def vQ42_24 : Nat :=
  sevenBlock! Q 2007 19 4 2 24 8 vQ42_32

private theorem pQ42_24 :
    Dense.pack ((Q.drop 24).take 8) 2007 19 4 2 vQ42_32 = vQ42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_24 : Dense.pack (Q.drop 24) 2007 19 4 2 0 = vQ42_24 :=
  Dense.suffix (start := 24) (count := 8) qQ42_32 pQ42_24

private noncomputable def vQ42_16 : Nat :=
  sevenBlock! Q 2007 19 4 2 16 8 vQ42_24

private theorem pQ42_16 :
    Dense.pack ((Q.drop 16).take 8) 2007 19 4 2 vQ42_24 = vQ42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_16 : Dense.pack (Q.drop 16) 2007 19 4 2 0 = vQ42_16 :=
  Dense.suffix (start := 16) (count := 8) qQ42_24 pQ42_16

private noncomputable def vQ42_8 : Nat :=
  sevenBlock! Q 2007 19 4 2 8 8 vQ42_16

private theorem pQ42_8 :
    Dense.pack ((Q.drop 8).take 8) 2007 19 4 2 vQ42_16 = vQ42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_8 : Dense.pack (Q.drop 8) 2007 19 4 2 0 = vQ42_8 :=
  Dense.suffix (start := 8) (count := 8) qQ42_16 pQ42_8

private theorem pQ42_0 : Dense.pack (Q.take 8) 2007 19 4 2 vQ42_8 = vP42_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_0 : Dense.pack Q 2007 19 4 2 0 = vP42_0 :=
  Dense.first (count := 8) qQ42_8 pQ42_0

theorem joinedB42 : Dense.widePack P 2007 19 4 2 0 = Dense.widePack Q 2007 19 4 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP42_0.trans qQ42_0.symm

private noncomputable def vP43_104 : Nat :=
  sevenBlock! P 2007 26 4 3 104 3 0

private theorem qP43_104 : Dense.pack (P.drop 104) 2007 26 4 3 0 = vP43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP43_96 : Nat :=
  sevenBlock! P 2007 26 4 3 96 8 vP43_104

private theorem pP43_96 :
    Dense.pack ((P.drop 96).take 8) 2007 26 4 3 vP43_104 = vP43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_96 : Dense.pack (P.drop 96) 2007 26 4 3 0 = vP43_96 :=
  Dense.suffix (start := 96) (count := 8) qP43_104 pP43_96

private noncomputable def vP43_88 : Nat :=
  sevenBlock! P 2007 26 4 3 88 8 vP43_96

private theorem pP43_88 :
    Dense.pack ((P.drop 88).take 8) 2007 26 4 3 vP43_96 = vP43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_88 : Dense.pack (P.drop 88) 2007 26 4 3 0 = vP43_88 :=
  Dense.suffix (start := 88) (count := 8) qP43_96 pP43_88

private noncomputable def vP43_80 : Nat :=
  sevenBlock! P 2007 26 4 3 80 8 vP43_88

private theorem pP43_80 :
    Dense.pack ((P.drop 80).take 8) 2007 26 4 3 vP43_88 = vP43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_80 : Dense.pack (P.drop 80) 2007 26 4 3 0 = vP43_80 :=
  Dense.suffix (start := 80) (count := 8) qP43_88 pP43_80

private noncomputable def vP43_72 : Nat :=
  sevenBlock! P 2007 26 4 3 72 8 vP43_80

private theorem pP43_72 :
    Dense.pack ((P.drop 72).take 8) 2007 26 4 3 vP43_80 = vP43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_72 : Dense.pack (P.drop 72) 2007 26 4 3 0 = vP43_72 :=
  Dense.suffix (start := 72) (count := 8) qP43_80 pP43_72

private noncomputable def vP43_64 : Nat :=
  sevenBlock! P 2007 26 4 3 64 8 vP43_72

private theorem pP43_64 :
    Dense.pack ((P.drop 64).take 8) 2007 26 4 3 vP43_72 = vP43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_64 : Dense.pack (P.drop 64) 2007 26 4 3 0 = vP43_64 :=
  Dense.suffix (start := 64) (count := 8) qP43_72 pP43_64

private noncomputable def vP43_56 : Nat :=
  sevenBlock! P 2007 26 4 3 56 8 vP43_64

private theorem pP43_56 :
    Dense.pack ((P.drop 56).take 8) 2007 26 4 3 vP43_64 = vP43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_56 : Dense.pack (P.drop 56) 2007 26 4 3 0 = vP43_56 :=
  Dense.suffix (start := 56) (count := 8) qP43_64 pP43_56

private noncomputable def vP43_48 : Nat :=
  sevenBlock! P 2007 26 4 3 48 8 vP43_56

private theorem pP43_48 :
    Dense.pack ((P.drop 48).take 8) 2007 26 4 3 vP43_56 = vP43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_48 : Dense.pack (P.drop 48) 2007 26 4 3 0 = vP43_48 :=
  Dense.suffix (start := 48) (count := 8) qP43_56 pP43_48

private noncomputable def vP43_40 : Nat :=
  sevenBlock! P 2007 26 4 3 40 8 vP43_48

private theorem pP43_40 :
    Dense.pack ((P.drop 40).take 8) 2007 26 4 3 vP43_48 = vP43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_40 : Dense.pack (P.drop 40) 2007 26 4 3 0 = vP43_40 :=
  Dense.suffix (start := 40) (count := 8) qP43_48 pP43_40

private noncomputable def vP43_32 : Nat :=
  sevenBlock! P 2007 26 4 3 32 8 vP43_40

private theorem pP43_32 :
    Dense.pack ((P.drop 32).take 8) 2007 26 4 3 vP43_40 = vP43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_32 : Dense.pack (P.drop 32) 2007 26 4 3 0 = vP43_32 :=
  Dense.suffix (start := 32) (count := 8) qP43_40 pP43_32

private noncomputable def vP43_24 : Nat :=
  sevenBlock! P 2007 26 4 3 24 8 vP43_32

private theorem pP43_24 :
    Dense.pack ((P.drop 24).take 8) 2007 26 4 3 vP43_32 = vP43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_24 : Dense.pack (P.drop 24) 2007 26 4 3 0 = vP43_24 :=
  Dense.suffix (start := 24) (count := 8) qP43_32 pP43_24

private noncomputable def vP43_16 : Nat :=
  sevenBlock! P 2007 26 4 3 16 8 vP43_24

private theorem pP43_16 :
    Dense.pack ((P.drop 16).take 8) 2007 26 4 3 vP43_24 = vP43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_16 : Dense.pack (P.drop 16) 2007 26 4 3 0 = vP43_16 :=
  Dense.suffix (start := 16) (count := 8) qP43_24 pP43_16

private noncomputable def vP43_8 : Nat :=
  sevenBlock! P 2007 26 4 3 8 8 vP43_16

private theorem pP43_8 :
    Dense.pack ((P.drop 8).take 8) 2007 26 4 3 vP43_16 = vP43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_8 : Dense.pack (P.drop 8) 2007 26 4 3 0 = vP43_8 :=
  Dense.suffix (start := 8) (count := 8) qP43_16 pP43_8

private noncomputable def vP43_0 : Nat :=
  sevenBlock! P 2007 26 4 3 0 8 vP43_8

private theorem pP43_0 : Dense.pack (P.take 8) 2007 26 4 3 vP43_8 = vP43_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_0 : Dense.pack P 2007 26 4 3 0 = vP43_0 :=
  Dense.first (count := 8) qP43_8 pP43_0

private noncomputable def vQ43_104 : Nat :=
  sevenBlock! Q 2007 26 4 3 104 3 0

private theorem qQ43_104 : Dense.pack (Q.drop 104) 2007 26 4 3 0 = vQ43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ43_96 : Nat :=
  sevenBlock! Q 2007 26 4 3 96 8 vQ43_104

private theorem pQ43_96 :
    Dense.pack ((Q.drop 96).take 8) 2007 26 4 3 vQ43_104 = vQ43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_96 : Dense.pack (Q.drop 96) 2007 26 4 3 0 = vQ43_96 :=
  Dense.suffix (start := 96) (count := 8) qQ43_104 pQ43_96

private noncomputable def vQ43_88 : Nat :=
  sevenBlock! Q 2007 26 4 3 88 8 vQ43_96

private theorem pQ43_88 :
    Dense.pack ((Q.drop 88).take 8) 2007 26 4 3 vQ43_96 = vQ43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_88 : Dense.pack (Q.drop 88) 2007 26 4 3 0 = vQ43_88 :=
  Dense.suffix (start := 88) (count := 8) qQ43_96 pQ43_88

private noncomputable def vQ43_80 : Nat :=
  sevenBlock! Q 2007 26 4 3 80 8 vQ43_88

private theorem pQ43_80 :
    Dense.pack ((Q.drop 80).take 8) 2007 26 4 3 vQ43_88 = vQ43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_80 : Dense.pack (Q.drop 80) 2007 26 4 3 0 = vQ43_80 :=
  Dense.suffix (start := 80) (count := 8) qQ43_88 pQ43_80

private noncomputable def vQ43_72 : Nat :=
  sevenBlock! Q 2007 26 4 3 72 8 vQ43_80

private theorem pQ43_72 :
    Dense.pack ((Q.drop 72).take 8) 2007 26 4 3 vQ43_80 = vQ43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_72 : Dense.pack (Q.drop 72) 2007 26 4 3 0 = vQ43_72 :=
  Dense.suffix (start := 72) (count := 8) qQ43_80 pQ43_72

private noncomputable def vQ43_64 : Nat :=
  sevenBlock! Q 2007 26 4 3 64 8 vQ43_72

private theorem pQ43_64 :
    Dense.pack ((Q.drop 64).take 8) 2007 26 4 3 vQ43_72 = vQ43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_64 : Dense.pack (Q.drop 64) 2007 26 4 3 0 = vQ43_64 :=
  Dense.suffix (start := 64) (count := 8) qQ43_72 pQ43_64

private noncomputable def vQ43_56 : Nat :=
  sevenBlock! Q 2007 26 4 3 56 8 vQ43_64

private theorem pQ43_56 :
    Dense.pack ((Q.drop 56).take 8) 2007 26 4 3 vQ43_64 = vQ43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_56 : Dense.pack (Q.drop 56) 2007 26 4 3 0 = vQ43_56 :=
  Dense.suffix (start := 56) (count := 8) qQ43_64 pQ43_56

private noncomputable def vQ43_48 : Nat :=
  sevenBlock! Q 2007 26 4 3 48 8 vQ43_56

private theorem pQ43_48 :
    Dense.pack ((Q.drop 48).take 8) 2007 26 4 3 vQ43_56 = vQ43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_48 : Dense.pack (Q.drop 48) 2007 26 4 3 0 = vQ43_48 :=
  Dense.suffix (start := 48) (count := 8) qQ43_56 pQ43_48

private noncomputable def vQ43_40 : Nat :=
  sevenBlock! Q 2007 26 4 3 40 8 vQ43_48

private theorem pQ43_40 :
    Dense.pack ((Q.drop 40).take 8) 2007 26 4 3 vQ43_48 = vQ43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_40 : Dense.pack (Q.drop 40) 2007 26 4 3 0 = vQ43_40 :=
  Dense.suffix (start := 40) (count := 8) qQ43_48 pQ43_40

private noncomputable def vQ43_32 : Nat :=
  sevenBlock! Q 2007 26 4 3 32 8 vQ43_40

private theorem pQ43_32 :
    Dense.pack ((Q.drop 32).take 8) 2007 26 4 3 vQ43_40 = vQ43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_32 : Dense.pack (Q.drop 32) 2007 26 4 3 0 = vQ43_32 :=
  Dense.suffix (start := 32) (count := 8) qQ43_40 pQ43_32

private noncomputable def vQ43_24 : Nat :=
  sevenBlock! Q 2007 26 4 3 24 8 vQ43_32

private theorem pQ43_24 :
    Dense.pack ((Q.drop 24).take 8) 2007 26 4 3 vQ43_32 = vQ43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_24 : Dense.pack (Q.drop 24) 2007 26 4 3 0 = vQ43_24 :=
  Dense.suffix (start := 24) (count := 8) qQ43_32 pQ43_24

private noncomputable def vQ43_16 : Nat :=
  sevenBlock! Q 2007 26 4 3 16 8 vQ43_24

private theorem pQ43_16 :
    Dense.pack ((Q.drop 16).take 8) 2007 26 4 3 vQ43_24 = vQ43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_16 : Dense.pack (Q.drop 16) 2007 26 4 3 0 = vQ43_16 :=
  Dense.suffix (start := 16) (count := 8) qQ43_24 pQ43_16

private noncomputable def vQ43_8 : Nat :=
  sevenBlock! Q 2007 26 4 3 8 8 vQ43_16

private theorem pQ43_8 :
    Dense.pack ((Q.drop 8).take 8) 2007 26 4 3 vQ43_16 = vQ43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_8 : Dense.pack (Q.drop 8) 2007 26 4 3 0 = vQ43_8 :=
  Dense.suffix (start := 8) (count := 8) qQ43_16 pQ43_8

private theorem pQ43_0 : Dense.pack (Q.take 8) 2007 26 4 3 vQ43_8 = vP43_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_0 : Dense.pack Q 2007 26 4 3 0 = vP43_0 :=
  Dense.first (count := 8) qQ43_8 pQ43_0

theorem joinedB43 : Dense.widePack P 2007 26 4 3 0 = Dense.widePack Q 2007 26 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP43_0.trans qQ43_0.symm

private noncomputable def vP50_104 : Nat :=
  sevenBlock! P 2007 11 5 0 104 3 0

private theorem qP50_104 : Dense.pack (P.drop 104) 2007 11 5 0 0 = vP50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP50_96 : Nat :=
  sevenBlock! P 2007 11 5 0 96 8 vP50_104

private theorem pP50_96 :
    Dense.pack ((P.drop 96).take 8) 2007 11 5 0 vP50_104 = vP50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_96 : Dense.pack (P.drop 96) 2007 11 5 0 0 = vP50_96 :=
  Dense.suffix (start := 96) (count := 8) qP50_104 pP50_96

private noncomputable def vP50_88 : Nat :=
  sevenBlock! P 2007 11 5 0 88 8 vP50_96

private theorem pP50_88 :
    Dense.pack ((P.drop 88).take 8) 2007 11 5 0 vP50_96 = vP50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_88 : Dense.pack (P.drop 88) 2007 11 5 0 0 = vP50_88 :=
  Dense.suffix (start := 88) (count := 8) qP50_96 pP50_88

private noncomputable def vP50_80 : Nat :=
  sevenBlock! P 2007 11 5 0 80 8 vP50_88

private theorem pP50_80 :
    Dense.pack ((P.drop 80).take 8) 2007 11 5 0 vP50_88 = vP50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_80 : Dense.pack (P.drop 80) 2007 11 5 0 0 = vP50_80 :=
  Dense.suffix (start := 80) (count := 8) qP50_88 pP50_80

private noncomputable def vP50_72 : Nat :=
  sevenBlock! P 2007 11 5 0 72 8 vP50_80

private theorem pP50_72 :
    Dense.pack ((P.drop 72).take 8) 2007 11 5 0 vP50_80 = vP50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_72 : Dense.pack (P.drop 72) 2007 11 5 0 0 = vP50_72 :=
  Dense.suffix (start := 72) (count := 8) qP50_80 pP50_72

private noncomputable def vP50_64 : Nat :=
  sevenBlock! P 2007 11 5 0 64 8 vP50_72

private theorem pP50_64 :
    Dense.pack ((P.drop 64).take 8) 2007 11 5 0 vP50_72 = vP50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_64 : Dense.pack (P.drop 64) 2007 11 5 0 0 = vP50_64 :=
  Dense.suffix (start := 64) (count := 8) qP50_72 pP50_64

private noncomputable def vP50_56 : Nat :=
  sevenBlock! P 2007 11 5 0 56 8 vP50_64

private theorem pP50_56 :
    Dense.pack ((P.drop 56).take 8) 2007 11 5 0 vP50_64 = vP50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_56 : Dense.pack (P.drop 56) 2007 11 5 0 0 = vP50_56 :=
  Dense.suffix (start := 56) (count := 8) qP50_64 pP50_56

private noncomputable def vP50_48 : Nat :=
  sevenBlock! P 2007 11 5 0 48 8 vP50_56

private theorem pP50_48 :
    Dense.pack ((P.drop 48).take 8) 2007 11 5 0 vP50_56 = vP50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_48 : Dense.pack (P.drop 48) 2007 11 5 0 0 = vP50_48 :=
  Dense.suffix (start := 48) (count := 8) qP50_56 pP50_48

private noncomputable def vP50_40 : Nat :=
  sevenBlock! P 2007 11 5 0 40 8 vP50_48

private theorem pP50_40 :
    Dense.pack ((P.drop 40).take 8) 2007 11 5 0 vP50_48 = vP50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_40 : Dense.pack (P.drop 40) 2007 11 5 0 0 = vP50_40 :=
  Dense.suffix (start := 40) (count := 8) qP50_48 pP50_40

private noncomputable def vP50_32 : Nat :=
  sevenBlock! P 2007 11 5 0 32 8 vP50_40

private theorem pP50_32 :
    Dense.pack ((P.drop 32).take 8) 2007 11 5 0 vP50_40 = vP50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_32 : Dense.pack (P.drop 32) 2007 11 5 0 0 = vP50_32 :=
  Dense.suffix (start := 32) (count := 8) qP50_40 pP50_32

private noncomputable def vP50_24 : Nat :=
  sevenBlock! P 2007 11 5 0 24 8 vP50_32

private theorem pP50_24 :
    Dense.pack ((P.drop 24).take 8) 2007 11 5 0 vP50_32 = vP50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_24 : Dense.pack (P.drop 24) 2007 11 5 0 0 = vP50_24 :=
  Dense.suffix (start := 24) (count := 8) qP50_32 pP50_24

private noncomputable def vP50_16 : Nat :=
  sevenBlock! P 2007 11 5 0 16 8 vP50_24

private theorem pP50_16 :
    Dense.pack ((P.drop 16).take 8) 2007 11 5 0 vP50_24 = vP50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_16 : Dense.pack (P.drop 16) 2007 11 5 0 0 = vP50_16 :=
  Dense.suffix (start := 16) (count := 8) qP50_24 pP50_16

private noncomputable def vP50_8 : Nat :=
  sevenBlock! P 2007 11 5 0 8 8 vP50_16

private theorem pP50_8 :
    Dense.pack ((P.drop 8).take 8) 2007 11 5 0 vP50_16 = vP50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_8 : Dense.pack (P.drop 8) 2007 11 5 0 0 = vP50_8 :=
  Dense.suffix (start := 8) (count := 8) qP50_16 pP50_8

private noncomputable def vP50_0 : Nat :=
  sevenBlock! P 2007 11 5 0 0 8 vP50_8

private theorem pP50_0 : Dense.pack (P.take 8) 2007 11 5 0 vP50_8 = vP50_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_0 : Dense.pack P 2007 11 5 0 0 = vP50_0 :=
  Dense.first (count := 8) qP50_8 pP50_0

private noncomputable def vQ50_104 : Nat :=
  sevenBlock! Q 2007 11 5 0 104 3 0

private theorem qQ50_104 : Dense.pack (Q.drop 104) 2007 11 5 0 0 = vQ50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ50_96 : Nat :=
  sevenBlock! Q 2007 11 5 0 96 8 vQ50_104

private theorem pQ50_96 :
    Dense.pack ((Q.drop 96).take 8) 2007 11 5 0 vQ50_104 = vQ50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_96 : Dense.pack (Q.drop 96) 2007 11 5 0 0 = vQ50_96 :=
  Dense.suffix (start := 96) (count := 8) qQ50_104 pQ50_96

private noncomputable def vQ50_88 : Nat :=
  sevenBlock! Q 2007 11 5 0 88 8 vQ50_96

private theorem pQ50_88 :
    Dense.pack ((Q.drop 88).take 8) 2007 11 5 0 vQ50_96 = vQ50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_88 : Dense.pack (Q.drop 88) 2007 11 5 0 0 = vQ50_88 :=
  Dense.suffix (start := 88) (count := 8) qQ50_96 pQ50_88

private noncomputable def vQ50_80 : Nat :=
  sevenBlock! Q 2007 11 5 0 80 8 vQ50_88

private theorem pQ50_80 :
    Dense.pack ((Q.drop 80).take 8) 2007 11 5 0 vQ50_88 = vQ50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_80 : Dense.pack (Q.drop 80) 2007 11 5 0 0 = vQ50_80 :=
  Dense.suffix (start := 80) (count := 8) qQ50_88 pQ50_80

private noncomputable def vQ50_72 : Nat :=
  sevenBlock! Q 2007 11 5 0 72 8 vQ50_80

private theorem pQ50_72 :
    Dense.pack ((Q.drop 72).take 8) 2007 11 5 0 vQ50_80 = vQ50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_72 : Dense.pack (Q.drop 72) 2007 11 5 0 0 = vQ50_72 :=
  Dense.suffix (start := 72) (count := 8) qQ50_80 pQ50_72

private noncomputable def vQ50_64 : Nat :=
  sevenBlock! Q 2007 11 5 0 64 8 vQ50_72

private theorem pQ50_64 :
    Dense.pack ((Q.drop 64).take 8) 2007 11 5 0 vQ50_72 = vQ50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_64 : Dense.pack (Q.drop 64) 2007 11 5 0 0 = vQ50_64 :=
  Dense.suffix (start := 64) (count := 8) qQ50_72 pQ50_64

private noncomputable def vQ50_56 : Nat :=
  sevenBlock! Q 2007 11 5 0 56 8 vQ50_64

private theorem pQ50_56 :
    Dense.pack ((Q.drop 56).take 8) 2007 11 5 0 vQ50_64 = vQ50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_56 : Dense.pack (Q.drop 56) 2007 11 5 0 0 = vQ50_56 :=
  Dense.suffix (start := 56) (count := 8) qQ50_64 pQ50_56

private noncomputable def vQ50_48 : Nat :=
  sevenBlock! Q 2007 11 5 0 48 8 vQ50_56

private theorem pQ50_48 :
    Dense.pack ((Q.drop 48).take 8) 2007 11 5 0 vQ50_56 = vQ50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_48 : Dense.pack (Q.drop 48) 2007 11 5 0 0 = vQ50_48 :=
  Dense.suffix (start := 48) (count := 8) qQ50_56 pQ50_48

private noncomputable def vQ50_40 : Nat :=
  sevenBlock! Q 2007 11 5 0 40 8 vQ50_48

private theorem pQ50_40 :
    Dense.pack ((Q.drop 40).take 8) 2007 11 5 0 vQ50_48 = vQ50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_40 : Dense.pack (Q.drop 40) 2007 11 5 0 0 = vQ50_40 :=
  Dense.suffix (start := 40) (count := 8) qQ50_48 pQ50_40

private noncomputable def vQ50_32 : Nat :=
  sevenBlock! Q 2007 11 5 0 32 8 vQ50_40

private theorem pQ50_32 :
    Dense.pack ((Q.drop 32).take 8) 2007 11 5 0 vQ50_40 = vQ50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_32 : Dense.pack (Q.drop 32) 2007 11 5 0 0 = vQ50_32 :=
  Dense.suffix (start := 32) (count := 8) qQ50_40 pQ50_32

private noncomputable def vQ50_24 : Nat :=
  sevenBlock! Q 2007 11 5 0 24 8 vQ50_32

private theorem pQ50_24 :
    Dense.pack ((Q.drop 24).take 8) 2007 11 5 0 vQ50_32 = vQ50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_24 : Dense.pack (Q.drop 24) 2007 11 5 0 0 = vQ50_24 :=
  Dense.suffix (start := 24) (count := 8) qQ50_32 pQ50_24

private noncomputable def vQ50_16 : Nat :=
  sevenBlock! Q 2007 11 5 0 16 8 vQ50_24

private theorem pQ50_16 :
    Dense.pack ((Q.drop 16).take 8) 2007 11 5 0 vQ50_24 = vQ50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_16 : Dense.pack (Q.drop 16) 2007 11 5 0 0 = vQ50_16 :=
  Dense.suffix (start := 16) (count := 8) qQ50_24 pQ50_16

private noncomputable def vQ50_8 : Nat :=
  sevenBlock! Q 2007 11 5 0 8 8 vQ50_16

private theorem pQ50_8 :
    Dense.pack ((Q.drop 8).take 8) 2007 11 5 0 vQ50_16 = vQ50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_8 : Dense.pack (Q.drop 8) 2007 11 5 0 0 = vQ50_8 :=
  Dense.suffix (start := 8) (count := 8) qQ50_16 pQ50_8

private theorem pQ50_0 : Dense.pack (Q.take 8) 2007 11 5 0 vQ50_8 = vP50_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_0 : Dense.pack Q 2007 11 5 0 0 = vP50_0 :=
  Dense.first (count := 8) qQ50_8 pQ50_0

theorem joinedB50 : Dense.widePack P 2007 11 5 0 0 = Dense.widePack Q 2007 11 5 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP50_0.trans qQ50_0.symm

private noncomputable def vP51_104 : Nat :=
  sevenBlock! P 2007 12 5 1 104 3 0

private theorem qP51_104 : Dense.pack (P.drop 104) 2007 12 5 1 0 = vP51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP51_96 : Nat :=
  sevenBlock! P 2007 12 5 1 96 8 vP51_104

private theorem pP51_96 :
    Dense.pack ((P.drop 96).take 8) 2007 12 5 1 vP51_104 = vP51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_96 : Dense.pack (P.drop 96) 2007 12 5 1 0 = vP51_96 :=
  Dense.suffix (start := 96) (count := 8) qP51_104 pP51_96

private noncomputable def vP51_88 : Nat :=
  sevenBlock! P 2007 12 5 1 88 8 vP51_96

private theorem pP51_88 :
    Dense.pack ((P.drop 88).take 8) 2007 12 5 1 vP51_96 = vP51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_88 : Dense.pack (P.drop 88) 2007 12 5 1 0 = vP51_88 :=
  Dense.suffix (start := 88) (count := 8) qP51_96 pP51_88

private noncomputable def vP51_80 : Nat :=
  sevenBlock! P 2007 12 5 1 80 8 vP51_88

private theorem pP51_80 :
    Dense.pack ((P.drop 80).take 8) 2007 12 5 1 vP51_88 = vP51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_80 : Dense.pack (P.drop 80) 2007 12 5 1 0 = vP51_80 :=
  Dense.suffix (start := 80) (count := 8) qP51_88 pP51_80

private noncomputable def vP51_72 : Nat :=
  sevenBlock! P 2007 12 5 1 72 8 vP51_80

private theorem pP51_72 :
    Dense.pack ((P.drop 72).take 8) 2007 12 5 1 vP51_80 = vP51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_72 : Dense.pack (P.drop 72) 2007 12 5 1 0 = vP51_72 :=
  Dense.suffix (start := 72) (count := 8) qP51_80 pP51_72

private noncomputable def vP51_64 : Nat :=
  sevenBlock! P 2007 12 5 1 64 8 vP51_72

private theorem pP51_64 :
    Dense.pack ((P.drop 64).take 8) 2007 12 5 1 vP51_72 = vP51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_64 : Dense.pack (P.drop 64) 2007 12 5 1 0 = vP51_64 :=
  Dense.suffix (start := 64) (count := 8) qP51_72 pP51_64

private noncomputable def vP51_56 : Nat :=
  sevenBlock! P 2007 12 5 1 56 8 vP51_64

private theorem pP51_56 :
    Dense.pack ((P.drop 56).take 8) 2007 12 5 1 vP51_64 = vP51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_56 : Dense.pack (P.drop 56) 2007 12 5 1 0 = vP51_56 :=
  Dense.suffix (start := 56) (count := 8) qP51_64 pP51_56

private noncomputable def vP51_48 : Nat :=
  sevenBlock! P 2007 12 5 1 48 8 vP51_56

private theorem pP51_48 :
    Dense.pack ((P.drop 48).take 8) 2007 12 5 1 vP51_56 = vP51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_48 : Dense.pack (P.drop 48) 2007 12 5 1 0 = vP51_48 :=
  Dense.suffix (start := 48) (count := 8) qP51_56 pP51_48

private noncomputable def vP51_40 : Nat :=
  sevenBlock! P 2007 12 5 1 40 8 vP51_48

private theorem pP51_40 :
    Dense.pack ((P.drop 40).take 8) 2007 12 5 1 vP51_48 = vP51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_40 : Dense.pack (P.drop 40) 2007 12 5 1 0 = vP51_40 :=
  Dense.suffix (start := 40) (count := 8) qP51_48 pP51_40

private noncomputable def vP51_32 : Nat :=
  sevenBlock! P 2007 12 5 1 32 8 vP51_40

private theorem pP51_32 :
    Dense.pack ((P.drop 32).take 8) 2007 12 5 1 vP51_40 = vP51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_32 : Dense.pack (P.drop 32) 2007 12 5 1 0 = vP51_32 :=
  Dense.suffix (start := 32) (count := 8) qP51_40 pP51_32

private noncomputable def vP51_24 : Nat :=
  sevenBlock! P 2007 12 5 1 24 8 vP51_32

private theorem pP51_24 :
    Dense.pack ((P.drop 24).take 8) 2007 12 5 1 vP51_32 = vP51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_24 : Dense.pack (P.drop 24) 2007 12 5 1 0 = vP51_24 :=
  Dense.suffix (start := 24) (count := 8) qP51_32 pP51_24

private noncomputable def vP51_16 : Nat :=
  sevenBlock! P 2007 12 5 1 16 8 vP51_24

private theorem pP51_16 :
    Dense.pack ((P.drop 16).take 8) 2007 12 5 1 vP51_24 = vP51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_16 : Dense.pack (P.drop 16) 2007 12 5 1 0 = vP51_16 :=
  Dense.suffix (start := 16) (count := 8) qP51_24 pP51_16

private noncomputable def vP51_8 : Nat :=
  sevenBlock! P 2007 12 5 1 8 8 vP51_16

private theorem pP51_8 :
    Dense.pack ((P.drop 8).take 8) 2007 12 5 1 vP51_16 = vP51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_8 : Dense.pack (P.drop 8) 2007 12 5 1 0 = vP51_8 :=
  Dense.suffix (start := 8) (count := 8) qP51_16 pP51_8

private noncomputable def vP51_0 : Nat :=
  sevenBlock! P 2007 12 5 1 0 8 vP51_8

private theorem pP51_0 : Dense.pack (P.take 8) 2007 12 5 1 vP51_8 = vP51_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_0 : Dense.pack P 2007 12 5 1 0 = vP51_0 :=
  Dense.first (count := 8) qP51_8 pP51_0

private noncomputable def vQ51_104 : Nat :=
  sevenBlock! Q 2007 12 5 1 104 3 0

private theorem qQ51_104 : Dense.pack (Q.drop 104) 2007 12 5 1 0 = vQ51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ51_96 : Nat :=
  sevenBlock! Q 2007 12 5 1 96 8 vQ51_104

private theorem pQ51_96 :
    Dense.pack ((Q.drop 96).take 8) 2007 12 5 1 vQ51_104 = vQ51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_96 : Dense.pack (Q.drop 96) 2007 12 5 1 0 = vQ51_96 :=
  Dense.suffix (start := 96) (count := 8) qQ51_104 pQ51_96

private noncomputable def vQ51_88 : Nat :=
  sevenBlock! Q 2007 12 5 1 88 8 vQ51_96

private theorem pQ51_88 :
    Dense.pack ((Q.drop 88).take 8) 2007 12 5 1 vQ51_96 = vQ51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_88 : Dense.pack (Q.drop 88) 2007 12 5 1 0 = vQ51_88 :=
  Dense.suffix (start := 88) (count := 8) qQ51_96 pQ51_88

private noncomputable def vQ51_80 : Nat :=
  sevenBlock! Q 2007 12 5 1 80 8 vQ51_88

private theorem pQ51_80 :
    Dense.pack ((Q.drop 80).take 8) 2007 12 5 1 vQ51_88 = vQ51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_80 : Dense.pack (Q.drop 80) 2007 12 5 1 0 = vQ51_80 :=
  Dense.suffix (start := 80) (count := 8) qQ51_88 pQ51_80

private noncomputable def vQ51_72 : Nat :=
  sevenBlock! Q 2007 12 5 1 72 8 vQ51_80

private theorem pQ51_72 :
    Dense.pack ((Q.drop 72).take 8) 2007 12 5 1 vQ51_80 = vQ51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_72 : Dense.pack (Q.drop 72) 2007 12 5 1 0 = vQ51_72 :=
  Dense.suffix (start := 72) (count := 8) qQ51_80 pQ51_72

private noncomputable def vQ51_64 : Nat :=
  sevenBlock! Q 2007 12 5 1 64 8 vQ51_72

private theorem pQ51_64 :
    Dense.pack ((Q.drop 64).take 8) 2007 12 5 1 vQ51_72 = vQ51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_64 : Dense.pack (Q.drop 64) 2007 12 5 1 0 = vQ51_64 :=
  Dense.suffix (start := 64) (count := 8) qQ51_72 pQ51_64

private noncomputable def vQ51_56 : Nat :=
  sevenBlock! Q 2007 12 5 1 56 8 vQ51_64

private theorem pQ51_56 :
    Dense.pack ((Q.drop 56).take 8) 2007 12 5 1 vQ51_64 = vQ51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_56 : Dense.pack (Q.drop 56) 2007 12 5 1 0 = vQ51_56 :=
  Dense.suffix (start := 56) (count := 8) qQ51_64 pQ51_56

private noncomputable def vQ51_48 : Nat :=
  sevenBlock! Q 2007 12 5 1 48 8 vQ51_56

private theorem pQ51_48 :
    Dense.pack ((Q.drop 48).take 8) 2007 12 5 1 vQ51_56 = vQ51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_48 : Dense.pack (Q.drop 48) 2007 12 5 1 0 = vQ51_48 :=
  Dense.suffix (start := 48) (count := 8) qQ51_56 pQ51_48

private noncomputable def vQ51_40 : Nat :=
  sevenBlock! Q 2007 12 5 1 40 8 vQ51_48

private theorem pQ51_40 :
    Dense.pack ((Q.drop 40).take 8) 2007 12 5 1 vQ51_48 = vQ51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_40 : Dense.pack (Q.drop 40) 2007 12 5 1 0 = vQ51_40 :=
  Dense.suffix (start := 40) (count := 8) qQ51_48 pQ51_40

private noncomputable def vQ51_32 : Nat :=
  sevenBlock! Q 2007 12 5 1 32 8 vQ51_40

private theorem pQ51_32 :
    Dense.pack ((Q.drop 32).take 8) 2007 12 5 1 vQ51_40 = vQ51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_32 : Dense.pack (Q.drop 32) 2007 12 5 1 0 = vQ51_32 :=
  Dense.suffix (start := 32) (count := 8) qQ51_40 pQ51_32

private noncomputable def vQ51_24 : Nat :=
  sevenBlock! Q 2007 12 5 1 24 8 vQ51_32

private theorem pQ51_24 :
    Dense.pack ((Q.drop 24).take 8) 2007 12 5 1 vQ51_32 = vQ51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_24 : Dense.pack (Q.drop 24) 2007 12 5 1 0 = vQ51_24 :=
  Dense.suffix (start := 24) (count := 8) qQ51_32 pQ51_24

private noncomputable def vQ51_16 : Nat :=
  sevenBlock! Q 2007 12 5 1 16 8 vQ51_24

private theorem pQ51_16 :
    Dense.pack ((Q.drop 16).take 8) 2007 12 5 1 vQ51_24 = vQ51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_16 : Dense.pack (Q.drop 16) 2007 12 5 1 0 = vQ51_16 :=
  Dense.suffix (start := 16) (count := 8) qQ51_24 pQ51_16

private noncomputable def vQ51_8 : Nat :=
  sevenBlock! Q 2007 12 5 1 8 8 vQ51_16

private theorem pQ51_8 :
    Dense.pack ((Q.drop 8).take 8) 2007 12 5 1 vQ51_16 = vQ51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_8 : Dense.pack (Q.drop 8) 2007 12 5 1 0 = vQ51_8 :=
  Dense.suffix (start := 8) (count := 8) qQ51_16 pQ51_8

private theorem pQ51_0 : Dense.pack (Q.take 8) 2007 12 5 1 vQ51_8 = vP51_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_0 : Dense.pack Q 2007 12 5 1 0 = vP51_0 :=
  Dense.first (count := 8) qQ51_8 pQ51_0

theorem joinedB51 : Dense.widePack P 2007 12 5 1 0 = Dense.widePack Q 2007 12 5 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP51_0.trans qQ51_0.symm

private noncomputable def vP52_104 : Nat :=
  sevenBlock! P 2007 15 5 2 104 3 0

private theorem qP52_104 : Dense.pack (P.drop 104) 2007 15 5 2 0 = vP52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP52_96 : Nat :=
  sevenBlock! P 2007 15 5 2 96 8 vP52_104

private theorem pP52_96 :
    Dense.pack ((P.drop 96).take 8) 2007 15 5 2 vP52_104 = vP52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_96 : Dense.pack (P.drop 96) 2007 15 5 2 0 = vP52_96 :=
  Dense.suffix (start := 96) (count := 8) qP52_104 pP52_96

private noncomputable def vP52_88 : Nat :=
  sevenBlock! P 2007 15 5 2 88 8 vP52_96

private theorem pP52_88 :
    Dense.pack ((P.drop 88).take 8) 2007 15 5 2 vP52_96 = vP52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_88 : Dense.pack (P.drop 88) 2007 15 5 2 0 = vP52_88 :=
  Dense.suffix (start := 88) (count := 8) qP52_96 pP52_88

private noncomputable def vP52_80 : Nat :=
  sevenBlock! P 2007 15 5 2 80 8 vP52_88

private theorem pP52_80 :
    Dense.pack ((P.drop 80).take 8) 2007 15 5 2 vP52_88 = vP52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_80 : Dense.pack (P.drop 80) 2007 15 5 2 0 = vP52_80 :=
  Dense.suffix (start := 80) (count := 8) qP52_88 pP52_80

private noncomputable def vP52_72 : Nat :=
  sevenBlock! P 2007 15 5 2 72 8 vP52_80

private theorem pP52_72 :
    Dense.pack ((P.drop 72).take 8) 2007 15 5 2 vP52_80 = vP52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_72 : Dense.pack (P.drop 72) 2007 15 5 2 0 = vP52_72 :=
  Dense.suffix (start := 72) (count := 8) qP52_80 pP52_72

private noncomputable def vP52_64 : Nat :=
  sevenBlock! P 2007 15 5 2 64 8 vP52_72

private theorem pP52_64 :
    Dense.pack ((P.drop 64).take 8) 2007 15 5 2 vP52_72 = vP52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_64 : Dense.pack (P.drop 64) 2007 15 5 2 0 = vP52_64 :=
  Dense.suffix (start := 64) (count := 8) qP52_72 pP52_64

private noncomputable def vP52_56 : Nat :=
  sevenBlock! P 2007 15 5 2 56 8 vP52_64

private theorem pP52_56 :
    Dense.pack ((P.drop 56).take 8) 2007 15 5 2 vP52_64 = vP52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_56 : Dense.pack (P.drop 56) 2007 15 5 2 0 = vP52_56 :=
  Dense.suffix (start := 56) (count := 8) qP52_64 pP52_56

private noncomputable def vP52_48 : Nat :=
  sevenBlock! P 2007 15 5 2 48 8 vP52_56

private theorem pP52_48 :
    Dense.pack ((P.drop 48).take 8) 2007 15 5 2 vP52_56 = vP52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_48 : Dense.pack (P.drop 48) 2007 15 5 2 0 = vP52_48 :=
  Dense.suffix (start := 48) (count := 8) qP52_56 pP52_48

private noncomputable def vP52_40 : Nat :=
  sevenBlock! P 2007 15 5 2 40 8 vP52_48

private theorem pP52_40 :
    Dense.pack ((P.drop 40).take 8) 2007 15 5 2 vP52_48 = vP52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_40 : Dense.pack (P.drop 40) 2007 15 5 2 0 = vP52_40 :=
  Dense.suffix (start := 40) (count := 8) qP52_48 pP52_40

private noncomputable def vP52_32 : Nat :=
  sevenBlock! P 2007 15 5 2 32 8 vP52_40

private theorem pP52_32 :
    Dense.pack ((P.drop 32).take 8) 2007 15 5 2 vP52_40 = vP52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_32 : Dense.pack (P.drop 32) 2007 15 5 2 0 = vP52_32 :=
  Dense.suffix (start := 32) (count := 8) qP52_40 pP52_32

private noncomputable def vP52_24 : Nat :=
  sevenBlock! P 2007 15 5 2 24 8 vP52_32

private theorem pP52_24 :
    Dense.pack ((P.drop 24).take 8) 2007 15 5 2 vP52_32 = vP52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_24 : Dense.pack (P.drop 24) 2007 15 5 2 0 = vP52_24 :=
  Dense.suffix (start := 24) (count := 8) qP52_32 pP52_24

private noncomputable def vP52_16 : Nat :=
  sevenBlock! P 2007 15 5 2 16 8 vP52_24

private theorem pP52_16 :
    Dense.pack ((P.drop 16).take 8) 2007 15 5 2 vP52_24 = vP52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_16 : Dense.pack (P.drop 16) 2007 15 5 2 0 = vP52_16 :=
  Dense.suffix (start := 16) (count := 8) qP52_24 pP52_16

private noncomputable def vP52_8 : Nat :=
  sevenBlock! P 2007 15 5 2 8 8 vP52_16

private theorem pP52_8 :
    Dense.pack ((P.drop 8).take 8) 2007 15 5 2 vP52_16 = vP52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_8 : Dense.pack (P.drop 8) 2007 15 5 2 0 = vP52_8 :=
  Dense.suffix (start := 8) (count := 8) qP52_16 pP52_8

private noncomputable def vP52_0 : Nat :=
  sevenBlock! P 2007 15 5 2 0 8 vP52_8

private theorem pP52_0 : Dense.pack (P.take 8) 2007 15 5 2 vP52_8 = vP52_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_0 : Dense.pack P 2007 15 5 2 0 = vP52_0 :=
  Dense.first (count := 8) qP52_8 pP52_0

private noncomputable def vQ52_104 : Nat :=
  sevenBlock! Q 2007 15 5 2 104 3 0

private theorem qQ52_104 : Dense.pack (Q.drop 104) 2007 15 5 2 0 = vQ52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ52_96 : Nat :=
  sevenBlock! Q 2007 15 5 2 96 8 vQ52_104

private theorem pQ52_96 :
    Dense.pack ((Q.drop 96).take 8) 2007 15 5 2 vQ52_104 = vQ52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_96 : Dense.pack (Q.drop 96) 2007 15 5 2 0 = vQ52_96 :=
  Dense.suffix (start := 96) (count := 8) qQ52_104 pQ52_96

private noncomputable def vQ52_88 : Nat :=
  sevenBlock! Q 2007 15 5 2 88 8 vQ52_96

private theorem pQ52_88 :
    Dense.pack ((Q.drop 88).take 8) 2007 15 5 2 vQ52_96 = vQ52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_88 : Dense.pack (Q.drop 88) 2007 15 5 2 0 = vQ52_88 :=
  Dense.suffix (start := 88) (count := 8) qQ52_96 pQ52_88

private noncomputable def vQ52_80 : Nat :=
  sevenBlock! Q 2007 15 5 2 80 8 vQ52_88

private theorem pQ52_80 :
    Dense.pack ((Q.drop 80).take 8) 2007 15 5 2 vQ52_88 = vQ52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_80 : Dense.pack (Q.drop 80) 2007 15 5 2 0 = vQ52_80 :=
  Dense.suffix (start := 80) (count := 8) qQ52_88 pQ52_80

private noncomputable def vQ52_72 : Nat :=
  sevenBlock! Q 2007 15 5 2 72 8 vQ52_80

private theorem pQ52_72 :
    Dense.pack ((Q.drop 72).take 8) 2007 15 5 2 vQ52_80 = vQ52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_72 : Dense.pack (Q.drop 72) 2007 15 5 2 0 = vQ52_72 :=
  Dense.suffix (start := 72) (count := 8) qQ52_80 pQ52_72

private noncomputable def vQ52_64 : Nat :=
  sevenBlock! Q 2007 15 5 2 64 8 vQ52_72

private theorem pQ52_64 :
    Dense.pack ((Q.drop 64).take 8) 2007 15 5 2 vQ52_72 = vQ52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_64 : Dense.pack (Q.drop 64) 2007 15 5 2 0 = vQ52_64 :=
  Dense.suffix (start := 64) (count := 8) qQ52_72 pQ52_64

private noncomputable def vQ52_56 : Nat :=
  sevenBlock! Q 2007 15 5 2 56 8 vQ52_64

private theorem pQ52_56 :
    Dense.pack ((Q.drop 56).take 8) 2007 15 5 2 vQ52_64 = vQ52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_56 : Dense.pack (Q.drop 56) 2007 15 5 2 0 = vQ52_56 :=
  Dense.suffix (start := 56) (count := 8) qQ52_64 pQ52_56

private noncomputable def vQ52_48 : Nat :=
  sevenBlock! Q 2007 15 5 2 48 8 vQ52_56

private theorem pQ52_48 :
    Dense.pack ((Q.drop 48).take 8) 2007 15 5 2 vQ52_56 = vQ52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_48 : Dense.pack (Q.drop 48) 2007 15 5 2 0 = vQ52_48 :=
  Dense.suffix (start := 48) (count := 8) qQ52_56 pQ52_48

private noncomputable def vQ52_40 : Nat :=
  sevenBlock! Q 2007 15 5 2 40 8 vQ52_48

private theorem pQ52_40 :
    Dense.pack ((Q.drop 40).take 8) 2007 15 5 2 vQ52_48 = vQ52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_40 : Dense.pack (Q.drop 40) 2007 15 5 2 0 = vQ52_40 :=
  Dense.suffix (start := 40) (count := 8) qQ52_48 pQ52_40

private noncomputable def vQ52_32 : Nat :=
  sevenBlock! Q 2007 15 5 2 32 8 vQ52_40

private theorem pQ52_32 :
    Dense.pack ((Q.drop 32).take 8) 2007 15 5 2 vQ52_40 = vQ52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_32 : Dense.pack (Q.drop 32) 2007 15 5 2 0 = vQ52_32 :=
  Dense.suffix (start := 32) (count := 8) qQ52_40 pQ52_32

private noncomputable def vQ52_24 : Nat :=
  sevenBlock! Q 2007 15 5 2 24 8 vQ52_32

private theorem pQ52_24 :
    Dense.pack ((Q.drop 24).take 8) 2007 15 5 2 vQ52_32 = vQ52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_24 : Dense.pack (Q.drop 24) 2007 15 5 2 0 = vQ52_24 :=
  Dense.suffix (start := 24) (count := 8) qQ52_32 pQ52_24

private noncomputable def vQ52_16 : Nat :=
  sevenBlock! Q 2007 15 5 2 16 8 vQ52_24

private theorem pQ52_16 :
    Dense.pack ((Q.drop 16).take 8) 2007 15 5 2 vQ52_24 = vQ52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_16 : Dense.pack (Q.drop 16) 2007 15 5 2 0 = vQ52_16 :=
  Dense.suffix (start := 16) (count := 8) qQ52_24 pQ52_16

private noncomputable def vQ52_8 : Nat :=
  sevenBlock! Q 2007 15 5 2 8 8 vQ52_16

private theorem pQ52_8 :
    Dense.pack ((Q.drop 8).take 8) 2007 15 5 2 vQ52_16 = vQ52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_8 : Dense.pack (Q.drop 8) 2007 15 5 2 0 = vQ52_8 :=
  Dense.suffix (start := 8) (count := 8) qQ52_16 pQ52_8

private theorem pQ52_0 : Dense.pack (Q.take 8) 2007 15 5 2 vQ52_8 = vP52_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_0 : Dense.pack Q 2007 15 5 2 0 = vP52_0 :=
  Dense.first (count := 8) qQ52_8 pQ52_0

theorem joinedB52 : Dense.widePack P 2007 15 5 2 0 = Dense.widePack Q 2007 15 5 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP52_0.trans qQ52_0.symm

private noncomputable def vP60_104 : Nat :=
  sevenBlock! P 2007 6 6 0 104 3 0

private theorem qP60_104 : Dense.pack (P.drop 104) 2007 6 6 0 0 = vP60_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP60_96 : Nat :=
  sevenBlock! P 2007 6 6 0 96 8 vP60_104

private theorem pP60_96 :
    Dense.pack ((P.drop 96).take 8) 2007 6 6 0 vP60_104 = vP60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_96 : Dense.pack (P.drop 96) 2007 6 6 0 0 = vP60_96 :=
  Dense.suffix (start := 96) (count := 8) qP60_104 pP60_96

private noncomputable def vP60_88 : Nat :=
  sevenBlock! P 2007 6 6 0 88 8 vP60_96

private theorem pP60_88 :
    Dense.pack ((P.drop 88).take 8) 2007 6 6 0 vP60_96 = vP60_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_88 : Dense.pack (P.drop 88) 2007 6 6 0 0 = vP60_88 :=
  Dense.suffix (start := 88) (count := 8) qP60_96 pP60_88

private noncomputable def vP60_80 : Nat :=
  sevenBlock! P 2007 6 6 0 80 8 vP60_88

private theorem pP60_80 :
    Dense.pack ((P.drop 80).take 8) 2007 6 6 0 vP60_88 = vP60_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_80 : Dense.pack (P.drop 80) 2007 6 6 0 0 = vP60_80 :=
  Dense.suffix (start := 80) (count := 8) qP60_88 pP60_80

private noncomputable def vP60_72 : Nat :=
  sevenBlock! P 2007 6 6 0 72 8 vP60_80

private theorem pP60_72 :
    Dense.pack ((P.drop 72).take 8) 2007 6 6 0 vP60_80 = vP60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_72 : Dense.pack (P.drop 72) 2007 6 6 0 0 = vP60_72 :=
  Dense.suffix (start := 72) (count := 8) qP60_80 pP60_72

private noncomputable def vP60_64 : Nat :=
  sevenBlock! P 2007 6 6 0 64 8 vP60_72

private theorem pP60_64 :
    Dense.pack ((P.drop 64).take 8) 2007 6 6 0 vP60_72 = vP60_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_64 : Dense.pack (P.drop 64) 2007 6 6 0 0 = vP60_64 :=
  Dense.suffix (start := 64) (count := 8) qP60_72 pP60_64

private noncomputable def vP60_56 : Nat :=
  sevenBlock! P 2007 6 6 0 56 8 vP60_64

private theorem pP60_56 :
    Dense.pack ((P.drop 56).take 8) 2007 6 6 0 vP60_64 = vP60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_56 : Dense.pack (P.drop 56) 2007 6 6 0 0 = vP60_56 :=
  Dense.suffix (start := 56) (count := 8) qP60_64 pP60_56

private noncomputable def vP60_48 : Nat :=
  sevenBlock! P 2007 6 6 0 48 8 vP60_56

private theorem pP60_48 :
    Dense.pack ((P.drop 48).take 8) 2007 6 6 0 vP60_56 = vP60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_48 : Dense.pack (P.drop 48) 2007 6 6 0 0 = vP60_48 :=
  Dense.suffix (start := 48) (count := 8) qP60_56 pP60_48

private noncomputable def vP60_40 : Nat :=
  sevenBlock! P 2007 6 6 0 40 8 vP60_48

private theorem pP60_40 :
    Dense.pack ((P.drop 40).take 8) 2007 6 6 0 vP60_48 = vP60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_40 : Dense.pack (P.drop 40) 2007 6 6 0 0 = vP60_40 :=
  Dense.suffix (start := 40) (count := 8) qP60_48 pP60_40

private noncomputable def vP60_32 : Nat :=
  sevenBlock! P 2007 6 6 0 32 8 vP60_40

private theorem pP60_32 :
    Dense.pack ((P.drop 32).take 8) 2007 6 6 0 vP60_40 = vP60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_32 : Dense.pack (P.drop 32) 2007 6 6 0 0 = vP60_32 :=
  Dense.suffix (start := 32) (count := 8) qP60_40 pP60_32

private noncomputable def vP60_24 : Nat :=
  sevenBlock! P 2007 6 6 0 24 8 vP60_32

private theorem pP60_24 :
    Dense.pack ((P.drop 24).take 8) 2007 6 6 0 vP60_32 = vP60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_24 : Dense.pack (P.drop 24) 2007 6 6 0 0 = vP60_24 :=
  Dense.suffix (start := 24) (count := 8) qP60_32 pP60_24

private noncomputable def vP60_16 : Nat :=
  sevenBlock! P 2007 6 6 0 16 8 vP60_24

private theorem pP60_16 :
    Dense.pack ((P.drop 16).take 8) 2007 6 6 0 vP60_24 = vP60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_16 : Dense.pack (P.drop 16) 2007 6 6 0 0 = vP60_16 :=
  Dense.suffix (start := 16) (count := 8) qP60_24 pP60_16

private noncomputable def vP60_8 : Nat :=
  sevenBlock! P 2007 6 6 0 8 8 vP60_16

private theorem pP60_8 :
    Dense.pack ((P.drop 8).take 8) 2007 6 6 0 vP60_16 = vP60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_8 : Dense.pack (P.drop 8) 2007 6 6 0 0 = vP60_8 :=
  Dense.suffix (start := 8) (count := 8) qP60_16 pP60_8

private noncomputable def vP60_0 : Nat :=
  sevenBlock! P 2007 6 6 0 0 8 vP60_8

private theorem pP60_0 : Dense.pack (P.take 8) 2007 6 6 0 vP60_8 = vP60_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_0 : Dense.pack P 2007 6 6 0 0 = vP60_0 :=
  Dense.first (count := 8) qP60_8 pP60_0

private noncomputable def vQ60_104 : Nat :=
  sevenBlock! Q 2007 6 6 0 104 3 0

private theorem qQ60_104 : Dense.pack (Q.drop 104) 2007 6 6 0 0 = vQ60_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ60_96 : Nat :=
  sevenBlock! Q 2007 6 6 0 96 8 vQ60_104

private theorem pQ60_96 :
    Dense.pack ((Q.drop 96).take 8) 2007 6 6 0 vQ60_104 = vQ60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_96 : Dense.pack (Q.drop 96) 2007 6 6 0 0 = vQ60_96 :=
  Dense.suffix (start := 96) (count := 8) qQ60_104 pQ60_96

private noncomputable def vQ60_88 : Nat :=
  sevenBlock! Q 2007 6 6 0 88 8 vQ60_96

private theorem pQ60_88 :
    Dense.pack ((Q.drop 88).take 8) 2007 6 6 0 vQ60_96 = vQ60_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_88 : Dense.pack (Q.drop 88) 2007 6 6 0 0 = vQ60_88 :=
  Dense.suffix (start := 88) (count := 8) qQ60_96 pQ60_88

private noncomputable def vQ60_80 : Nat :=
  sevenBlock! Q 2007 6 6 0 80 8 vQ60_88

private theorem pQ60_80 :
    Dense.pack ((Q.drop 80).take 8) 2007 6 6 0 vQ60_88 = vQ60_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_80 : Dense.pack (Q.drop 80) 2007 6 6 0 0 = vQ60_80 :=
  Dense.suffix (start := 80) (count := 8) qQ60_88 pQ60_80

private noncomputable def vQ60_72 : Nat :=
  sevenBlock! Q 2007 6 6 0 72 8 vQ60_80

private theorem pQ60_72 :
    Dense.pack ((Q.drop 72).take 8) 2007 6 6 0 vQ60_80 = vQ60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_72 : Dense.pack (Q.drop 72) 2007 6 6 0 0 = vQ60_72 :=
  Dense.suffix (start := 72) (count := 8) qQ60_80 pQ60_72

private noncomputable def vQ60_64 : Nat :=
  sevenBlock! Q 2007 6 6 0 64 8 vQ60_72

private theorem pQ60_64 :
    Dense.pack ((Q.drop 64).take 8) 2007 6 6 0 vQ60_72 = vQ60_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_64 : Dense.pack (Q.drop 64) 2007 6 6 0 0 = vQ60_64 :=
  Dense.suffix (start := 64) (count := 8) qQ60_72 pQ60_64

private noncomputable def vQ60_56 : Nat :=
  sevenBlock! Q 2007 6 6 0 56 8 vQ60_64

private theorem pQ60_56 :
    Dense.pack ((Q.drop 56).take 8) 2007 6 6 0 vQ60_64 = vQ60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_56 : Dense.pack (Q.drop 56) 2007 6 6 0 0 = vQ60_56 :=
  Dense.suffix (start := 56) (count := 8) qQ60_64 pQ60_56

private noncomputable def vQ60_48 : Nat :=
  sevenBlock! Q 2007 6 6 0 48 8 vQ60_56

private theorem pQ60_48 :
    Dense.pack ((Q.drop 48).take 8) 2007 6 6 0 vQ60_56 = vQ60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_48 : Dense.pack (Q.drop 48) 2007 6 6 0 0 = vQ60_48 :=
  Dense.suffix (start := 48) (count := 8) qQ60_56 pQ60_48

private noncomputable def vQ60_40 : Nat :=
  sevenBlock! Q 2007 6 6 0 40 8 vQ60_48

private theorem pQ60_40 :
    Dense.pack ((Q.drop 40).take 8) 2007 6 6 0 vQ60_48 = vQ60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_40 : Dense.pack (Q.drop 40) 2007 6 6 0 0 = vQ60_40 :=
  Dense.suffix (start := 40) (count := 8) qQ60_48 pQ60_40

private noncomputable def vQ60_32 : Nat :=
  sevenBlock! Q 2007 6 6 0 32 8 vQ60_40

private theorem pQ60_32 :
    Dense.pack ((Q.drop 32).take 8) 2007 6 6 0 vQ60_40 = vQ60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_32 : Dense.pack (Q.drop 32) 2007 6 6 0 0 = vQ60_32 :=
  Dense.suffix (start := 32) (count := 8) qQ60_40 pQ60_32

private noncomputable def vQ60_24 : Nat :=
  sevenBlock! Q 2007 6 6 0 24 8 vQ60_32

private theorem pQ60_24 :
    Dense.pack ((Q.drop 24).take 8) 2007 6 6 0 vQ60_32 = vQ60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_24 : Dense.pack (Q.drop 24) 2007 6 6 0 0 = vQ60_24 :=
  Dense.suffix (start := 24) (count := 8) qQ60_32 pQ60_24

private noncomputable def vQ60_16 : Nat :=
  sevenBlock! Q 2007 6 6 0 16 8 vQ60_24

private theorem pQ60_16 :
    Dense.pack ((Q.drop 16).take 8) 2007 6 6 0 vQ60_24 = vQ60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_16 : Dense.pack (Q.drop 16) 2007 6 6 0 0 = vQ60_16 :=
  Dense.suffix (start := 16) (count := 8) qQ60_24 pQ60_16

private noncomputable def vQ60_8 : Nat :=
  sevenBlock! Q 2007 6 6 0 8 8 vQ60_16

private theorem pQ60_8 :
    Dense.pack ((Q.drop 8).take 8) 2007 6 6 0 vQ60_16 = vQ60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_8 : Dense.pack (Q.drop 8) 2007 6 6 0 0 = vQ60_8 :=
  Dense.suffix (start := 8) (count := 8) qQ60_16 pQ60_8

private theorem pQ60_0 : Dense.pack (Q.take 8) 2007 6 6 0 vQ60_8 = vP60_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_0 : Dense.pack Q 2007 6 6 0 0 = vP60_0 :=
  Dense.first (count := 8) qQ60_8 pQ60_0

theorem joinedB60 : Dense.widePack P 2007 6 6 0 0 = Dense.widePack Q 2007 6 6 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP60_0.trans qQ60_0.symm

private noncomputable def vP61_104 : Nat :=
  sevenBlock! P 2007 8 6 1 104 3 0

private theorem qP61_104 : Dense.pack (P.drop 104) 2007 8 6 1 0 = vP61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP61_96 : Nat :=
  sevenBlock! P 2007 8 6 1 96 8 vP61_104

private theorem pP61_96 :
    Dense.pack ((P.drop 96).take 8) 2007 8 6 1 vP61_104 = vP61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_96 : Dense.pack (P.drop 96) 2007 8 6 1 0 = vP61_96 :=
  Dense.suffix (start := 96) (count := 8) qP61_104 pP61_96

private noncomputable def vP61_88 : Nat :=
  sevenBlock! P 2007 8 6 1 88 8 vP61_96

private theorem pP61_88 :
    Dense.pack ((P.drop 88).take 8) 2007 8 6 1 vP61_96 = vP61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_88 : Dense.pack (P.drop 88) 2007 8 6 1 0 = vP61_88 :=
  Dense.suffix (start := 88) (count := 8) qP61_96 pP61_88

private noncomputable def vP61_80 : Nat :=
  sevenBlock! P 2007 8 6 1 80 8 vP61_88

private theorem pP61_80 :
    Dense.pack ((P.drop 80).take 8) 2007 8 6 1 vP61_88 = vP61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_80 : Dense.pack (P.drop 80) 2007 8 6 1 0 = vP61_80 :=
  Dense.suffix (start := 80) (count := 8) qP61_88 pP61_80

private noncomputable def vP61_72 : Nat :=
  sevenBlock! P 2007 8 6 1 72 8 vP61_80

private theorem pP61_72 :
    Dense.pack ((P.drop 72).take 8) 2007 8 6 1 vP61_80 = vP61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_72 : Dense.pack (P.drop 72) 2007 8 6 1 0 = vP61_72 :=
  Dense.suffix (start := 72) (count := 8) qP61_80 pP61_72

private noncomputable def vP61_64 : Nat :=
  sevenBlock! P 2007 8 6 1 64 8 vP61_72

private theorem pP61_64 :
    Dense.pack ((P.drop 64).take 8) 2007 8 6 1 vP61_72 = vP61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_64 : Dense.pack (P.drop 64) 2007 8 6 1 0 = vP61_64 :=
  Dense.suffix (start := 64) (count := 8) qP61_72 pP61_64

private noncomputable def vP61_56 : Nat :=
  sevenBlock! P 2007 8 6 1 56 8 vP61_64

private theorem pP61_56 :
    Dense.pack ((P.drop 56).take 8) 2007 8 6 1 vP61_64 = vP61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_56 : Dense.pack (P.drop 56) 2007 8 6 1 0 = vP61_56 :=
  Dense.suffix (start := 56) (count := 8) qP61_64 pP61_56

private noncomputable def vP61_48 : Nat :=
  sevenBlock! P 2007 8 6 1 48 8 vP61_56

private theorem pP61_48 :
    Dense.pack ((P.drop 48).take 8) 2007 8 6 1 vP61_56 = vP61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_48 : Dense.pack (P.drop 48) 2007 8 6 1 0 = vP61_48 :=
  Dense.suffix (start := 48) (count := 8) qP61_56 pP61_48

private noncomputable def vP61_40 : Nat :=
  sevenBlock! P 2007 8 6 1 40 8 vP61_48

private theorem pP61_40 :
    Dense.pack ((P.drop 40).take 8) 2007 8 6 1 vP61_48 = vP61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_40 : Dense.pack (P.drop 40) 2007 8 6 1 0 = vP61_40 :=
  Dense.suffix (start := 40) (count := 8) qP61_48 pP61_40

private noncomputable def vP61_32 : Nat :=
  sevenBlock! P 2007 8 6 1 32 8 vP61_40

private theorem pP61_32 :
    Dense.pack ((P.drop 32).take 8) 2007 8 6 1 vP61_40 = vP61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_32 : Dense.pack (P.drop 32) 2007 8 6 1 0 = vP61_32 :=
  Dense.suffix (start := 32) (count := 8) qP61_40 pP61_32

private noncomputable def vP61_24 : Nat :=
  sevenBlock! P 2007 8 6 1 24 8 vP61_32

private theorem pP61_24 :
    Dense.pack ((P.drop 24).take 8) 2007 8 6 1 vP61_32 = vP61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_24 : Dense.pack (P.drop 24) 2007 8 6 1 0 = vP61_24 :=
  Dense.suffix (start := 24) (count := 8) qP61_32 pP61_24

private noncomputable def vP61_16 : Nat :=
  sevenBlock! P 2007 8 6 1 16 8 vP61_24

private theorem pP61_16 :
    Dense.pack ((P.drop 16).take 8) 2007 8 6 1 vP61_24 = vP61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_16 : Dense.pack (P.drop 16) 2007 8 6 1 0 = vP61_16 :=
  Dense.suffix (start := 16) (count := 8) qP61_24 pP61_16

private noncomputable def vP61_8 : Nat :=
  sevenBlock! P 2007 8 6 1 8 8 vP61_16

private theorem pP61_8 :
    Dense.pack ((P.drop 8).take 8) 2007 8 6 1 vP61_16 = vP61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_8 : Dense.pack (P.drop 8) 2007 8 6 1 0 = vP61_8 :=
  Dense.suffix (start := 8) (count := 8) qP61_16 pP61_8

private noncomputable def vP61_0 : Nat :=
  sevenBlock! P 2007 8 6 1 0 8 vP61_8

private theorem pP61_0 : Dense.pack (P.take 8) 2007 8 6 1 vP61_8 = vP61_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_0 : Dense.pack P 2007 8 6 1 0 = vP61_0 :=
  Dense.first (count := 8) qP61_8 pP61_0

private noncomputable def vQ61_104 : Nat :=
  sevenBlock! Q 2007 8 6 1 104 3 0

private theorem qQ61_104 : Dense.pack (Q.drop 104) 2007 8 6 1 0 = vQ61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ61_96 : Nat :=
  sevenBlock! Q 2007 8 6 1 96 8 vQ61_104

private theorem pQ61_96 :
    Dense.pack ((Q.drop 96).take 8) 2007 8 6 1 vQ61_104 = vQ61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_96 : Dense.pack (Q.drop 96) 2007 8 6 1 0 = vQ61_96 :=
  Dense.suffix (start := 96) (count := 8) qQ61_104 pQ61_96

private noncomputable def vQ61_88 : Nat :=
  sevenBlock! Q 2007 8 6 1 88 8 vQ61_96

private theorem pQ61_88 :
    Dense.pack ((Q.drop 88).take 8) 2007 8 6 1 vQ61_96 = vQ61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_88 : Dense.pack (Q.drop 88) 2007 8 6 1 0 = vQ61_88 :=
  Dense.suffix (start := 88) (count := 8) qQ61_96 pQ61_88

private noncomputable def vQ61_80 : Nat :=
  sevenBlock! Q 2007 8 6 1 80 8 vQ61_88

private theorem pQ61_80 :
    Dense.pack ((Q.drop 80).take 8) 2007 8 6 1 vQ61_88 = vQ61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_80 : Dense.pack (Q.drop 80) 2007 8 6 1 0 = vQ61_80 :=
  Dense.suffix (start := 80) (count := 8) qQ61_88 pQ61_80

private noncomputable def vQ61_72 : Nat :=
  sevenBlock! Q 2007 8 6 1 72 8 vQ61_80

private theorem pQ61_72 :
    Dense.pack ((Q.drop 72).take 8) 2007 8 6 1 vQ61_80 = vQ61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_72 : Dense.pack (Q.drop 72) 2007 8 6 1 0 = vQ61_72 :=
  Dense.suffix (start := 72) (count := 8) qQ61_80 pQ61_72

private noncomputable def vQ61_64 : Nat :=
  sevenBlock! Q 2007 8 6 1 64 8 vQ61_72

private theorem pQ61_64 :
    Dense.pack ((Q.drop 64).take 8) 2007 8 6 1 vQ61_72 = vQ61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_64 : Dense.pack (Q.drop 64) 2007 8 6 1 0 = vQ61_64 :=
  Dense.suffix (start := 64) (count := 8) qQ61_72 pQ61_64

private noncomputable def vQ61_56 : Nat :=
  sevenBlock! Q 2007 8 6 1 56 8 vQ61_64

private theorem pQ61_56 :
    Dense.pack ((Q.drop 56).take 8) 2007 8 6 1 vQ61_64 = vQ61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_56 : Dense.pack (Q.drop 56) 2007 8 6 1 0 = vQ61_56 :=
  Dense.suffix (start := 56) (count := 8) qQ61_64 pQ61_56

private noncomputable def vQ61_48 : Nat :=
  sevenBlock! Q 2007 8 6 1 48 8 vQ61_56

private theorem pQ61_48 :
    Dense.pack ((Q.drop 48).take 8) 2007 8 6 1 vQ61_56 = vQ61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_48 : Dense.pack (Q.drop 48) 2007 8 6 1 0 = vQ61_48 :=
  Dense.suffix (start := 48) (count := 8) qQ61_56 pQ61_48

private noncomputable def vQ61_40 : Nat :=
  sevenBlock! Q 2007 8 6 1 40 8 vQ61_48

private theorem pQ61_40 :
    Dense.pack ((Q.drop 40).take 8) 2007 8 6 1 vQ61_48 = vQ61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_40 : Dense.pack (Q.drop 40) 2007 8 6 1 0 = vQ61_40 :=
  Dense.suffix (start := 40) (count := 8) qQ61_48 pQ61_40

private noncomputable def vQ61_32 : Nat :=
  sevenBlock! Q 2007 8 6 1 32 8 vQ61_40

private theorem pQ61_32 :
    Dense.pack ((Q.drop 32).take 8) 2007 8 6 1 vQ61_40 = vQ61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_32 : Dense.pack (Q.drop 32) 2007 8 6 1 0 = vQ61_32 :=
  Dense.suffix (start := 32) (count := 8) qQ61_40 pQ61_32

private noncomputable def vQ61_24 : Nat :=
  sevenBlock! Q 2007 8 6 1 24 8 vQ61_32

private theorem pQ61_24 :
    Dense.pack ((Q.drop 24).take 8) 2007 8 6 1 vQ61_32 = vQ61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_24 : Dense.pack (Q.drop 24) 2007 8 6 1 0 = vQ61_24 :=
  Dense.suffix (start := 24) (count := 8) qQ61_32 pQ61_24

private noncomputable def vQ61_16 : Nat :=
  sevenBlock! Q 2007 8 6 1 16 8 vQ61_24

private theorem pQ61_16 :
    Dense.pack ((Q.drop 16).take 8) 2007 8 6 1 vQ61_24 = vQ61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_16 : Dense.pack (Q.drop 16) 2007 8 6 1 0 = vQ61_16 :=
  Dense.suffix (start := 16) (count := 8) qQ61_24 pQ61_16

private noncomputable def vQ61_8 : Nat :=
  sevenBlock! Q 2007 8 6 1 8 8 vQ61_16

private theorem pQ61_8 :
    Dense.pack ((Q.drop 8).take 8) 2007 8 6 1 vQ61_16 = vQ61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_8 : Dense.pack (Q.drop 8) 2007 8 6 1 0 = vQ61_8 :=
  Dense.suffix (start := 8) (count := 8) qQ61_16 pQ61_8

private theorem pQ61_0 : Dense.pack (Q.take 8) 2007 8 6 1 vQ61_8 = vP61_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_0 : Dense.pack Q 2007 8 6 1 0 = vP61_0 :=
  Dense.first (count := 8) qQ61_8 pQ61_0

theorem joinedB61 : Dense.widePack P 2007 8 6 1 0 = Dense.widePack Q 2007 8 6 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP61_0.trans qQ61_0.symm

private noncomputable def vP70_104 : Nat :=
  sevenBlock! P 2007 2 7 0 104 3 0

private theorem qP70_104 : Dense.pack (P.drop 104) 2007 2 7 0 0 = vP70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP70_96 : Nat :=
  sevenBlock! P 2007 2 7 0 96 8 vP70_104

private theorem pP70_96 :
    Dense.pack ((P.drop 96).take 8) 2007 2 7 0 vP70_104 = vP70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_96 : Dense.pack (P.drop 96) 2007 2 7 0 0 = vP70_96 :=
  Dense.suffix (start := 96) (count := 8) qP70_104 pP70_96

private noncomputable def vP70_88 : Nat :=
  sevenBlock! P 2007 2 7 0 88 8 vP70_96

private theorem pP70_88 :
    Dense.pack ((P.drop 88).take 8) 2007 2 7 0 vP70_96 = vP70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_88 : Dense.pack (P.drop 88) 2007 2 7 0 0 = vP70_88 :=
  Dense.suffix (start := 88) (count := 8) qP70_96 pP70_88

private noncomputable def vP70_80 : Nat :=
  sevenBlock! P 2007 2 7 0 80 8 vP70_88

private theorem pP70_80 :
    Dense.pack ((P.drop 80).take 8) 2007 2 7 0 vP70_88 = vP70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_80 : Dense.pack (P.drop 80) 2007 2 7 0 0 = vP70_80 :=
  Dense.suffix (start := 80) (count := 8) qP70_88 pP70_80

private noncomputable def vP70_72 : Nat :=
  sevenBlock! P 2007 2 7 0 72 8 vP70_80

private theorem pP70_72 :
    Dense.pack ((P.drop 72).take 8) 2007 2 7 0 vP70_80 = vP70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_72 : Dense.pack (P.drop 72) 2007 2 7 0 0 = vP70_72 :=
  Dense.suffix (start := 72) (count := 8) qP70_80 pP70_72

private noncomputable def vP70_64 : Nat :=
  sevenBlock! P 2007 2 7 0 64 8 vP70_72

private theorem pP70_64 :
    Dense.pack ((P.drop 64).take 8) 2007 2 7 0 vP70_72 = vP70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_64 : Dense.pack (P.drop 64) 2007 2 7 0 0 = vP70_64 :=
  Dense.suffix (start := 64) (count := 8) qP70_72 pP70_64

private noncomputable def vP70_56 : Nat :=
  sevenBlock! P 2007 2 7 0 56 8 vP70_64

private theorem pP70_56 :
    Dense.pack ((P.drop 56).take 8) 2007 2 7 0 vP70_64 = vP70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_56 : Dense.pack (P.drop 56) 2007 2 7 0 0 = vP70_56 :=
  Dense.suffix (start := 56) (count := 8) qP70_64 pP70_56

private noncomputable def vP70_48 : Nat :=
  sevenBlock! P 2007 2 7 0 48 8 vP70_56

private theorem pP70_48 :
    Dense.pack ((P.drop 48).take 8) 2007 2 7 0 vP70_56 = vP70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_48 : Dense.pack (P.drop 48) 2007 2 7 0 0 = vP70_48 :=
  Dense.suffix (start := 48) (count := 8) qP70_56 pP70_48

private noncomputable def vP70_40 : Nat :=
  sevenBlock! P 2007 2 7 0 40 8 vP70_48

private theorem pP70_40 :
    Dense.pack ((P.drop 40).take 8) 2007 2 7 0 vP70_48 = vP70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_40 : Dense.pack (P.drop 40) 2007 2 7 0 0 = vP70_40 :=
  Dense.suffix (start := 40) (count := 8) qP70_48 pP70_40

private noncomputable def vP70_32 : Nat :=
  sevenBlock! P 2007 2 7 0 32 8 vP70_40

private theorem pP70_32 :
    Dense.pack ((P.drop 32).take 8) 2007 2 7 0 vP70_40 = vP70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_32 : Dense.pack (P.drop 32) 2007 2 7 0 0 = vP70_32 :=
  Dense.suffix (start := 32) (count := 8) qP70_40 pP70_32

private noncomputable def vP70_24 : Nat :=
  sevenBlock! P 2007 2 7 0 24 8 vP70_32

private theorem pP70_24 :
    Dense.pack ((P.drop 24).take 8) 2007 2 7 0 vP70_32 = vP70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_24 : Dense.pack (P.drop 24) 2007 2 7 0 0 = vP70_24 :=
  Dense.suffix (start := 24) (count := 8) qP70_32 pP70_24

private noncomputable def vP70_16 : Nat :=
  sevenBlock! P 2007 2 7 0 16 8 vP70_24

private theorem pP70_16 :
    Dense.pack ((P.drop 16).take 8) 2007 2 7 0 vP70_24 = vP70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_16 : Dense.pack (P.drop 16) 2007 2 7 0 0 = vP70_16 :=
  Dense.suffix (start := 16) (count := 8) qP70_24 pP70_16

private noncomputable def vP70_8 : Nat :=
  sevenBlock! P 2007 2 7 0 8 8 vP70_16

private theorem pP70_8 :
    Dense.pack ((P.drop 8).take 8) 2007 2 7 0 vP70_16 = vP70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_8 : Dense.pack (P.drop 8) 2007 2 7 0 0 = vP70_8 :=
  Dense.suffix (start := 8) (count := 8) qP70_16 pP70_8

private noncomputable def vP70_0 : Nat :=
  sevenBlock! P 2007 2 7 0 0 8 vP70_8

private theorem pP70_0 : Dense.pack (P.take 8) 2007 2 7 0 vP70_8 = vP70_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_0 : Dense.pack P 2007 2 7 0 0 = vP70_0 :=
  Dense.first (count := 8) qP70_8 pP70_0

private noncomputable def vQ70_104 : Nat :=
  sevenBlock! Q 2007 2 7 0 104 3 0

private theorem qQ70_104 : Dense.pack (Q.drop 104) 2007 2 7 0 0 = vQ70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ70_96 : Nat :=
  sevenBlock! Q 2007 2 7 0 96 8 vQ70_104

private theorem pQ70_96 :
    Dense.pack ((Q.drop 96).take 8) 2007 2 7 0 vQ70_104 = vQ70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_96 : Dense.pack (Q.drop 96) 2007 2 7 0 0 = vQ70_96 :=
  Dense.suffix (start := 96) (count := 8) qQ70_104 pQ70_96

private noncomputable def vQ70_88 : Nat :=
  sevenBlock! Q 2007 2 7 0 88 8 vQ70_96

private theorem pQ70_88 :
    Dense.pack ((Q.drop 88).take 8) 2007 2 7 0 vQ70_96 = vQ70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_88 : Dense.pack (Q.drop 88) 2007 2 7 0 0 = vQ70_88 :=
  Dense.suffix (start := 88) (count := 8) qQ70_96 pQ70_88

private noncomputable def vQ70_80 : Nat :=
  sevenBlock! Q 2007 2 7 0 80 8 vQ70_88

private theorem pQ70_80 :
    Dense.pack ((Q.drop 80).take 8) 2007 2 7 0 vQ70_88 = vQ70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_80 : Dense.pack (Q.drop 80) 2007 2 7 0 0 = vQ70_80 :=
  Dense.suffix (start := 80) (count := 8) qQ70_88 pQ70_80

private noncomputable def vQ70_72 : Nat :=
  sevenBlock! Q 2007 2 7 0 72 8 vQ70_80

private theorem pQ70_72 :
    Dense.pack ((Q.drop 72).take 8) 2007 2 7 0 vQ70_80 = vQ70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_72 : Dense.pack (Q.drop 72) 2007 2 7 0 0 = vQ70_72 :=
  Dense.suffix (start := 72) (count := 8) qQ70_80 pQ70_72

private noncomputable def vQ70_64 : Nat :=
  sevenBlock! Q 2007 2 7 0 64 8 vQ70_72

private theorem pQ70_64 :
    Dense.pack ((Q.drop 64).take 8) 2007 2 7 0 vQ70_72 = vQ70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_64 : Dense.pack (Q.drop 64) 2007 2 7 0 0 = vQ70_64 :=
  Dense.suffix (start := 64) (count := 8) qQ70_72 pQ70_64

private noncomputable def vQ70_56 : Nat :=
  sevenBlock! Q 2007 2 7 0 56 8 vQ70_64

private theorem pQ70_56 :
    Dense.pack ((Q.drop 56).take 8) 2007 2 7 0 vQ70_64 = vQ70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_56 : Dense.pack (Q.drop 56) 2007 2 7 0 0 = vQ70_56 :=
  Dense.suffix (start := 56) (count := 8) qQ70_64 pQ70_56

private noncomputable def vQ70_48 : Nat :=
  sevenBlock! Q 2007 2 7 0 48 8 vQ70_56

private theorem pQ70_48 :
    Dense.pack ((Q.drop 48).take 8) 2007 2 7 0 vQ70_56 = vQ70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_48 : Dense.pack (Q.drop 48) 2007 2 7 0 0 = vQ70_48 :=
  Dense.suffix (start := 48) (count := 8) qQ70_56 pQ70_48

private noncomputable def vQ70_40 : Nat :=
  sevenBlock! Q 2007 2 7 0 40 8 vQ70_48

private theorem pQ70_40 :
    Dense.pack ((Q.drop 40).take 8) 2007 2 7 0 vQ70_48 = vQ70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_40 : Dense.pack (Q.drop 40) 2007 2 7 0 0 = vQ70_40 :=
  Dense.suffix (start := 40) (count := 8) qQ70_48 pQ70_40

private noncomputable def vQ70_32 : Nat :=
  sevenBlock! Q 2007 2 7 0 32 8 vQ70_40

private theorem pQ70_32 :
    Dense.pack ((Q.drop 32).take 8) 2007 2 7 0 vQ70_40 = vQ70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_32 : Dense.pack (Q.drop 32) 2007 2 7 0 0 = vQ70_32 :=
  Dense.suffix (start := 32) (count := 8) qQ70_40 pQ70_32

private noncomputable def vQ70_24 : Nat :=
  sevenBlock! Q 2007 2 7 0 24 8 vQ70_32

private theorem pQ70_24 :
    Dense.pack ((Q.drop 24).take 8) 2007 2 7 0 vQ70_32 = vQ70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_24 : Dense.pack (Q.drop 24) 2007 2 7 0 0 = vQ70_24 :=
  Dense.suffix (start := 24) (count := 8) qQ70_32 pQ70_24

private noncomputable def vQ70_16 : Nat :=
  sevenBlock! Q 2007 2 7 0 16 8 vQ70_24

private theorem pQ70_16 :
    Dense.pack ((Q.drop 16).take 8) 2007 2 7 0 vQ70_24 = vQ70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_16 : Dense.pack (Q.drop 16) 2007 2 7 0 0 = vQ70_16 :=
  Dense.suffix (start := 16) (count := 8) qQ70_24 pQ70_16

private noncomputable def vQ70_8 : Nat :=
  sevenBlock! Q 2007 2 7 0 8 8 vQ70_16

private theorem pQ70_8 :
    Dense.pack ((Q.drop 8).take 8) 2007 2 7 0 vQ70_16 = vQ70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_8 : Dense.pack (Q.drop 8) 2007 2 7 0 0 = vQ70_8 :=
  Dense.suffix (start := 8) (count := 8) qQ70_16 pQ70_8

private theorem pQ70_0 : Dense.pack (Q.take 8) 2007 2 7 0 vQ70_8 = vP70_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_0 : Dense.pack Q 2007 2 7 0 0 = vP70_0 :=
  Dense.first (count := 8) qQ70_8 pQ70_0

theorem joinedB70 : Dense.widePack P 2007 2 7 0 0 = Dense.widePack Q 2007 2 7 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP70_0.trans qQ70_0.symm

end Erdos699.Peaks.Eight.P1304Case106
