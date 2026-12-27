module

public import Erdos699.EightEarlyFlip1206PolyBData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 3
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip1206.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP30_104 : Nat :=
  sevenBlock! P 4549 25 3 0 104 5 0

private theorem qP30_104 : Dense.pack (P.drop 104) 4549 25 3 0 0 = vP30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP30_96 : Nat :=
  sevenBlock! P 4549 25 3 0 96 8 vP30_104

private theorem pP30_96 :
    Dense.pack ((P.drop 96).take 8) 4549 25 3 0 vP30_104 = vP30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_96 : Dense.pack (P.drop 96) 4549 25 3 0 0 = vP30_96 :=
  Dense.suffix (start := 96) (count := 8) qP30_104 pP30_96

private noncomputable def vP30_88 : Nat :=
  sevenBlock! P 4549 25 3 0 88 8 vP30_96

private theorem pP30_88 :
    Dense.pack ((P.drop 88).take 8) 4549 25 3 0 vP30_96 = vP30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_88 : Dense.pack (P.drop 88) 4549 25 3 0 0 = vP30_88 :=
  Dense.suffix (start := 88) (count := 8) qP30_96 pP30_88

private noncomputable def vP30_80 : Nat :=
  sevenBlock! P 4549 25 3 0 80 8 vP30_88

private theorem pP30_80 :
    Dense.pack ((P.drop 80).take 8) 4549 25 3 0 vP30_88 = vP30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_80 : Dense.pack (P.drop 80) 4549 25 3 0 0 = vP30_80 :=
  Dense.suffix (start := 80) (count := 8) qP30_88 pP30_80

private noncomputable def vP30_72 : Nat :=
  sevenBlock! P 4549 25 3 0 72 8 vP30_80

private theorem pP30_72 :
    Dense.pack ((P.drop 72).take 8) 4549 25 3 0 vP30_80 = vP30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_72 : Dense.pack (P.drop 72) 4549 25 3 0 0 = vP30_72 :=
  Dense.suffix (start := 72) (count := 8) qP30_80 pP30_72

private noncomputable def vP30_64 : Nat :=
  sevenBlock! P 4549 25 3 0 64 8 vP30_72

private theorem pP30_64 :
    Dense.pack ((P.drop 64).take 8) 4549 25 3 0 vP30_72 = vP30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_64 : Dense.pack (P.drop 64) 4549 25 3 0 0 = vP30_64 :=
  Dense.suffix (start := 64) (count := 8) qP30_72 pP30_64

private noncomputable def vP30_56 : Nat :=
  sevenBlock! P 4549 25 3 0 56 8 vP30_64

private theorem pP30_56 :
    Dense.pack ((P.drop 56).take 8) 4549 25 3 0 vP30_64 = vP30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_56 : Dense.pack (P.drop 56) 4549 25 3 0 0 = vP30_56 :=
  Dense.suffix (start := 56) (count := 8) qP30_64 pP30_56

private noncomputable def vP30_48 : Nat :=
  sevenBlock! P 4549 25 3 0 48 8 vP30_56

private theorem pP30_48 :
    Dense.pack ((P.drop 48).take 8) 4549 25 3 0 vP30_56 = vP30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_48 : Dense.pack (P.drop 48) 4549 25 3 0 0 = vP30_48 :=
  Dense.suffix (start := 48) (count := 8) qP30_56 pP30_48

private noncomputable def vP30_40 : Nat :=
  sevenBlock! P 4549 25 3 0 40 8 vP30_48

private theorem pP30_40 :
    Dense.pack ((P.drop 40).take 8) 4549 25 3 0 vP30_48 = vP30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_40 : Dense.pack (P.drop 40) 4549 25 3 0 0 = vP30_40 :=
  Dense.suffix (start := 40) (count := 8) qP30_48 pP30_40

private noncomputable def vP30_32 : Nat :=
  sevenBlock! P 4549 25 3 0 32 8 vP30_40

private theorem pP30_32 :
    Dense.pack ((P.drop 32).take 8) 4549 25 3 0 vP30_40 = vP30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_32 : Dense.pack (P.drop 32) 4549 25 3 0 0 = vP30_32 :=
  Dense.suffix (start := 32) (count := 8) qP30_40 pP30_32

private noncomputable def vP30_24 : Nat :=
  sevenBlock! P 4549 25 3 0 24 8 vP30_32

private theorem pP30_24 :
    Dense.pack ((P.drop 24).take 8) 4549 25 3 0 vP30_32 = vP30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_24 : Dense.pack (P.drop 24) 4549 25 3 0 0 = vP30_24 :=
  Dense.suffix (start := 24) (count := 8) qP30_32 pP30_24

private noncomputable def vP30_16 : Nat :=
  sevenBlock! P 4549 25 3 0 16 8 vP30_24

private theorem pP30_16 :
    Dense.pack ((P.drop 16).take 8) 4549 25 3 0 vP30_24 = vP30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_16 : Dense.pack (P.drop 16) 4549 25 3 0 0 = vP30_16 :=
  Dense.suffix (start := 16) (count := 8) qP30_24 pP30_16

private noncomputable def vP30_8 : Nat :=
  sevenBlock! P 4549 25 3 0 8 8 vP30_16

private theorem pP30_8 :
    Dense.pack ((P.drop 8).take 8) 4549 25 3 0 vP30_16 = vP30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_8 : Dense.pack (P.drop 8) 4549 25 3 0 0 = vP30_8 :=
  Dense.suffix (start := 8) (count := 8) qP30_16 pP30_8

private noncomputable def vP30_0 : Nat :=
  sevenBlock! P 4549 25 3 0 0 8 vP30_8

private theorem pP30_0 : Dense.pack (P.take 8) 4549 25 3 0 vP30_8 = vP30_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_0 : Dense.pack P 4549 25 3 0 0 = vP30_0 :=
  Dense.first (count := 8) qP30_8 pP30_0

private noncomputable def vQ30_104 : Nat :=
  sevenBlock! Q 4549 25 3 0 104 5 0

private theorem qQ30_104 : Dense.pack (Q.drop 104) 4549 25 3 0 0 = vQ30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ30_96 : Nat :=
  sevenBlock! Q 4549 25 3 0 96 8 vQ30_104

private theorem pQ30_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 25 3 0 vQ30_104 = vQ30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_96 : Dense.pack (Q.drop 96) 4549 25 3 0 0 = vQ30_96 :=
  Dense.suffix (start := 96) (count := 8) qQ30_104 pQ30_96

private noncomputable def vQ30_88 : Nat :=
  sevenBlock! Q 4549 25 3 0 88 8 vQ30_96

private theorem pQ30_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 25 3 0 vQ30_96 = vQ30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_88 : Dense.pack (Q.drop 88) 4549 25 3 0 0 = vQ30_88 :=
  Dense.suffix (start := 88) (count := 8) qQ30_96 pQ30_88

private noncomputable def vQ30_80 : Nat :=
  sevenBlock! Q 4549 25 3 0 80 8 vQ30_88

private theorem pQ30_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 25 3 0 vQ30_88 = vQ30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_80 : Dense.pack (Q.drop 80) 4549 25 3 0 0 = vQ30_80 :=
  Dense.suffix (start := 80) (count := 8) qQ30_88 pQ30_80

private noncomputable def vQ30_72 : Nat :=
  sevenBlock! Q 4549 25 3 0 72 8 vQ30_80

private theorem pQ30_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 25 3 0 vQ30_80 = vQ30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_72 : Dense.pack (Q.drop 72) 4549 25 3 0 0 = vQ30_72 :=
  Dense.suffix (start := 72) (count := 8) qQ30_80 pQ30_72

private noncomputable def vQ30_64 : Nat :=
  sevenBlock! Q 4549 25 3 0 64 8 vQ30_72

private theorem pQ30_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 25 3 0 vQ30_72 = vQ30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_64 : Dense.pack (Q.drop 64) 4549 25 3 0 0 = vQ30_64 :=
  Dense.suffix (start := 64) (count := 8) qQ30_72 pQ30_64

private noncomputable def vQ30_56 : Nat :=
  sevenBlock! Q 4549 25 3 0 56 8 vQ30_64

private theorem pQ30_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 25 3 0 vQ30_64 = vQ30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_56 : Dense.pack (Q.drop 56) 4549 25 3 0 0 = vQ30_56 :=
  Dense.suffix (start := 56) (count := 8) qQ30_64 pQ30_56

private noncomputable def vQ30_48 : Nat :=
  sevenBlock! Q 4549 25 3 0 48 8 vQ30_56

private theorem pQ30_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 25 3 0 vQ30_56 = vQ30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_48 : Dense.pack (Q.drop 48) 4549 25 3 0 0 = vQ30_48 :=
  Dense.suffix (start := 48) (count := 8) qQ30_56 pQ30_48

private noncomputable def vQ30_40 : Nat :=
  sevenBlock! Q 4549 25 3 0 40 8 vQ30_48

private theorem pQ30_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 25 3 0 vQ30_48 = vQ30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_40 : Dense.pack (Q.drop 40) 4549 25 3 0 0 = vQ30_40 :=
  Dense.suffix (start := 40) (count := 8) qQ30_48 pQ30_40

private noncomputable def vQ30_32 : Nat :=
  sevenBlock! Q 4549 25 3 0 32 8 vQ30_40

private theorem pQ30_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 25 3 0 vQ30_40 = vQ30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_32 : Dense.pack (Q.drop 32) 4549 25 3 0 0 = vQ30_32 :=
  Dense.suffix (start := 32) (count := 8) qQ30_40 pQ30_32

private noncomputable def vQ30_24 : Nat :=
  sevenBlock! Q 4549 25 3 0 24 8 vQ30_32

private theorem pQ30_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 25 3 0 vQ30_32 = vQ30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_24 : Dense.pack (Q.drop 24) 4549 25 3 0 0 = vQ30_24 :=
  Dense.suffix (start := 24) (count := 8) qQ30_32 pQ30_24

private noncomputable def vQ30_16 : Nat :=
  sevenBlock! Q 4549 25 3 0 16 8 vQ30_24

private theorem pQ30_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 25 3 0 vQ30_24 = vQ30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_16 : Dense.pack (Q.drop 16) 4549 25 3 0 0 = vQ30_16 :=
  Dense.suffix (start := 16) (count := 8) qQ30_24 pQ30_16

private noncomputable def vQ30_8 : Nat :=
  sevenBlock! Q 4549 25 3 0 8 8 vQ30_16

private theorem pQ30_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 25 3 0 vQ30_16 = vQ30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_8 : Dense.pack (Q.drop 8) 4549 25 3 0 0 = vQ30_8 :=
  Dense.suffix (start := 8) (count := 8) qQ30_16 pQ30_8

private theorem pQ30_0 : Dense.pack (Q.take 8) 4549 25 3 0 vQ30_8 = vP30_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_0 : Dense.pack Q 4549 25 3 0 0 = vP30_0 :=
  Dense.first (count := 8) qQ30_8 pQ30_0

theorem joinedB30 : Dense.widePack P 4549 25 3 0 0 = Dense.widePack Q 4549 25 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP30_0.trans qQ30_0.symm

private noncomputable def vP31_104 : Nat :=
  sevenBlock! P 4549 22 3 1 104 5 0

private theorem qP31_104 : Dense.pack (P.drop 104) 4549 22 3 1 0 = vP31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP31_96 : Nat :=
  sevenBlock! P 4549 22 3 1 96 8 vP31_104

private theorem pP31_96 :
    Dense.pack ((P.drop 96).take 8) 4549 22 3 1 vP31_104 = vP31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_96 : Dense.pack (P.drop 96) 4549 22 3 1 0 = vP31_96 :=
  Dense.suffix (start := 96) (count := 8) qP31_104 pP31_96

private noncomputable def vP31_88 : Nat :=
  sevenBlock! P 4549 22 3 1 88 8 vP31_96

private theorem pP31_88 :
    Dense.pack ((P.drop 88).take 8) 4549 22 3 1 vP31_96 = vP31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_88 : Dense.pack (P.drop 88) 4549 22 3 1 0 = vP31_88 :=
  Dense.suffix (start := 88) (count := 8) qP31_96 pP31_88

private noncomputable def vP31_80 : Nat :=
  sevenBlock! P 4549 22 3 1 80 8 vP31_88

private theorem pP31_80 :
    Dense.pack ((P.drop 80).take 8) 4549 22 3 1 vP31_88 = vP31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_80 : Dense.pack (P.drop 80) 4549 22 3 1 0 = vP31_80 :=
  Dense.suffix (start := 80) (count := 8) qP31_88 pP31_80

private noncomputable def vP31_72 : Nat :=
  sevenBlock! P 4549 22 3 1 72 8 vP31_80

private theorem pP31_72 :
    Dense.pack ((P.drop 72).take 8) 4549 22 3 1 vP31_80 = vP31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_72 : Dense.pack (P.drop 72) 4549 22 3 1 0 = vP31_72 :=
  Dense.suffix (start := 72) (count := 8) qP31_80 pP31_72

private noncomputable def vP31_64 : Nat :=
  sevenBlock! P 4549 22 3 1 64 8 vP31_72

private theorem pP31_64 :
    Dense.pack ((P.drop 64).take 8) 4549 22 3 1 vP31_72 = vP31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_64 : Dense.pack (P.drop 64) 4549 22 3 1 0 = vP31_64 :=
  Dense.suffix (start := 64) (count := 8) qP31_72 pP31_64

private noncomputable def vP31_56 : Nat :=
  sevenBlock! P 4549 22 3 1 56 8 vP31_64

private theorem pP31_56 :
    Dense.pack ((P.drop 56).take 8) 4549 22 3 1 vP31_64 = vP31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_56 : Dense.pack (P.drop 56) 4549 22 3 1 0 = vP31_56 :=
  Dense.suffix (start := 56) (count := 8) qP31_64 pP31_56

private noncomputable def vP31_48 : Nat :=
  sevenBlock! P 4549 22 3 1 48 8 vP31_56

private theorem pP31_48 :
    Dense.pack ((P.drop 48).take 8) 4549 22 3 1 vP31_56 = vP31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_48 : Dense.pack (P.drop 48) 4549 22 3 1 0 = vP31_48 :=
  Dense.suffix (start := 48) (count := 8) qP31_56 pP31_48

private noncomputable def vP31_40 : Nat :=
  sevenBlock! P 4549 22 3 1 40 8 vP31_48

private theorem pP31_40 :
    Dense.pack ((P.drop 40).take 8) 4549 22 3 1 vP31_48 = vP31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_40 : Dense.pack (P.drop 40) 4549 22 3 1 0 = vP31_40 :=
  Dense.suffix (start := 40) (count := 8) qP31_48 pP31_40

private noncomputable def vP31_32 : Nat :=
  sevenBlock! P 4549 22 3 1 32 8 vP31_40

private theorem pP31_32 :
    Dense.pack ((P.drop 32).take 8) 4549 22 3 1 vP31_40 = vP31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_32 : Dense.pack (P.drop 32) 4549 22 3 1 0 = vP31_32 :=
  Dense.suffix (start := 32) (count := 8) qP31_40 pP31_32

private noncomputable def vP31_24 : Nat :=
  sevenBlock! P 4549 22 3 1 24 8 vP31_32

private theorem pP31_24 :
    Dense.pack ((P.drop 24).take 8) 4549 22 3 1 vP31_32 = vP31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_24 : Dense.pack (P.drop 24) 4549 22 3 1 0 = vP31_24 :=
  Dense.suffix (start := 24) (count := 8) qP31_32 pP31_24

private noncomputable def vP31_16 : Nat :=
  sevenBlock! P 4549 22 3 1 16 8 vP31_24

private theorem pP31_16 :
    Dense.pack ((P.drop 16).take 8) 4549 22 3 1 vP31_24 = vP31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_16 : Dense.pack (P.drop 16) 4549 22 3 1 0 = vP31_16 :=
  Dense.suffix (start := 16) (count := 8) qP31_24 pP31_16

private noncomputable def vP31_8 : Nat :=
  sevenBlock! P 4549 22 3 1 8 8 vP31_16

private theorem pP31_8 :
    Dense.pack ((P.drop 8).take 8) 4549 22 3 1 vP31_16 = vP31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_8 : Dense.pack (P.drop 8) 4549 22 3 1 0 = vP31_8 :=
  Dense.suffix (start := 8) (count := 8) qP31_16 pP31_8

private noncomputable def vP31_0 : Nat :=
  sevenBlock! P 4549 22 3 1 0 8 vP31_8

private theorem pP31_0 : Dense.pack (P.take 8) 4549 22 3 1 vP31_8 = vP31_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_0 : Dense.pack P 4549 22 3 1 0 = vP31_0 :=
  Dense.first (count := 8) qP31_8 pP31_0

private noncomputable def vQ31_104 : Nat :=
  sevenBlock! Q 4549 22 3 1 104 5 0

private theorem qQ31_104 : Dense.pack (Q.drop 104) 4549 22 3 1 0 = vQ31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ31_96 : Nat :=
  sevenBlock! Q 4549 22 3 1 96 8 vQ31_104

private theorem pQ31_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 22 3 1 vQ31_104 = vQ31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_96 : Dense.pack (Q.drop 96) 4549 22 3 1 0 = vQ31_96 :=
  Dense.suffix (start := 96) (count := 8) qQ31_104 pQ31_96

private noncomputable def vQ31_88 : Nat :=
  sevenBlock! Q 4549 22 3 1 88 8 vQ31_96

private theorem pQ31_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 22 3 1 vQ31_96 = vQ31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_88 : Dense.pack (Q.drop 88) 4549 22 3 1 0 = vQ31_88 :=
  Dense.suffix (start := 88) (count := 8) qQ31_96 pQ31_88

private noncomputable def vQ31_80 : Nat :=
  sevenBlock! Q 4549 22 3 1 80 8 vQ31_88

private theorem pQ31_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 22 3 1 vQ31_88 = vQ31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_80 : Dense.pack (Q.drop 80) 4549 22 3 1 0 = vQ31_80 :=
  Dense.suffix (start := 80) (count := 8) qQ31_88 pQ31_80

private noncomputable def vQ31_72 : Nat :=
  sevenBlock! Q 4549 22 3 1 72 8 vQ31_80

private theorem pQ31_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 22 3 1 vQ31_80 = vQ31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_72 : Dense.pack (Q.drop 72) 4549 22 3 1 0 = vQ31_72 :=
  Dense.suffix (start := 72) (count := 8) qQ31_80 pQ31_72

private noncomputable def vQ31_64 : Nat :=
  sevenBlock! Q 4549 22 3 1 64 8 vQ31_72

private theorem pQ31_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 22 3 1 vQ31_72 = vQ31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_64 : Dense.pack (Q.drop 64) 4549 22 3 1 0 = vQ31_64 :=
  Dense.suffix (start := 64) (count := 8) qQ31_72 pQ31_64

private noncomputable def vQ31_56 : Nat :=
  sevenBlock! Q 4549 22 3 1 56 8 vQ31_64

private theorem pQ31_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 22 3 1 vQ31_64 = vQ31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_56 : Dense.pack (Q.drop 56) 4549 22 3 1 0 = vQ31_56 :=
  Dense.suffix (start := 56) (count := 8) qQ31_64 pQ31_56

private noncomputable def vQ31_48 : Nat :=
  sevenBlock! Q 4549 22 3 1 48 8 vQ31_56

private theorem pQ31_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 22 3 1 vQ31_56 = vQ31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_48 : Dense.pack (Q.drop 48) 4549 22 3 1 0 = vQ31_48 :=
  Dense.suffix (start := 48) (count := 8) qQ31_56 pQ31_48

private noncomputable def vQ31_40 : Nat :=
  sevenBlock! Q 4549 22 3 1 40 8 vQ31_48

private theorem pQ31_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 22 3 1 vQ31_48 = vQ31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_40 : Dense.pack (Q.drop 40) 4549 22 3 1 0 = vQ31_40 :=
  Dense.suffix (start := 40) (count := 8) qQ31_48 pQ31_40

private noncomputable def vQ31_32 : Nat :=
  sevenBlock! Q 4549 22 3 1 32 8 vQ31_40

private theorem pQ31_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 22 3 1 vQ31_40 = vQ31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_32 : Dense.pack (Q.drop 32) 4549 22 3 1 0 = vQ31_32 :=
  Dense.suffix (start := 32) (count := 8) qQ31_40 pQ31_32

private noncomputable def vQ31_24 : Nat :=
  sevenBlock! Q 4549 22 3 1 24 8 vQ31_32

private theorem pQ31_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 22 3 1 vQ31_32 = vQ31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_24 : Dense.pack (Q.drop 24) 4549 22 3 1 0 = vQ31_24 :=
  Dense.suffix (start := 24) (count := 8) qQ31_32 pQ31_24

private noncomputable def vQ31_16 : Nat :=
  sevenBlock! Q 4549 22 3 1 16 8 vQ31_24

private theorem pQ31_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 22 3 1 vQ31_24 = vQ31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_16 : Dense.pack (Q.drop 16) 4549 22 3 1 0 = vQ31_16 :=
  Dense.suffix (start := 16) (count := 8) qQ31_24 pQ31_16

private noncomputable def vQ31_8 : Nat :=
  sevenBlock! Q 4549 22 3 1 8 8 vQ31_16

private theorem pQ31_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 22 3 1 vQ31_16 = vQ31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_8 : Dense.pack (Q.drop 8) 4549 22 3 1 0 = vQ31_8 :=
  Dense.suffix (start := 8) (count := 8) qQ31_16 pQ31_8

private theorem pQ31_0 : Dense.pack (Q.take 8) 4549 22 3 1 vQ31_8 = vP31_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_0 : Dense.pack Q 4549 22 3 1 0 = vP31_0 :=
  Dense.first (count := 8) qQ31_8 pQ31_0

theorem joinedB31 : Dense.widePack P 4549 22 3 1 0 = Dense.widePack Q 4549 22 3 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP31_0.trans qQ31_0.symm

private noncomputable def vP32_104 : Nat :=
  sevenBlock! P 4549 21 3 2 104 5 0

private theorem qP32_104 : Dense.pack (P.drop 104) 4549 21 3 2 0 = vP32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP32_96 : Nat :=
  sevenBlock! P 4549 21 3 2 96 8 vP32_104

private theorem pP32_96 :
    Dense.pack ((P.drop 96).take 8) 4549 21 3 2 vP32_104 = vP32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_96 : Dense.pack (P.drop 96) 4549 21 3 2 0 = vP32_96 :=
  Dense.suffix (start := 96) (count := 8) qP32_104 pP32_96

private noncomputable def vP32_88 : Nat :=
  sevenBlock! P 4549 21 3 2 88 8 vP32_96

private theorem pP32_88 :
    Dense.pack ((P.drop 88).take 8) 4549 21 3 2 vP32_96 = vP32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_88 : Dense.pack (P.drop 88) 4549 21 3 2 0 = vP32_88 :=
  Dense.suffix (start := 88) (count := 8) qP32_96 pP32_88

private noncomputable def vP32_80 : Nat :=
  sevenBlock! P 4549 21 3 2 80 8 vP32_88

private theorem pP32_80 :
    Dense.pack ((P.drop 80).take 8) 4549 21 3 2 vP32_88 = vP32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_80 : Dense.pack (P.drop 80) 4549 21 3 2 0 = vP32_80 :=
  Dense.suffix (start := 80) (count := 8) qP32_88 pP32_80

private noncomputable def vP32_72 : Nat :=
  sevenBlock! P 4549 21 3 2 72 8 vP32_80

private theorem pP32_72 :
    Dense.pack ((P.drop 72).take 8) 4549 21 3 2 vP32_80 = vP32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_72 : Dense.pack (P.drop 72) 4549 21 3 2 0 = vP32_72 :=
  Dense.suffix (start := 72) (count := 8) qP32_80 pP32_72

private noncomputable def vP32_64 : Nat :=
  sevenBlock! P 4549 21 3 2 64 8 vP32_72

private theorem pP32_64 :
    Dense.pack ((P.drop 64).take 8) 4549 21 3 2 vP32_72 = vP32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_64 : Dense.pack (P.drop 64) 4549 21 3 2 0 = vP32_64 :=
  Dense.suffix (start := 64) (count := 8) qP32_72 pP32_64

private noncomputable def vP32_56 : Nat :=
  sevenBlock! P 4549 21 3 2 56 8 vP32_64

private theorem pP32_56 :
    Dense.pack ((P.drop 56).take 8) 4549 21 3 2 vP32_64 = vP32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_56 : Dense.pack (P.drop 56) 4549 21 3 2 0 = vP32_56 :=
  Dense.suffix (start := 56) (count := 8) qP32_64 pP32_56

private noncomputable def vP32_48 : Nat :=
  sevenBlock! P 4549 21 3 2 48 8 vP32_56

private theorem pP32_48 :
    Dense.pack ((P.drop 48).take 8) 4549 21 3 2 vP32_56 = vP32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_48 : Dense.pack (P.drop 48) 4549 21 3 2 0 = vP32_48 :=
  Dense.suffix (start := 48) (count := 8) qP32_56 pP32_48

private noncomputable def vP32_40 : Nat :=
  sevenBlock! P 4549 21 3 2 40 8 vP32_48

private theorem pP32_40 :
    Dense.pack ((P.drop 40).take 8) 4549 21 3 2 vP32_48 = vP32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_40 : Dense.pack (P.drop 40) 4549 21 3 2 0 = vP32_40 :=
  Dense.suffix (start := 40) (count := 8) qP32_48 pP32_40

private noncomputable def vP32_32 : Nat :=
  sevenBlock! P 4549 21 3 2 32 8 vP32_40

private theorem pP32_32 :
    Dense.pack ((P.drop 32).take 8) 4549 21 3 2 vP32_40 = vP32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_32 : Dense.pack (P.drop 32) 4549 21 3 2 0 = vP32_32 :=
  Dense.suffix (start := 32) (count := 8) qP32_40 pP32_32

private noncomputable def vP32_24 : Nat :=
  sevenBlock! P 4549 21 3 2 24 8 vP32_32

private theorem pP32_24 :
    Dense.pack ((P.drop 24).take 8) 4549 21 3 2 vP32_32 = vP32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_24 : Dense.pack (P.drop 24) 4549 21 3 2 0 = vP32_24 :=
  Dense.suffix (start := 24) (count := 8) qP32_32 pP32_24

private noncomputable def vP32_16 : Nat :=
  sevenBlock! P 4549 21 3 2 16 8 vP32_24

private theorem pP32_16 :
    Dense.pack ((P.drop 16).take 8) 4549 21 3 2 vP32_24 = vP32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_16 : Dense.pack (P.drop 16) 4549 21 3 2 0 = vP32_16 :=
  Dense.suffix (start := 16) (count := 8) qP32_24 pP32_16

private noncomputable def vP32_8 : Nat :=
  sevenBlock! P 4549 21 3 2 8 8 vP32_16

private theorem pP32_8 :
    Dense.pack ((P.drop 8).take 8) 4549 21 3 2 vP32_16 = vP32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_8 : Dense.pack (P.drop 8) 4549 21 3 2 0 = vP32_8 :=
  Dense.suffix (start := 8) (count := 8) qP32_16 pP32_8

private noncomputable def vP32_0 : Nat :=
  sevenBlock! P 4549 21 3 2 0 8 vP32_8

private theorem pP32_0 : Dense.pack (P.take 8) 4549 21 3 2 vP32_8 = vP32_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_0 : Dense.pack P 4549 21 3 2 0 = vP32_0 :=
  Dense.first (count := 8) qP32_8 pP32_0

private noncomputable def vQ32_104 : Nat :=
  sevenBlock! Q 4549 21 3 2 104 5 0

private theorem qQ32_104 : Dense.pack (Q.drop 104) 4549 21 3 2 0 = vQ32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ32_96 : Nat :=
  sevenBlock! Q 4549 21 3 2 96 8 vQ32_104

private theorem pQ32_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 21 3 2 vQ32_104 = vQ32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_96 : Dense.pack (Q.drop 96) 4549 21 3 2 0 = vQ32_96 :=
  Dense.suffix (start := 96) (count := 8) qQ32_104 pQ32_96

private noncomputable def vQ32_88 : Nat :=
  sevenBlock! Q 4549 21 3 2 88 8 vQ32_96

private theorem pQ32_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 21 3 2 vQ32_96 = vQ32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_88 : Dense.pack (Q.drop 88) 4549 21 3 2 0 = vQ32_88 :=
  Dense.suffix (start := 88) (count := 8) qQ32_96 pQ32_88

private noncomputable def vQ32_80 : Nat :=
  sevenBlock! Q 4549 21 3 2 80 8 vQ32_88

private theorem pQ32_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 21 3 2 vQ32_88 = vQ32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_80 : Dense.pack (Q.drop 80) 4549 21 3 2 0 = vQ32_80 :=
  Dense.suffix (start := 80) (count := 8) qQ32_88 pQ32_80

private noncomputable def vQ32_72 : Nat :=
  sevenBlock! Q 4549 21 3 2 72 8 vQ32_80

private theorem pQ32_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 21 3 2 vQ32_80 = vQ32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_72 : Dense.pack (Q.drop 72) 4549 21 3 2 0 = vQ32_72 :=
  Dense.suffix (start := 72) (count := 8) qQ32_80 pQ32_72

private noncomputable def vQ32_64 : Nat :=
  sevenBlock! Q 4549 21 3 2 64 8 vQ32_72

private theorem pQ32_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 21 3 2 vQ32_72 = vQ32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_64 : Dense.pack (Q.drop 64) 4549 21 3 2 0 = vQ32_64 :=
  Dense.suffix (start := 64) (count := 8) qQ32_72 pQ32_64

private noncomputable def vQ32_56 : Nat :=
  sevenBlock! Q 4549 21 3 2 56 8 vQ32_64

private theorem pQ32_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 21 3 2 vQ32_64 = vQ32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_56 : Dense.pack (Q.drop 56) 4549 21 3 2 0 = vQ32_56 :=
  Dense.suffix (start := 56) (count := 8) qQ32_64 pQ32_56

private noncomputable def vQ32_48 : Nat :=
  sevenBlock! Q 4549 21 3 2 48 8 vQ32_56

private theorem pQ32_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 21 3 2 vQ32_56 = vQ32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_48 : Dense.pack (Q.drop 48) 4549 21 3 2 0 = vQ32_48 :=
  Dense.suffix (start := 48) (count := 8) qQ32_56 pQ32_48

private noncomputable def vQ32_40 : Nat :=
  sevenBlock! Q 4549 21 3 2 40 8 vQ32_48

private theorem pQ32_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 21 3 2 vQ32_48 = vQ32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_40 : Dense.pack (Q.drop 40) 4549 21 3 2 0 = vQ32_40 :=
  Dense.suffix (start := 40) (count := 8) qQ32_48 pQ32_40

private noncomputable def vQ32_32 : Nat :=
  sevenBlock! Q 4549 21 3 2 32 8 vQ32_40

private theorem pQ32_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 21 3 2 vQ32_40 = vQ32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_32 : Dense.pack (Q.drop 32) 4549 21 3 2 0 = vQ32_32 :=
  Dense.suffix (start := 32) (count := 8) qQ32_40 pQ32_32

private noncomputable def vQ32_24 : Nat :=
  sevenBlock! Q 4549 21 3 2 24 8 vQ32_32

private theorem pQ32_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 21 3 2 vQ32_32 = vQ32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_24 : Dense.pack (Q.drop 24) 4549 21 3 2 0 = vQ32_24 :=
  Dense.suffix (start := 24) (count := 8) qQ32_32 pQ32_24

private noncomputable def vQ32_16 : Nat :=
  sevenBlock! Q 4549 21 3 2 16 8 vQ32_24

private theorem pQ32_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 21 3 2 vQ32_24 = vQ32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_16 : Dense.pack (Q.drop 16) 4549 21 3 2 0 = vQ32_16 :=
  Dense.suffix (start := 16) (count := 8) qQ32_24 pQ32_16

private noncomputable def vQ32_8 : Nat :=
  sevenBlock! Q 4549 21 3 2 8 8 vQ32_16

private theorem pQ32_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 21 3 2 vQ32_16 = vQ32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_8 : Dense.pack (Q.drop 8) 4549 21 3 2 0 = vQ32_8 :=
  Dense.suffix (start := 8) (count := 8) qQ32_16 pQ32_8

private theorem pQ32_0 : Dense.pack (Q.take 8) 4549 21 3 2 vQ32_8 = vP32_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_0 : Dense.pack Q 4549 21 3 2 0 = vP32_0 :=
  Dense.first (count := 8) qQ32_8 pQ32_0

theorem joinedB32 : Dense.widePack P 4549 21 3 2 0 = Dense.widePack Q 4549 21 3 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP32_0.trans qQ32_0.symm

private noncomputable def vP33_104 : Nat :=
  sevenBlock! P 4549 10 3 3 104 5 0

private theorem qP33_104 : Dense.pack (P.drop 104) 4549 10 3 3 0 = vP33_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP33_96 : Nat :=
  sevenBlock! P 4549 10 3 3 96 8 vP33_104

private theorem pP33_96 :
    Dense.pack ((P.drop 96).take 8) 4549 10 3 3 vP33_104 = vP33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_96 : Dense.pack (P.drop 96) 4549 10 3 3 0 = vP33_96 :=
  Dense.suffix (start := 96) (count := 8) qP33_104 pP33_96

private noncomputable def vP33_88 : Nat :=
  sevenBlock! P 4549 10 3 3 88 8 vP33_96

private theorem pP33_88 :
    Dense.pack ((P.drop 88).take 8) 4549 10 3 3 vP33_96 = vP33_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_88 : Dense.pack (P.drop 88) 4549 10 3 3 0 = vP33_88 :=
  Dense.suffix (start := 88) (count := 8) qP33_96 pP33_88

private noncomputable def vP33_80 : Nat :=
  sevenBlock! P 4549 10 3 3 80 8 vP33_88

private theorem pP33_80 :
    Dense.pack ((P.drop 80).take 8) 4549 10 3 3 vP33_88 = vP33_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_80 : Dense.pack (P.drop 80) 4549 10 3 3 0 = vP33_80 :=
  Dense.suffix (start := 80) (count := 8) qP33_88 pP33_80

private noncomputable def vP33_72 : Nat :=
  sevenBlock! P 4549 10 3 3 72 8 vP33_80

private theorem pP33_72 :
    Dense.pack ((P.drop 72).take 8) 4549 10 3 3 vP33_80 = vP33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_72 : Dense.pack (P.drop 72) 4549 10 3 3 0 = vP33_72 :=
  Dense.suffix (start := 72) (count := 8) qP33_80 pP33_72

private noncomputable def vP33_64 : Nat :=
  sevenBlock! P 4549 10 3 3 64 8 vP33_72

private theorem pP33_64 :
    Dense.pack ((P.drop 64).take 8) 4549 10 3 3 vP33_72 = vP33_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_64 : Dense.pack (P.drop 64) 4549 10 3 3 0 = vP33_64 :=
  Dense.suffix (start := 64) (count := 8) qP33_72 pP33_64

private noncomputable def vP33_56 : Nat :=
  sevenBlock! P 4549 10 3 3 56 8 vP33_64

private theorem pP33_56 :
    Dense.pack ((P.drop 56).take 8) 4549 10 3 3 vP33_64 = vP33_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_56 : Dense.pack (P.drop 56) 4549 10 3 3 0 = vP33_56 :=
  Dense.suffix (start := 56) (count := 8) qP33_64 pP33_56

private noncomputable def vP33_48 : Nat :=
  sevenBlock! P 4549 10 3 3 48 8 vP33_56

private theorem pP33_48 :
    Dense.pack ((P.drop 48).take 8) 4549 10 3 3 vP33_56 = vP33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_48 : Dense.pack (P.drop 48) 4549 10 3 3 0 = vP33_48 :=
  Dense.suffix (start := 48) (count := 8) qP33_56 pP33_48

private noncomputable def vP33_40 : Nat :=
  sevenBlock! P 4549 10 3 3 40 8 vP33_48

private theorem pP33_40 :
    Dense.pack ((P.drop 40).take 8) 4549 10 3 3 vP33_48 = vP33_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_40 : Dense.pack (P.drop 40) 4549 10 3 3 0 = vP33_40 :=
  Dense.suffix (start := 40) (count := 8) qP33_48 pP33_40

private noncomputable def vP33_32 : Nat :=
  sevenBlock! P 4549 10 3 3 32 8 vP33_40

private theorem pP33_32 :
    Dense.pack ((P.drop 32).take 8) 4549 10 3 3 vP33_40 = vP33_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_32 : Dense.pack (P.drop 32) 4549 10 3 3 0 = vP33_32 :=
  Dense.suffix (start := 32) (count := 8) qP33_40 pP33_32

private noncomputable def vP33_24 : Nat :=
  sevenBlock! P 4549 10 3 3 24 8 vP33_32

private theorem pP33_24 :
    Dense.pack ((P.drop 24).take 8) 4549 10 3 3 vP33_32 = vP33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_24 : Dense.pack (P.drop 24) 4549 10 3 3 0 = vP33_24 :=
  Dense.suffix (start := 24) (count := 8) qP33_32 pP33_24

private noncomputable def vP33_16 : Nat :=
  sevenBlock! P 4549 10 3 3 16 8 vP33_24

private theorem pP33_16 :
    Dense.pack ((P.drop 16).take 8) 4549 10 3 3 vP33_24 = vP33_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_16 : Dense.pack (P.drop 16) 4549 10 3 3 0 = vP33_16 :=
  Dense.suffix (start := 16) (count := 8) qP33_24 pP33_16

private noncomputable def vP33_8 : Nat :=
  sevenBlock! P 4549 10 3 3 8 8 vP33_16

private theorem pP33_8 :
    Dense.pack ((P.drop 8).take 8) 4549 10 3 3 vP33_16 = vP33_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_8 : Dense.pack (P.drop 8) 4549 10 3 3 0 = vP33_8 :=
  Dense.suffix (start := 8) (count := 8) qP33_16 pP33_8

private noncomputable def vP33_0 : Nat :=
  sevenBlock! P 4549 10 3 3 0 8 vP33_8

private theorem pP33_0 : Dense.pack (P.take 8) 4549 10 3 3 vP33_8 = vP33_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_0 : Dense.pack P 4549 10 3 3 0 = vP33_0 :=
  Dense.first (count := 8) qP33_8 pP33_0

private noncomputable def vQ33_104 : Nat :=
  sevenBlock! Q 4549 10 3 3 104 5 0

private theorem qQ33_104 : Dense.pack (Q.drop 104) 4549 10 3 3 0 = vQ33_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ33_96 : Nat :=
  sevenBlock! Q 4549 10 3 3 96 8 vQ33_104

private theorem pQ33_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 10 3 3 vQ33_104 = vQ33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_96 : Dense.pack (Q.drop 96) 4549 10 3 3 0 = vQ33_96 :=
  Dense.suffix (start := 96) (count := 8) qQ33_104 pQ33_96

private noncomputable def vQ33_88 : Nat :=
  sevenBlock! Q 4549 10 3 3 88 8 vQ33_96

private theorem pQ33_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 10 3 3 vQ33_96 = vQ33_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_88 : Dense.pack (Q.drop 88) 4549 10 3 3 0 = vQ33_88 :=
  Dense.suffix (start := 88) (count := 8) qQ33_96 pQ33_88

private noncomputable def vQ33_80 : Nat :=
  sevenBlock! Q 4549 10 3 3 80 8 vQ33_88

private theorem pQ33_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 10 3 3 vQ33_88 = vQ33_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_80 : Dense.pack (Q.drop 80) 4549 10 3 3 0 = vQ33_80 :=
  Dense.suffix (start := 80) (count := 8) qQ33_88 pQ33_80

private noncomputable def vQ33_72 : Nat :=
  sevenBlock! Q 4549 10 3 3 72 8 vQ33_80

private theorem pQ33_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 10 3 3 vQ33_80 = vQ33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_72 : Dense.pack (Q.drop 72) 4549 10 3 3 0 = vQ33_72 :=
  Dense.suffix (start := 72) (count := 8) qQ33_80 pQ33_72

private noncomputable def vQ33_64 : Nat :=
  sevenBlock! Q 4549 10 3 3 64 8 vQ33_72

private theorem pQ33_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 10 3 3 vQ33_72 = vQ33_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_64 : Dense.pack (Q.drop 64) 4549 10 3 3 0 = vQ33_64 :=
  Dense.suffix (start := 64) (count := 8) qQ33_72 pQ33_64

private noncomputable def vQ33_56 : Nat :=
  sevenBlock! Q 4549 10 3 3 56 8 vQ33_64

private theorem pQ33_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 10 3 3 vQ33_64 = vQ33_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_56 : Dense.pack (Q.drop 56) 4549 10 3 3 0 = vQ33_56 :=
  Dense.suffix (start := 56) (count := 8) qQ33_64 pQ33_56

private noncomputable def vQ33_48 : Nat :=
  sevenBlock! Q 4549 10 3 3 48 8 vQ33_56

private theorem pQ33_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 10 3 3 vQ33_56 = vQ33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_48 : Dense.pack (Q.drop 48) 4549 10 3 3 0 = vQ33_48 :=
  Dense.suffix (start := 48) (count := 8) qQ33_56 pQ33_48

private noncomputable def vQ33_40 : Nat :=
  sevenBlock! Q 4549 10 3 3 40 8 vQ33_48

private theorem pQ33_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 10 3 3 vQ33_48 = vQ33_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_40 : Dense.pack (Q.drop 40) 4549 10 3 3 0 = vQ33_40 :=
  Dense.suffix (start := 40) (count := 8) qQ33_48 pQ33_40

private noncomputable def vQ33_32 : Nat :=
  sevenBlock! Q 4549 10 3 3 32 8 vQ33_40

private theorem pQ33_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 10 3 3 vQ33_40 = vQ33_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_32 : Dense.pack (Q.drop 32) 4549 10 3 3 0 = vQ33_32 :=
  Dense.suffix (start := 32) (count := 8) qQ33_40 pQ33_32

private noncomputable def vQ33_24 : Nat :=
  sevenBlock! Q 4549 10 3 3 24 8 vQ33_32

private theorem pQ33_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 10 3 3 vQ33_32 = vQ33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_24 : Dense.pack (Q.drop 24) 4549 10 3 3 0 = vQ33_24 :=
  Dense.suffix (start := 24) (count := 8) qQ33_32 pQ33_24

private noncomputable def vQ33_16 : Nat :=
  sevenBlock! Q 4549 10 3 3 16 8 vQ33_24

private theorem pQ33_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 10 3 3 vQ33_24 = vQ33_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_16 : Dense.pack (Q.drop 16) 4549 10 3 3 0 = vQ33_16 :=
  Dense.suffix (start := 16) (count := 8) qQ33_24 pQ33_16

private noncomputable def vQ33_8 : Nat :=
  sevenBlock! Q 4549 10 3 3 8 8 vQ33_16

private theorem pQ33_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 10 3 3 vQ33_16 = vQ33_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_8 : Dense.pack (Q.drop 8) 4549 10 3 3 0 = vQ33_8 :=
  Dense.suffix (start := 8) (count := 8) qQ33_16 pQ33_8

private theorem pQ33_0 : Dense.pack (Q.take 8) 4549 10 3 3 vQ33_8 = vP33_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_0 : Dense.pack Q 4549 10 3 3 0 = vP33_0 :=
  Dense.first (count := 8) qQ33_8 pQ33_0

theorem joinedB33 : Dense.widePack P 4549 10 3 3 0 = Dense.widePack Q 4549 10 3 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP33_0.trans qQ33_0.symm

private noncomputable def vP34_104 : Nat :=
  sevenBlock! P 4549 29 3 4 104 5 0

private theorem qP34_104 : Dense.pack (P.drop 104) 4549 29 3 4 0 = vP34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP34_96 : Nat :=
  sevenBlock! P 4549 29 3 4 96 8 vP34_104

private theorem pP34_96 :
    Dense.pack ((P.drop 96).take 8) 4549 29 3 4 vP34_104 = vP34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_96 : Dense.pack (P.drop 96) 4549 29 3 4 0 = vP34_96 :=
  Dense.suffix (start := 96) (count := 8) qP34_104 pP34_96

private noncomputable def vP34_88 : Nat :=
  sevenBlock! P 4549 29 3 4 88 8 vP34_96

private theorem pP34_88 :
    Dense.pack ((P.drop 88).take 8) 4549 29 3 4 vP34_96 = vP34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_88 : Dense.pack (P.drop 88) 4549 29 3 4 0 = vP34_88 :=
  Dense.suffix (start := 88) (count := 8) qP34_96 pP34_88

private noncomputable def vP34_80 : Nat :=
  sevenBlock! P 4549 29 3 4 80 8 vP34_88

private theorem pP34_80 :
    Dense.pack ((P.drop 80).take 8) 4549 29 3 4 vP34_88 = vP34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_80 : Dense.pack (P.drop 80) 4549 29 3 4 0 = vP34_80 :=
  Dense.suffix (start := 80) (count := 8) qP34_88 pP34_80

private noncomputable def vP34_72 : Nat :=
  sevenBlock! P 4549 29 3 4 72 8 vP34_80

private theorem pP34_72 :
    Dense.pack ((P.drop 72).take 8) 4549 29 3 4 vP34_80 = vP34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_72 : Dense.pack (P.drop 72) 4549 29 3 4 0 = vP34_72 :=
  Dense.suffix (start := 72) (count := 8) qP34_80 pP34_72

private noncomputable def vP34_64 : Nat :=
  sevenBlock! P 4549 29 3 4 64 8 vP34_72

private theorem pP34_64 :
    Dense.pack ((P.drop 64).take 8) 4549 29 3 4 vP34_72 = vP34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_64 : Dense.pack (P.drop 64) 4549 29 3 4 0 = vP34_64 :=
  Dense.suffix (start := 64) (count := 8) qP34_72 pP34_64

private noncomputable def vP34_56 : Nat :=
  sevenBlock! P 4549 29 3 4 56 8 vP34_64

private theorem pP34_56 :
    Dense.pack ((P.drop 56).take 8) 4549 29 3 4 vP34_64 = vP34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_56 : Dense.pack (P.drop 56) 4549 29 3 4 0 = vP34_56 :=
  Dense.suffix (start := 56) (count := 8) qP34_64 pP34_56

private noncomputable def vP34_48 : Nat :=
  sevenBlock! P 4549 29 3 4 48 8 vP34_56

private theorem pP34_48 :
    Dense.pack ((P.drop 48).take 8) 4549 29 3 4 vP34_56 = vP34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_48 : Dense.pack (P.drop 48) 4549 29 3 4 0 = vP34_48 :=
  Dense.suffix (start := 48) (count := 8) qP34_56 pP34_48

private noncomputable def vP34_40 : Nat :=
  sevenBlock! P 4549 29 3 4 40 8 vP34_48

private theorem pP34_40 :
    Dense.pack ((P.drop 40).take 8) 4549 29 3 4 vP34_48 = vP34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_40 : Dense.pack (P.drop 40) 4549 29 3 4 0 = vP34_40 :=
  Dense.suffix (start := 40) (count := 8) qP34_48 pP34_40

private noncomputable def vP34_32 : Nat :=
  sevenBlock! P 4549 29 3 4 32 8 vP34_40

private theorem pP34_32 :
    Dense.pack ((P.drop 32).take 8) 4549 29 3 4 vP34_40 = vP34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_32 : Dense.pack (P.drop 32) 4549 29 3 4 0 = vP34_32 :=
  Dense.suffix (start := 32) (count := 8) qP34_40 pP34_32

private noncomputable def vP34_24 : Nat :=
  sevenBlock! P 4549 29 3 4 24 8 vP34_32

private theorem pP34_24 :
    Dense.pack ((P.drop 24).take 8) 4549 29 3 4 vP34_32 = vP34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_24 : Dense.pack (P.drop 24) 4549 29 3 4 0 = vP34_24 :=
  Dense.suffix (start := 24) (count := 8) qP34_32 pP34_24

private noncomputable def vP34_16 : Nat :=
  sevenBlock! P 4549 29 3 4 16 8 vP34_24

private theorem pP34_16 :
    Dense.pack ((P.drop 16).take 8) 4549 29 3 4 vP34_24 = vP34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_16 : Dense.pack (P.drop 16) 4549 29 3 4 0 = vP34_16 :=
  Dense.suffix (start := 16) (count := 8) qP34_24 pP34_16

private noncomputable def vP34_8 : Nat :=
  sevenBlock! P 4549 29 3 4 8 8 vP34_16

private theorem pP34_8 :
    Dense.pack ((P.drop 8).take 8) 4549 29 3 4 vP34_16 = vP34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_8 : Dense.pack (P.drop 8) 4549 29 3 4 0 = vP34_8 :=
  Dense.suffix (start := 8) (count := 8) qP34_16 pP34_8

private noncomputable def vP34_0 : Nat :=
  sevenBlock! P 4549 29 3 4 0 8 vP34_8

private theorem pP34_0 : Dense.pack (P.take 8) 4549 29 3 4 vP34_8 = vP34_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_0 : Dense.pack P 4549 29 3 4 0 = vP34_0 :=
  Dense.first (count := 8) qP34_8 pP34_0

private noncomputable def vQ34_104 : Nat :=
  sevenBlock! Q 4549 29 3 4 104 5 0

private theorem qQ34_104 : Dense.pack (Q.drop 104) 4549 29 3 4 0 = vQ34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ34_96 : Nat :=
  sevenBlock! Q 4549 29 3 4 96 8 vQ34_104

private theorem pQ34_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 29 3 4 vQ34_104 = vQ34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_96 : Dense.pack (Q.drop 96) 4549 29 3 4 0 = vQ34_96 :=
  Dense.suffix (start := 96) (count := 8) qQ34_104 pQ34_96

private noncomputable def vQ34_88 : Nat :=
  sevenBlock! Q 4549 29 3 4 88 8 vQ34_96

private theorem pQ34_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 29 3 4 vQ34_96 = vQ34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_88 : Dense.pack (Q.drop 88) 4549 29 3 4 0 = vQ34_88 :=
  Dense.suffix (start := 88) (count := 8) qQ34_96 pQ34_88

private noncomputable def vQ34_80 : Nat :=
  sevenBlock! Q 4549 29 3 4 80 8 vQ34_88

private theorem pQ34_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 29 3 4 vQ34_88 = vQ34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_80 : Dense.pack (Q.drop 80) 4549 29 3 4 0 = vQ34_80 :=
  Dense.suffix (start := 80) (count := 8) qQ34_88 pQ34_80

private noncomputable def vQ34_72 : Nat :=
  sevenBlock! Q 4549 29 3 4 72 8 vQ34_80

private theorem pQ34_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 29 3 4 vQ34_80 = vQ34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_72 : Dense.pack (Q.drop 72) 4549 29 3 4 0 = vQ34_72 :=
  Dense.suffix (start := 72) (count := 8) qQ34_80 pQ34_72

private noncomputable def vQ34_64 : Nat :=
  sevenBlock! Q 4549 29 3 4 64 8 vQ34_72

private theorem pQ34_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 29 3 4 vQ34_72 = vQ34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_64 : Dense.pack (Q.drop 64) 4549 29 3 4 0 = vQ34_64 :=
  Dense.suffix (start := 64) (count := 8) qQ34_72 pQ34_64

private noncomputable def vQ34_56 : Nat :=
  sevenBlock! Q 4549 29 3 4 56 8 vQ34_64

private theorem pQ34_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 29 3 4 vQ34_64 = vQ34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_56 : Dense.pack (Q.drop 56) 4549 29 3 4 0 = vQ34_56 :=
  Dense.suffix (start := 56) (count := 8) qQ34_64 pQ34_56

private noncomputable def vQ34_48 : Nat :=
  sevenBlock! Q 4549 29 3 4 48 8 vQ34_56

private theorem pQ34_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 29 3 4 vQ34_56 = vQ34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_48 : Dense.pack (Q.drop 48) 4549 29 3 4 0 = vQ34_48 :=
  Dense.suffix (start := 48) (count := 8) qQ34_56 pQ34_48

private noncomputable def vQ34_40 : Nat :=
  sevenBlock! Q 4549 29 3 4 40 8 vQ34_48

private theorem pQ34_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 29 3 4 vQ34_48 = vQ34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_40 : Dense.pack (Q.drop 40) 4549 29 3 4 0 = vQ34_40 :=
  Dense.suffix (start := 40) (count := 8) qQ34_48 pQ34_40

private noncomputable def vQ34_32 : Nat :=
  sevenBlock! Q 4549 29 3 4 32 8 vQ34_40

private theorem pQ34_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 29 3 4 vQ34_40 = vQ34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_32 : Dense.pack (Q.drop 32) 4549 29 3 4 0 = vQ34_32 :=
  Dense.suffix (start := 32) (count := 8) qQ34_40 pQ34_32

private noncomputable def vQ34_24 : Nat :=
  sevenBlock! Q 4549 29 3 4 24 8 vQ34_32

private theorem pQ34_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 29 3 4 vQ34_32 = vQ34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_24 : Dense.pack (Q.drop 24) 4549 29 3 4 0 = vQ34_24 :=
  Dense.suffix (start := 24) (count := 8) qQ34_32 pQ34_24

private noncomputable def vQ34_16 : Nat :=
  sevenBlock! Q 4549 29 3 4 16 8 vQ34_24

private theorem pQ34_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 29 3 4 vQ34_24 = vQ34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_16 : Dense.pack (Q.drop 16) 4549 29 3 4 0 = vQ34_16 :=
  Dense.suffix (start := 16) (count := 8) qQ34_24 pQ34_16

private noncomputable def vQ34_8 : Nat :=
  sevenBlock! Q 4549 29 3 4 8 8 vQ34_16

private theorem pQ34_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 29 3 4 vQ34_16 = vQ34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_8 : Dense.pack (Q.drop 8) 4549 29 3 4 0 = vQ34_8 :=
  Dense.suffix (start := 8) (count := 8) qQ34_16 pQ34_8

private theorem pQ34_0 : Dense.pack (Q.take 8) 4549 29 3 4 vQ34_8 = vP34_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_0 : Dense.pack Q 4549 29 3 4 0 = vP34_0 :=
  Dense.first (count := 8) qQ34_8 pQ34_0

theorem joinedB34 : Dense.widePack P 4549 29 3 4 0 = Dense.widePack Q 4549 29 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP34_0.trans qQ34_0.symm

end Erdos699.Peaks.Eight.Flip1206.Poly
