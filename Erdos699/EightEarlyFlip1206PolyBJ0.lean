module

public import Erdos699.EightEarlyFlip1206PolyBData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 0
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip1206.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP00_104 : Nat :=
  sevenBlock! P 4549 33 0 0 104 5 0

private theorem qP00_104 : Dense.pack (P.drop 104) 4549 33 0 0 0 = vP00_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP00_96 : Nat :=
  sevenBlock! P 4549 33 0 0 96 8 vP00_104

private theorem pP00_96 :
    Dense.pack ((P.drop 96).take 8) 4549 33 0 0 vP00_104 = vP00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_96 : Dense.pack (P.drop 96) 4549 33 0 0 0 = vP00_96 :=
  Dense.suffix (start := 96) (count := 8) qP00_104 pP00_96

private noncomputable def vP00_88 : Nat :=
  sevenBlock! P 4549 33 0 0 88 8 vP00_96

private theorem pP00_88 :
    Dense.pack ((P.drop 88).take 8) 4549 33 0 0 vP00_96 = vP00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_88 : Dense.pack (P.drop 88) 4549 33 0 0 0 = vP00_88 :=
  Dense.suffix (start := 88) (count := 8) qP00_96 pP00_88

private noncomputable def vP00_80 : Nat :=
  sevenBlock! P 4549 33 0 0 80 8 vP00_88

private theorem pP00_80 :
    Dense.pack ((P.drop 80).take 8) 4549 33 0 0 vP00_88 = vP00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_80 : Dense.pack (P.drop 80) 4549 33 0 0 0 = vP00_80 :=
  Dense.suffix (start := 80) (count := 8) qP00_88 pP00_80

private noncomputable def vP00_72 : Nat :=
  sevenBlock! P 4549 33 0 0 72 8 vP00_80

private theorem pP00_72 :
    Dense.pack ((P.drop 72).take 8) 4549 33 0 0 vP00_80 = vP00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_72 : Dense.pack (P.drop 72) 4549 33 0 0 0 = vP00_72 :=
  Dense.suffix (start := 72) (count := 8) qP00_80 pP00_72

private noncomputable def vP00_64 : Nat :=
  sevenBlock! P 4549 33 0 0 64 8 vP00_72

private theorem pP00_64 :
    Dense.pack ((P.drop 64).take 8) 4549 33 0 0 vP00_72 = vP00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_64 : Dense.pack (P.drop 64) 4549 33 0 0 0 = vP00_64 :=
  Dense.suffix (start := 64) (count := 8) qP00_72 pP00_64

private noncomputable def vP00_56 : Nat :=
  sevenBlock! P 4549 33 0 0 56 8 vP00_64

private theorem pP00_56 :
    Dense.pack ((P.drop 56).take 8) 4549 33 0 0 vP00_64 = vP00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_56 : Dense.pack (P.drop 56) 4549 33 0 0 0 = vP00_56 :=
  Dense.suffix (start := 56) (count := 8) qP00_64 pP00_56

private noncomputable def vP00_48 : Nat :=
  sevenBlock! P 4549 33 0 0 48 8 vP00_56

private theorem pP00_48 :
    Dense.pack ((P.drop 48).take 8) 4549 33 0 0 vP00_56 = vP00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_48 : Dense.pack (P.drop 48) 4549 33 0 0 0 = vP00_48 :=
  Dense.suffix (start := 48) (count := 8) qP00_56 pP00_48

private noncomputable def vP00_40 : Nat :=
  sevenBlock! P 4549 33 0 0 40 8 vP00_48

private theorem pP00_40 :
    Dense.pack ((P.drop 40).take 8) 4549 33 0 0 vP00_48 = vP00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_40 : Dense.pack (P.drop 40) 4549 33 0 0 0 = vP00_40 :=
  Dense.suffix (start := 40) (count := 8) qP00_48 pP00_40

private noncomputable def vP00_32 : Nat :=
  sevenBlock! P 4549 33 0 0 32 8 vP00_40

private theorem pP00_32 :
    Dense.pack ((P.drop 32).take 8) 4549 33 0 0 vP00_40 = vP00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_32 : Dense.pack (P.drop 32) 4549 33 0 0 0 = vP00_32 :=
  Dense.suffix (start := 32) (count := 8) qP00_40 pP00_32

private noncomputable def vP00_24 : Nat :=
  sevenBlock! P 4549 33 0 0 24 8 vP00_32

private theorem pP00_24 :
    Dense.pack ((P.drop 24).take 8) 4549 33 0 0 vP00_32 = vP00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_24 : Dense.pack (P.drop 24) 4549 33 0 0 0 = vP00_24 :=
  Dense.suffix (start := 24) (count := 8) qP00_32 pP00_24

private noncomputable def vP00_16 : Nat :=
  sevenBlock! P 4549 33 0 0 16 8 vP00_24

private theorem pP00_16 :
    Dense.pack ((P.drop 16).take 8) 4549 33 0 0 vP00_24 = vP00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_16 : Dense.pack (P.drop 16) 4549 33 0 0 0 = vP00_16 :=
  Dense.suffix (start := 16) (count := 8) qP00_24 pP00_16

private noncomputable def vP00_8 : Nat :=
  sevenBlock! P 4549 33 0 0 8 8 vP00_16

private theorem pP00_8 :
    Dense.pack ((P.drop 8).take 8) 4549 33 0 0 vP00_16 = vP00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_8 : Dense.pack (P.drop 8) 4549 33 0 0 0 = vP00_8 :=
  Dense.suffix (start := 8) (count := 8) qP00_16 pP00_8

private noncomputable def vP00_0 : Nat :=
  sevenBlock! P 4549 33 0 0 0 8 vP00_8

private theorem pP00_0 : Dense.pack (P.take 8) 4549 33 0 0 vP00_8 = vP00_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_0 : Dense.pack P 4549 33 0 0 0 = vP00_0 :=
  Dense.first (count := 8) qP00_8 pP00_0

private noncomputable def vQ00_104 : Nat :=
  sevenBlock! Q 4549 33 0 0 104 5 0

private theorem qQ00_104 : Dense.pack (Q.drop 104) 4549 33 0 0 0 = vQ00_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ00_96 : Nat :=
  sevenBlock! Q 4549 33 0 0 96 8 vQ00_104

private theorem pQ00_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 33 0 0 vQ00_104 = vQ00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_96 : Dense.pack (Q.drop 96) 4549 33 0 0 0 = vQ00_96 :=
  Dense.suffix (start := 96) (count := 8) qQ00_104 pQ00_96

private noncomputable def vQ00_88 : Nat :=
  sevenBlock! Q 4549 33 0 0 88 8 vQ00_96

private theorem pQ00_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 33 0 0 vQ00_96 = vQ00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_88 : Dense.pack (Q.drop 88) 4549 33 0 0 0 = vQ00_88 :=
  Dense.suffix (start := 88) (count := 8) qQ00_96 pQ00_88

private noncomputable def vQ00_80 : Nat :=
  sevenBlock! Q 4549 33 0 0 80 8 vQ00_88

private theorem pQ00_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 33 0 0 vQ00_88 = vQ00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_80 : Dense.pack (Q.drop 80) 4549 33 0 0 0 = vQ00_80 :=
  Dense.suffix (start := 80) (count := 8) qQ00_88 pQ00_80

private noncomputable def vQ00_72 : Nat :=
  sevenBlock! Q 4549 33 0 0 72 8 vQ00_80

private theorem pQ00_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 33 0 0 vQ00_80 = vQ00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_72 : Dense.pack (Q.drop 72) 4549 33 0 0 0 = vQ00_72 :=
  Dense.suffix (start := 72) (count := 8) qQ00_80 pQ00_72

private noncomputable def vQ00_64 : Nat :=
  sevenBlock! Q 4549 33 0 0 64 8 vQ00_72

private theorem pQ00_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 33 0 0 vQ00_72 = vQ00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_64 : Dense.pack (Q.drop 64) 4549 33 0 0 0 = vQ00_64 :=
  Dense.suffix (start := 64) (count := 8) qQ00_72 pQ00_64

private noncomputable def vQ00_56 : Nat :=
  sevenBlock! Q 4549 33 0 0 56 8 vQ00_64

private theorem pQ00_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 33 0 0 vQ00_64 = vQ00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_56 : Dense.pack (Q.drop 56) 4549 33 0 0 0 = vQ00_56 :=
  Dense.suffix (start := 56) (count := 8) qQ00_64 pQ00_56

private noncomputable def vQ00_48 : Nat :=
  sevenBlock! Q 4549 33 0 0 48 8 vQ00_56

private theorem pQ00_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 33 0 0 vQ00_56 = vQ00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_48 : Dense.pack (Q.drop 48) 4549 33 0 0 0 = vQ00_48 :=
  Dense.suffix (start := 48) (count := 8) qQ00_56 pQ00_48

private noncomputable def vQ00_40 : Nat :=
  sevenBlock! Q 4549 33 0 0 40 8 vQ00_48

private theorem pQ00_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 33 0 0 vQ00_48 = vQ00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_40 : Dense.pack (Q.drop 40) 4549 33 0 0 0 = vQ00_40 :=
  Dense.suffix (start := 40) (count := 8) qQ00_48 pQ00_40

private noncomputable def vQ00_32 : Nat :=
  sevenBlock! Q 4549 33 0 0 32 8 vQ00_40

private theorem pQ00_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 33 0 0 vQ00_40 = vQ00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_32 : Dense.pack (Q.drop 32) 4549 33 0 0 0 = vQ00_32 :=
  Dense.suffix (start := 32) (count := 8) qQ00_40 pQ00_32

private noncomputable def vQ00_24 : Nat :=
  sevenBlock! Q 4549 33 0 0 24 8 vQ00_32

private theorem pQ00_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 33 0 0 vQ00_32 = vQ00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_24 : Dense.pack (Q.drop 24) 4549 33 0 0 0 = vQ00_24 :=
  Dense.suffix (start := 24) (count := 8) qQ00_32 pQ00_24

private noncomputable def vQ00_16 : Nat :=
  sevenBlock! Q 4549 33 0 0 16 8 vQ00_24

private theorem pQ00_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 33 0 0 vQ00_24 = vQ00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_16 : Dense.pack (Q.drop 16) 4549 33 0 0 0 = vQ00_16 :=
  Dense.suffix (start := 16) (count := 8) qQ00_24 pQ00_16

private noncomputable def vQ00_8 : Nat :=
  sevenBlock! Q 4549 33 0 0 8 8 vQ00_16

private theorem pQ00_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 33 0 0 vQ00_16 = vQ00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_8 : Dense.pack (Q.drop 8) 4549 33 0 0 0 = vQ00_8 :=
  Dense.suffix (start := 8) (count := 8) qQ00_16 pQ00_8

private theorem pQ00_0 : Dense.pack (Q.take 8) 4549 33 0 0 vQ00_8 = vP00_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_0 : Dense.pack Q 4549 33 0 0 0 = vP00_0 :=
  Dense.first (count := 8) qQ00_8 pQ00_0

theorem joinedB00 : Dense.widePack P 4549 33 0 0 0 = Dense.widePack Q 4549 33 0 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP00_0.trans qQ00_0.symm

private noncomputable def vP01_104 : Nat :=
  sevenBlock! P 4549 10 0 1 104 5 0

private theorem qP01_104 : Dense.pack (P.drop 104) 4549 10 0 1 0 = vP01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP01_96 : Nat :=
  sevenBlock! P 4549 10 0 1 96 8 vP01_104

private theorem pP01_96 :
    Dense.pack ((P.drop 96).take 8) 4549 10 0 1 vP01_104 = vP01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_96 : Dense.pack (P.drop 96) 4549 10 0 1 0 = vP01_96 :=
  Dense.suffix (start := 96) (count := 8) qP01_104 pP01_96

private noncomputable def vP01_88 : Nat :=
  sevenBlock! P 4549 10 0 1 88 8 vP01_96

private theorem pP01_88 :
    Dense.pack ((P.drop 88).take 8) 4549 10 0 1 vP01_96 = vP01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_88 : Dense.pack (P.drop 88) 4549 10 0 1 0 = vP01_88 :=
  Dense.suffix (start := 88) (count := 8) qP01_96 pP01_88

private noncomputable def vP01_80 : Nat :=
  sevenBlock! P 4549 10 0 1 80 8 vP01_88

private theorem pP01_80 :
    Dense.pack ((P.drop 80).take 8) 4549 10 0 1 vP01_88 = vP01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_80 : Dense.pack (P.drop 80) 4549 10 0 1 0 = vP01_80 :=
  Dense.suffix (start := 80) (count := 8) qP01_88 pP01_80

private noncomputable def vP01_72 : Nat :=
  sevenBlock! P 4549 10 0 1 72 8 vP01_80

private theorem pP01_72 :
    Dense.pack ((P.drop 72).take 8) 4549 10 0 1 vP01_80 = vP01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_72 : Dense.pack (P.drop 72) 4549 10 0 1 0 = vP01_72 :=
  Dense.suffix (start := 72) (count := 8) qP01_80 pP01_72

private noncomputable def vP01_64 : Nat :=
  sevenBlock! P 4549 10 0 1 64 8 vP01_72

private theorem pP01_64 :
    Dense.pack ((P.drop 64).take 8) 4549 10 0 1 vP01_72 = vP01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_64 : Dense.pack (P.drop 64) 4549 10 0 1 0 = vP01_64 :=
  Dense.suffix (start := 64) (count := 8) qP01_72 pP01_64

private noncomputable def vP01_56 : Nat :=
  sevenBlock! P 4549 10 0 1 56 8 vP01_64

private theorem pP01_56 :
    Dense.pack ((P.drop 56).take 8) 4549 10 0 1 vP01_64 = vP01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_56 : Dense.pack (P.drop 56) 4549 10 0 1 0 = vP01_56 :=
  Dense.suffix (start := 56) (count := 8) qP01_64 pP01_56

private noncomputable def vP01_48 : Nat :=
  sevenBlock! P 4549 10 0 1 48 8 vP01_56

private theorem pP01_48 :
    Dense.pack ((P.drop 48).take 8) 4549 10 0 1 vP01_56 = vP01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_48 : Dense.pack (P.drop 48) 4549 10 0 1 0 = vP01_48 :=
  Dense.suffix (start := 48) (count := 8) qP01_56 pP01_48

private noncomputable def vP01_40 : Nat :=
  sevenBlock! P 4549 10 0 1 40 8 vP01_48

private theorem pP01_40 :
    Dense.pack ((P.drop 40).take 8) 4549 10 0 1 vP01_48 = vP01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_40 : Dense.pack (P.drop 40) 4549 10 0 1 0 = vP01_40 :=
  Dense.suffix (start := 40) (count := 8) qP01_48 pP01_40

private noncomputable def vP01_32 : Nat :=
  sevenBlock! P 4549 10 0 1 32 8 vP01_40

private theorem pP01_32 :
    Dense.pack ((P.drop 32).take 8) 4549 10 0 1 vP01_40 = vP01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_32 : Dense.pack (P.drop 32) 4549 10 0 1 0 = vP01_32 :=
  Dense.suffix (start := 32) (count := 8) qP01_40 pP01_32

private noncomputable def vP01_24 : Nat :=
  sevenBlock! P 4549 10 0 1 24 8 vP01_32

private theorem pP01_24 :
    Dense.pack ((P.drop 24).take 8) 4549 10 0 1 vP01_32 = vP01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_24 : Dense.pack (P.drop 24) 4549 10 0 1 0 = vP01_24 :=
  Dense.suffix (start := 24) (count := 8) qP01_32 pP01_24

private noncomputable def vP01_16 : Nat :=
  sevenBlock! P 4549 10 0 1 16 8 vP01_24

private theorem pP01_16 :
    Dense.pack ((P.drop 16).take 8) 4549 10 0 1 vP01_24 = vP01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_16 : Dense.pack (P.drop 16) 4549 10 0 1 0 = vP01_16 :=
  Dense.suffix (start := 16) (count := 8) qP01_24 pP01_16

private noncomputable def vP01_8 : Nat :=
  sevenBlock! P 4549 10 0 1 8 8 vP01_16

private theorem pP01_8 :
    Dense.pack ((P.drop 8).take 8) 4549 10 0 1 vP01_16 = vP01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_8 : Dense.pack (P.drop 8) 4549 10 0 1 0 = vP01_8 :=
  Dense.suffix (start := 8) (count := 8) qP01_16 pP01_8

private noncomputable def vP01_0 : Nat :=
  sevenBlock! P 4549 10 0 1 0 8 vP01_8

private theorem pP01_0 : Dense.pack (P.take 8) 4549 10 0 1 vP01_8 = vP01_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_0 : Dense.pack P 4549 10 0 1 0 = vP01_0 :=
  Dense.first (count := 8) qP01_8 pP01_0

private noncomputable def vQ01_104 : Nat :=
  sevenBlock! Q 4549 10 0 1 104 5 0

private theorem qQ01_104 : Dense.pack (Q.drop 104) 4549 10 0 1 0 = vQ01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ01_96 : Nat :=
  sevenBlock! Q 4549 10 0 1 96 8 vQ01_104

private theorem pQ01_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 10 0 1 vQ01_104 = vQ01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_96 : Dense.pack (Q.drop 96) 4549 10 0 1 0 = vQ01_96 :=
  Dense.suffix (start := 96) (count := 8) qQ01_104 pQ01_96

private noncomputable def vQ01_88 : Nat :=
  sevenBlock! Q 4549 10 0 1 88 8 vQ01_96

private theorem pQ01_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 10 0 1 vQ01_96 = vQ01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_88 : Dense.pack (Q.drop 88) 4549 10 0 1 0 = vQ01_88 :=
  Dense.suffix (start := 88) (count := 8) qQ01_96 pQ01_88

private noncomputable def vQ01_80 : Nat :=
  sevenBlock! Q 4549 10 0 1 80 8 vQ01_88

private theorem pQ01_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 10 0 1 vQ01_88 = vQ01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_80 : Dense.pack (Q.drop 80) 4549 10 0 1 0 = vQ01_80 :=
  Dense.suffix (start := 80) (count := 8) qQ01_88 pQ01_80

private noncomputable def vQ01_72 : Nat :=
  sevenBlock! Q 4549 10 0 1 72 8 vQ01_80

private theorem pQ01_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 10 0 1 vQ01_80 = vQ01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_72 : Dense.pack (Q.drop 72) 4549 10 0 1 0 = vQ01_72 :=
  Dense.suffix (start := 72) (count := 8) qQ01_80 pQ01_72

private noncomputable def vQ01_64 : Nat :=
  sevenBlock! Q 4549 10 0 1 64 8 vQ01_72

private theorem pQ01_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 10 0 1 vQ01_72 = vQ01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_64 : Dense.pack (Q.drop 64) 4549 10 0 1 0 = vQ01_64 :=
  Dense.suffix (start := 64) (count := 8) qQ01_72 pQ01_64

private noncomputable def vQ01_56 : Nat :=
  sevenBlock! Q 4549 10 0 1 56 8 vQ01_64

private theorem pQ01_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 10 0 1 vQ01_64 = vQ01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_56 : Dense.pack (Q.drop 56) 4549 10 0 1 0 = vQ01_56 :=
  Dense.suffix (start := 56) (count := 8) qQ01_64 pQ01_56

private noncomputable def vQ01_48 : Nat :=
  sevenBlock! Q 4549 10 0 1 48 8 vQ01_56

private theorem pQ01_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 10 0 1 vQ01_56 = vQ01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_48 : Dense.pack (Q.drop 48) 4549 10 0 1 0 = vQ01_48 :=
  Dense.suffix (start := 48) (count := 8) qQ01_56 pQ01_48

private noncomputable def vQ01_40 : Nat :=
  sevenBlock! Q 4549 10 0 1 40 8 vQ01_48

private theorem pQ01_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 10 0 1 vQ01_48 = vQ01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_40 : Dense.pack (Q.drop 40) 4549 10 0 1 0 = vQ01_40 :=
  Dense.suffix (start := 40) (count := 8) qQ01_48 pQ01_40

private noncomputable def vQ01_32 : Nat :=
  sevenBlock! Q 4549 10 0 1 32 8 vQ01_40

private theorem pQ01_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 10 0 1 vQ01_40 = vQ01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_32 : Dense.pack (Q.drop 32) 4549 10 0 1 0 = vQ01_32 :=
  Dense.suffix (start := 32) (count := 8) qQ01_40 pQ01_32

private noncomputable def vQ01_24 : Nat :=
  sevenBlock! Q 4549 10 0 1 24 8 vQ01_32

private theorem pQ01_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 10 0 1 vQ01_32 = vQ01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_24 : Dense.pack (Q.drop 24) 4549 10 0 1 0 = vQ01_24 :=
  Dense.suffix (start := 24) (count := 8) qQ01_32 pQ01_24

private noncomputable def vQ01_16 : Nat :=
  sevenBlock! Q 4549 10 0 1 16 8 vQ01_24

private theorem pQ01_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 10 0 1 vQ01_24 = vQ01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_16 : Dense.pack (Q.drop 16) 4549 10 0 1 0 = vQ01_16 :=
  Dense.suffix (start := 16) (count := 8) qQ01_24 pQ01_16

private noncomputable def vQ01_8 : Nat :=
  sevenBlock! Q 4549 10 0 1 8 8 vQ01_16

private theorem pQ01_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 10 0 1 vQ01_16 = vQ01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_8 : Dense.pack (Q.drop 8) 4549 10 0 1 0 = vQ01_8 :=
  Dense.suffix (start := 8) (count := 8) qQ01_16 pQ01_8

private theorem pQ01_0 : Dense.pack (Q.take 8) 4549 10 0 1 vQ01_8 = vP01_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_0 : Dense.pack Q 4549 10 0 1 0 = vP01_0 :=
  Dense.first (count := 8) qQ01_8 pQ01_0

theorem joinedB01 : Dense.widePack P 4549 10 0 1 0 = Dense.widePack Q 4549 10 0 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP01_0.trans qQ01_0.symm

private noncomputable def vP02_104 : Nat :=
  sevenBlock! P 4549 8 0 2 104 5 0

private theorem qP02_104 : Dense.pack (P.drop 104) 4549 8 0 2 0 = vP02_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP02_96 : Nat :=
  sevenBlock! P 4549 8 0 2 96 8 vP02_104

private theorem pP02_96 :
    Dense.pack ((P.drop 96).take 8) 4549 8 0 2 vP02_104 = vP02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_96 : Dense.pack (P.drop 96) 4549 8 0 2 0 = vP02_96 :=
  Dense.suffix (start := 96) (count := 8) qP02_104 pP02_96

private noncomputable def vP02_88 : Nat :=
  sevenBlock! P 4549 8 0 2 88 8 vP02_96

private theorem pP02_88 :
    Dense.pack ((P.drop 88).take 8) 4549 8 0 2 vP02_96 = vP02_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_88 : Dense.pack (P.drop 88) 4549 8 0 2 0 = vP02_88 :=
  Dense.suffix (start := 88) (count := 8) qP02_96 pP02_88

private noncomputable def vP02_80 : Nat :=
  sevenBlock! P 4549 8 0 2 80 8 vP02_88

private theorem pP02_80 :
    Dense.pack ((P.drop 80).take 8) 4549 8 0 2 vP02_88 = vP02_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_80 : Dense.pack (P.drop 80) 4549 8 0 2 0 = vP02_80 :=
  Dense.suffix (start := 80) (count := 8) qP02_88 pP02_80

private noncomputable def vP02_72 : Nat :=
  sevenBlock! P 4549 8 0 2 72 8 vP02_80

private theorem pP02_72 :
    Dense.pack ((P.drop 72).take 8) 4549 8 0 2 vP02_80 = vP02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_72 : Dense.pack (P.drop 72) 4549 8 0 2 0 = vP02_72 :=
  Dense.suffix (start := 72) (count := 8) qP02_80 pP02_72

private noncomputable def vP02_64 : Nat :=
  sevenBlock! P 4549 8 0 2 64 8 vP02_72

private theorem pP02_64 :
    Dense.pack ((P.drop 64).take 8) 4549 8 0 2 vP02_72 = vP02_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_64 : Dense.pack (P.drop 64) 4549 8 0 2 0 = vP02_64 :=
  Dense.suffix (start := 64) (count := 8) qP02_72 pP02_64

private noncomputable def vP02_56 : Nat :=
  sevenBlock! P 4549 8 0 2 56 8 vP02_64

private theorem pP02_56 :
    Dense.pack ((P.drop 56).take 8) 4549 8 0 2 vP02_64 = vP02_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_56 : Dense.pack (P.drop 56) 4549 8 0 2 0 = vP02_56 :=
  Dense.suffix (start := 56) (count := 8) qP02_64 pP02_56

private noncomputable def vP02_48 : Nat :=
  sevenBlock! P 4549 8 0 2 48 8 vP02_56

private theorem pP02_48 :
    Dense.pack ((P.drop 48).take 8) 4549 8 0 2 vP02_56 = vP02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_48 : Dense.pack (P.drop 48) 4549 8 0 2 0 = vP02_48 :=
  Dense.suffix (start := 48) (count := 8) qP02_56 pP02_48

private noncomputable def vP02_40 : Nat :=
  sevenBlock! P 4549 8 0 2 40 8 vP02_48

private theorem pP02_40 :
    Dense.pack ((P.drop 40).take 8) 4549 8 0 2 vP02_48 = vP02_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_40 : Dense.pack (P.drop 40) 4549 8 0 2 0 = vP02_40 :=
  Dense.suffix (start := 40) (count := 8) qP02_48 pP02_40

private noncomputable def vP02_32 : Nat :=
  sevenBlock! P 4549 8 0 2 32 8 vP02_40

private theorem pP02_32 :
    Dense.pack ((P.drop 32).take 8) 4549 8 0 2 vP02_40 = vP02_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_32 : Dense.pack (P.drop 32) 4549 8 0 2 0 = vP02_32 :=
  Dense.suffix (start := 32) (count := 8) qP02_40 pP02_32

private noncomputable def vP02_24 : Nat :=
  sevenBlock! P 4549 8 0 2 24 8 vP02_32

private theorem pP02_24 :
    Dense.pack ((P.drop 24).take 8) 4549 8 0 2 vP02_32 = vP02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_24 : Dense.pack (P.drop 24) 4549 8 0 2 0 = vP02_24 :=
  Dense.suffix (start := 24) (count := 8) qP02_32 pP02_24

private noncomputable def vP02_16 : Nat :=
  sevenBlock! P 4549 8 0 2 16 8 vP02_24

private theorem pP02_16 :
    Dense.pack ((P.drop 16).take 8) 4549 8 0 2 vP02_24 = vP02_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_16 : Dense.pack (P.drop 16) 4549 8 0 2 0 = vP02_16 :=
  Dense.suffix (start := 16) (count := 8) qP02_24 pP02_16

private noncomputable def vP02_8 : Nat :=
  sevenBlock! P 4549 8 0 2 8 8 vP02_16

private theorem pP02_8 :
    Dense.pack ((P.drop 8).take 8) 4549 8 0 2 vP02_16 = vP02_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_8 : Dense.pack (P.drop 8) 4549 8 0 2 0 = vP02_8 :=
  Dense.suffix (start := 8) (count := 8) qP02_16 pP02_8

private noncomputable def vP02_0 : Nat :=
  sevenBlock! P 4549 8 0 2 0 8 vP02_8

private theorem pP02_0 : Dense.pack (P.take 8) 4549 8 0 2 vP02_8 = vP02_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_0 : Dense.pack P 4549 8 0 2 0 = vP02_0 :=
  Dense.first (count := 8) qP02_8 pP02_0

private noncomputable def vQ02_104 : Nat :=
  sevenBlock! Q 4549 8 0 2 104 5 0

private theorem qQ02_104 : Dense.pack (Q.drop 104) 4549 8 0 2 0 = vQ02_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ02_96 : Nat :=
  sevenBlock! Q 4549 8 0 2 96 8 vQ02_104

private theorem pQ02_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 8 0 2 vQ02_104 = vQ02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_96 : Dense.pack (Q.drop 96) 4549 8 0 2 0 = vQ02_96 :=
  Dense.suffix (start := 96) (count := 8) qQ02_104 pQ02_96

private noncomputable def vQ02_88 : Nat :=
  sevenBlock! Q 4549 8 0 2 88 8 vQ02_96

private theorem pQ02_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 8 0 2 vQ02_96 = vQ02_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_88 : Dense.pack (Q.drop 88) 4549 8 0 2 0 = vQ02_88 :=
  Dense.suffix (start := 88) (count := 8) qQ02_96 pQ02_88

private noncomputable def vQ02_80 : Nat :=
  sevenBlock! Q 4549 8 0 2 80 8 vQ02_88

private theorem pQ02_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 8 0 2 vQ02_88 = vQ02_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_80 : Dense.pack (Q.drop 80) 4549 8 0 2 0 = vQ02_80 :=
  Dense.suffix (start := 80) (count := 8) qQ02_88 pQ02_80

private noncomputable def vQ02_72 : Nat :=
  sevenBlock! Q 4549 8 0 2 72 8 vQ02_80

private theorem pQ02_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 8 0 2 vQ02_80 = vQ02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_72 : Dense.pack (Q.drop 72) 4549 8 0 2 0 = vQ02_72 :=
  Dense.suffix (start := 72) (count := 8) qQ02_80 pQ02_72

private noncomputable def vQ02_64 : Nat :=
  sevenBlock! Q 4549 8 0 2 64 8 vQ02_72

private theorem pQ02_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 8 0 2 vQ02_72 = vQ02_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_64 : Dense.pack (Q.drop 64) 4549 8 0 2 0 = vQ02_64 :=
  Dense.suffix (start := 64) (count := 8) qQ02_72 pQ02_64

private noncomputable def vQ02_56 : Nat :=
  sevenBlock! Q 4549 8 0 2 56 8 vQ02_64

private theorem pQ02_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 8 0 2 vQ02_64 = vQ02_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_56 : Dense.pack (Q.drop 56) 4549 8 0 2 0 = vQ02_56 :=
  Dense.suffix (start := 56) (count := 8) qQ02_64 pQ02_56

private noncomputable def vQ02_48 : Nat :=
  sevenBlock! Q 4549 8 0 2 48 8 vQ02_56

private theorem pQ02_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 8 0 2 vQ02_56 = vQ02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_48 : Dense.pack (Q.drop 48) 4549 8 0 2 0 = vQ02_48 :=
  Dense.suffix (start := 48) (count := 8) qQ02_56 pQ02_48

private noncomputable def vQ02_40 : Nat :=
  sevenBlock! Q 4549 8 0 2 40 8 vQ02_48

private theorem pQ02_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 8 0 2 vQ02_48 = vQ02_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_40 : Dense.pack (Q.drop 40) 4549 8 0 2 0 = vQ02_40 :=
  Dense.suffix (start := 40) (count := 8) qQ02_48 pQ02_40

private noncomputable def vQ02_32 : Nat :=
  sevenBlock! Q 4549 8 0 2 32 8 vQ02_40

private theorem pQ02_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 8 0 2 vQ02_40 = vQ02_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_32 : Dense.pack (Q.drop 32) 4549 8 0 2 0 = vQ02_32 :=
  Dense.suffix (start := 32) (count := 8) qQ02_40 pQ02_32

private noncomputable def vQ02_24 : Nat :=
  sevenBlock! Q 4549 8 0 2 24 8 vQ02_32

private theorem pQ02_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 8 0 2 vQ02_32 = vQ02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_24 : Dense.pack (Q.drop 24) 4549 8 0 2 0 = vQ02_24 :=
  Dense.suffix (start := 24) (count := 8) qQ02_32 pQ02_24

private noncomputable def vQ02_16 : Nat :=
  sevenBlock! Q 4549 8 0 2 16 8 vQ02_24

private theorem pQ02_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 8 0 2 vQ02_24 = vQ02_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_16 : Dense.pack (Q.drop 16) 4549 8 0 2 0 = vQ02_16 :=
  Dense.suffix (start := 16) (count := 8) qQ02_24 pQ02_16

private noncomputable def vQ02_8 : Nat :=
  sevenBlock! Q 4549 8 0 2 8 8 vQ02_16

private theorem pQ02_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 8 0 2 vQ02_16 = vQ02_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_8 : Dense.pack (Q.drop 8) 4549 8 0 2 0 = vQ02_8 :=
  Dense.suffix (start := 8) (count := 8) qQ02_16 pQ02_8

private theorem pQ02_0 : Dense.pack (Q.take 8) 4549 8 0 2 vQ02_8 = vP02_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_0 : Dense.pack Q 4549 8 0 2 0 = vP02_0 :=
  Dense.first (count := 8) qQ02_8 pQ02_0

theorem joinedB02 : Dense.widePack P 4549 8 0 2 0 = Dense.widePack Q 4549 8 0 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP02_0.trans qQ02_0.symm

private noncomputable def vP03_104 : Nat :=
  sevenBlock! P 4549 25 0 3 104 5 0

private theorem qP03_104 : Dense.pack (P.drop 104) 4549 25 0 3 0 = vP03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP03_96 : Nat :=
  sevenBlock! P 4549 25 0 3 96 8 vP03_104

private theorem pP03_96 :
    Dense.pack ((P.drop 96).take 8) 4549 25 0 3 vP03_104 = vP03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_96 : Dense.pack (P.drop 96) 4549 25 0 3 0 = vP03_96 :=
  Dense.suffix (start := 96) (count := 8) qP03_104 pP03_96

private noncomputable def vP03_88 : Nat :=
  sevenBlock! P 4549 25 0 3 88 8 vP03_96

private theorem pP03_88 :
    Dense.pack ((P.drop 88).take 8) 4549 25 0 3 vP03_96 = vP03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_88 : Dense.pack (P.drop 88) 4549 25 0 3 0 = vP03_88 :=
  Dense.suffix (start := 88) (count := 8) qP03_96 pP03_88

private noncomputable def vP03_80 : Nat :=
  sevenBlock! P 4549 25 0 3 80 8 vP03_88

private theorem pP03_80 :
    Dense.pack ((P.drop 80).take 8) 4549 25 0 3 vP03_88 = vP03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_80 : Dense.pack (P.drop 80) 4549 25 0 3 0 = vP03_80 :=
  Dense.suffix (start := 80) (count := 8) qP03_88 pP03_80

private noncomputable def vP03_72 : Nat :=
  sevenBlock! P 4549 25 0 3 72 8 vP03_80

private theorem pP03_72 :
    Dense.pack ((P.drop 72).take 8) 4549 25 0 3 vP03_80 = vP03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_72 : Dense.pack (P.drop 72) 4549 25 0 3 0 = vP03_72 :=
  Dense.suffix (start := 72) (count := 8) qP03_80 pP03_72

private noncomputable def vP03_64 : Nat :=
  sevenBlock! P 4549 25 0 3 64 8 vP03_72

private theorem pP03_64 :
    Dense.pack ((P.drop 64).take 8) 4549 25 0 3 vP03_72 = vP03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_64 : Dense.pack (P.drop 64) 4549 25 0 3 0 = vP03_64 :=
  Dense.suffix (start := 64) (count := 8) qP03_72 pP03_64

private noncomputable def vP03_56 : Nat :=
  sevenBlock! P 4549 25 0 3 56 8 vP03_64

private theorem pP03_56 :
    Dense.pack ((P.drop 56).take 8) 4549 25 0 3 vP03_64 = vP03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_56 : Dense.pack (P.drop 56) 4549 25 0 3 0 = vP03_56 :=
  Dense.suffix (start := 56) (count := 8) qP03_64 pP03_56

private noncomputable def vP03_48 : Nat :=
  sevenBlock! P 4549 25 0 3 48 8 vP03_56

private theorem pP03_48 :
    Dense.pack ((P.drop 48).take 8) 4549 25 0 3 vP03_56 = vP03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_48 : Dense.pack (P.drop 48) 4549 25 0 3 0 = vP03_48 :=
  Dense.suffix (start := 48) (count := 8) qP03_56 pP03_48

private noncomputable def vP03_40 : Nat :=
  sevenBlock! P 4549 25 0 3 40 8 vP03_48

private theorem pP03_40 :
    Dense.pack ((P.drop 40).take 8) 4549 25 0 3 vP03_48 = vP03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_40 : Dense.pack (P.drop 40) 4549 25 0 3 0 = vP03_40 :=
  Dense.suffix (start := 40) (count := 8) qP03_48 pP03_40

private noncomputable def vP03_32 : Nat :=
  sevenBlock! P 4549 25 0 3 32 8 vP03_40

private theorem pP03_32 :
    Dense.pack ((P.drop 32).take 8) 4549 25 0 3 vP03_40 = vP03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_32 : Dense.pack (P.drop 32) 4549 25 0 3 0 = vP03_32 :=
  Dense.suffix (start := 32) (count := 8) qP03_40 pP03_32

private noncomputable def vP03_24 : Nat :=
  sevenBlock! P 4549 25 0 3 24 8 vP03_32

private theorem pP03_24 :
    Dense.pack ((P.drop 24).take 8) 4549 25 0 3 vP03_32 = vP03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_24 : Dense.pack (P.drop 24) 4549 25 0 3 0 = vP03_24 :=
  Dense.suffix (start := 24) (count := 8) qP03_32 pP03_24

private noncomputable def vP03_16 : Nat :=
  sevenBlock! P 4549 25 0 3 16 8 vP03_24

private theorem pP03_16 :
    Dense.pack ((P.drop 16).take 8) 4549 25 0 3 vP03_24 = vP03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_16 : Dense.pack (P.drop 16) 4549 25 0 3 0 = vP03_16 :=
  Dense.suffix (start := 16) (count := 8) qP03_24 pP03_16

private noncomputable def vP03_8 : Nat :=
  sevenBlock! P 4549 25 0 3 8 8 vP03_16

private theorem pP03_8 :
    Dense.pack ((P.drop 8).take 8) 4549 25 0 3 vP03_16 = vP03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_8 : Dense.pack (P.drop 8) 4549 25 0 3 0 = vP03_8 :=
  Dense.suffix (start := 8) (count := 8) qP03_16 pP03_8

private noncomputable def vP03_0 : Nat :=
  sevenBlock! P 4549 25 0 3 0 8 vP03_8

private theorem pP03_0 : Dense.pack (P.take 8) 4549 25 0 3 vP03_8 = vP03_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_0 : Dense.pack P 4549 25 0 3 0 = vP03_0 :=
  Dense.first (count := 8) qP03_8 pP03_0

private noncomputable def vQ03_104 : Nat :=
  sevenBlock! Q 4549 25 0 3 104 5 0

private theorem qQ03_104 : Dense.pack (Q.drop 104) 4549 25 0 3 0 = vQ03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ03_96 : Nat :=
  sevenBlock! Q 4549 25 0 3 96 8 vQ03_104

private theorem pQ03_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 25 0 3 vQ03_104 = vQ03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_96 : Dense.pack (Q.drop 96) 4549 25 0 3 0 = vQ03_96 :=
  Dense.suffix (start := 96) (count := 8) qQ03_104 pQ03_96

private noncomputable def vQ03_88 : Nat :=
  sevenBlock! Q 4549 25 0 3 88 8 vQ03_96

private theorem pQ03_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 25 0 3 vQ03_96 = vQ03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_88 : Dense.pack (Q.drop 88) 4549 25 0 3 0 = vQ03_88 :=
  Dense.suffix (start := 88) (count := 8) qQ03_96 pQ03_88

private noncomputable def vQ03_80 : Nat :=
  sevenBlock! Q 4549 25 0 3 80 8 vQ03_88

private theorem pQ03_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 25 0 3 vQ03_88 = vQ03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_80 : Dense.pack (Q.drop 80) 4549 25 0 3 0 = vQ03_80 :=
  Dense.suffix (start := 80) (count := 8) qQ03_88 pQ03_80

private noncomputable def vQ03_72 : Nat :=
  sevenBlock! Q 4549 25 0 3 72 8 vQ03_80

private theorem pQ03_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 25 0 3 vQ03_80 = vQ03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_72 : Dense.pack (Q.drop 72) 4549 25 0 3 0 = vQ03_72 :=
  Dense.suffix (start := 72) (count := 8) qQ03_80 pQ03_72

private noncomputable def vQ03_64 : Nat :=
  sevenBlock! Q 4549 25 0 3 64 8 vQ03_72

private theorem pQ03_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 25 0 3 vQ03_72 = vQ03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_64 : Dense.pack (Q.drop 64) 4549 25 0 3 0 = vQ03_64 :=
  Dense.suffix (start := 64) (count := 8) qQ03_72 pQ03_64

private noncomputable def vQ03_56 : Nat :=
  sevenBlock! Q 4549 25 0 3 56 8 vQ03_64

private theorem pQ03_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 25 0 3 vQ03_64 = vQ03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_56 : Dense.pack (Q.drop 56) 4549 25 0 3 0 = vQ03_56 :=
  Dense.suffix (start := 56) (count := 8) qQ03_64 pQ03_56

private noncomputable def vQ03_48 : Nat :=
  sevenBlock! Q 4549 25 0 3 48 8 vQ03_56

private theorem pQ03_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 25 0 3 vQ03_56 = vQ03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_48 : Dense.pack (Q.drop 48) 4549 25 0 3 0 = vQ03_48 :=
  Dense.suffix (start := 48) (count := 8) qQ03_56 pQ03_48

private noncomputable def vQ03_40 : Nat :=
  sevenBlock! Q 4549 25 0 3 40 8 vQ03_48

private theorem pQ03_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 25 0 3 vQ03_48 = vQ03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_40 : Dense.pack (Q.drop 40) 4549 25 0 3 0 = vQ03_40 :=
  Dense.suffix (start := 40) (count := 8) qQ03_48 pQ03_40

private noncomputable def vQ03_32 : Nat :=
  sevenBlock! Q 4549 25 0 3 32 8 vQ03_40

private theorem pQ03_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 25 0 3 vQ03_40 = vQ03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_32 : Dense.pack (Q.drop 32) 4549 25 0 3 0 = vQ03_32 :=
  Dense.suffix (start := 32) (count := 8) qQ03_40 pQ03_32

private noncomputable def vQ03_24 : Nat :=
  sevenBlock! Q 4549 25 0 3 24 8 vQ03_32

private theorem pQ03_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 25 0 3 vQ03_32 = vQ03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_24 : Dense.pack (Q.drop 24) 4549 25 0 3 0 = vQ03_24 :=
  Dense.suffix (start := 24) (count := 8) qQ03_32 pQ03_24

private noncomputable def vQ03_16 : Nat :=
  sevenBlock! Q 4549 25 0 3 16 8 vQ03_24

private theorem pQ03_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 25 0 3 vQ03_24 = vQ03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_16 : Dense.pack (Q.drop 16) 4549 25 0 3 0 = vQ03_16 :=
  Dense.suffix (start := 16) (count := 8) qQ03_24 pQ03_16

private noncomputable def vQ03_8 : Nat :=
  sevenBlock! Q 4549 25 0 3 8 8 vQ03_16

private theorem pQ03_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 25 0 3 vQ03_16 = vQ03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_8 : Dense.pack (Q.drop 8) 4549 25 0 3 0 = vQ03_8 :=
  Dense.suffix (start := 8) (count := 8) qQ03_16 pQ03_8

private theorem pQ03_0 : Dense.pack (Q.take 8) 4549 25 0 3 vQ03_8 = vP03_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_0 : Dense.pack Q 4549 25 0 3 0 = vP03_0 :=
  Dense.first (count := 8) qQ03_8 pQ03_0

theorem joinedB03 : Dense.widePack P 4549 25 0 3 0 = Dense.widePack Q 4549 25 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP03_0.trans qQ03_0.symm

private noncomputable def vP04_104 : Nat :=
  sevenBlock! P 4549 20 0 4 104 5 0

private theorem qP04_104 : Dense.pack (P.drop 104) 4549 20 0 4 0 = vP04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP04_96 : Nat :=
  sevenBlock! P 4549 20 0 4 96 8 vP04_104

private theorem pP04_96 :
    Dense.pack ((P.drop 96).take 8) 4549 20 0 4 vP04_104 = vP04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_96 : Dense.pack (P.drop 96) 4549 20 0 4 0 = vP04_96 :=
  Dense.suffix (start := 96) (count := 8) qP04_104 pP04_96

private noncomputable def vP04_88 : Nat :=
  sevenBlock! P 4549 20 0 4 88 8 vP04_96

private theorem pP04_88 :
    Dense.pack ((P.drop 88).take 8) 4549 20 0 4 vP04_96 = vP04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_88 : Dense.pack (P.drop 88) 4549 20 0 4 0 = vP04_88 :=
  Dense.suffix (start := 88) (count := 8) qP04_96 pP04_88

private noncomputable def vP04_80 : Nat :=
  sevenBlock! P 4549 20 0 4 80 8 vP04_88

private theorem pP04_80 :
    Dense.pack ((P.drop 80).take 8) 4549 20 0 4 vP04_88 = vP04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_80 : Dense.pack (P.drop 80) 4549 20 0 4 0 = vP04_80 :=
  Dense.suffix (start := 80) (count := 8) qP04_88 pP04_80

private noncomputable def vP04_72 : Nat :=
  sevenBlock! P 4549 20 0 4 72 8 vP04_80

private theorem pP04_72 :
    Dense.pack ((P.drop 72).take 8) 4549 20 0 4 vP04_80 = vP04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_72 : Dense.pack (P.drop 72) 4549 20 0 4 0 = vP04_72 :=
  Dense.suffix (start := 72) (count := 8) qP04_80 pP04_72

private noncomputable def vP04_64 : Nat :=
  sevenBlock! P 4549 20 0 4 64 8 vP04_72

private theorem pP04_64 :
    Dense.pack ((P.drop 64).take 8) 4549 20 0 4 vP04_72 = vP04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_64 : Dense.pack (P.drop 64) 4549 20 0 4 0 = vP04_64 :=
  Dense.suffix (start := 64) (count := 8) qP04_72 pP04_64

private noncomputable def vP04_56 : Nat :=
  sevenBlock! P 4549 20 0 4 56 8 vP04_64

private theorem pP04_56 :
    Dense.pack ((P.drop 56).take 8) 4549 20 0 4 vP04_64 = vP04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_56 : Dense.pack (P.drop 56) 4549 20 0 4 0 = vP04_56 :=
  Dense.suffix (start := 56) (count := 8) qP04_64 pP04_56

private noncomputable def vP04_48 : Nat :=
  sevenBlock! P 4549 20 0 4 48 8 vP04_56

private theorem pP04_48 :
    Dense.pack ((P.drop 48).take 8) 4549 20 0 4 vP04_56 = vP04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_48 : Dense.pack (P.drop 48) 4549 20 0 4 0 = vP04_48 :=
  Dense.suffix (start := 48) (count := 8) qP04_56 pP04_48

private noncomputable def vP04_40 : Nat :=
  sevenBlock! P 4549 20 0 4 40 8 vP04_48

private theorem pP04_40 :
    Dense.pack ((P.drop 40).take 8) 4549 20 0 4 vP04_48 = vP04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_40 : Dense.pack (P.drop 40) 4549 20 0 4 0 = vP04_40 :=
  Dense.suffix (start := 40) (count := 8) qP04_48 pP04_40

private noncomputable def vP04_32 : Nat :=
  sevenBlock! P 4549 20 0 4 32 8 vP04_40

private theorem pP04_32 :
    Dense.pack ((P.drop 32).take 8) 4549 20 0 4 vP04_40 = vP04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_32 : Dense.pack (P.drop 32) 4549 20 0 4 0 = vP04_32 :=
  Dense.suffix (start := 32) (count := 8) qP04_40 pP04_32

private noncomputable def vP04_24 : Nat :=
  sevenBlock! P 4549 20 0 4 24 8 vP04_32

private theorem pP04_24 :
    Dense.pack ((P.drop 24).take 8) 4549 20 0 4 vP04_32 = vP04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_24 : Dense.pack (P.drop 24) 4549 20 0 4 0 = vP04_24 :=
  Dense.suffix (start := 24) (count := 8) qP04_32 pP04_24

private noncomputable def vP04_16 : Nat :=
  sevenBlock! P 4549 20 0 4 16 8 vP04_24

private theorem pP04_16 :
    Dense.pack ((P.drop 16).take 8) 4549 20 0 4 vP04_24 = vP04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_16 : Dense.pack (P.drop 16) 4549 20 0 4 0 = vP04_16 :=
  Dense.suffix (start := 16) (count := 8) qP04_24 pP04_16

private noncomputable def vP04_8 : Nat :=
  sevenBlock! P 4549 20 0 4 8 8 vP04_16

private theorem pP04_8 :
    Dense.pack ((P.drop 8).take 8) 4549 20 0 4 vP04_16 = vP04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_8 : Dense.pack (P.drop 8) 4549 20 0 4 0 = vP04_8 :=
  Dense.suffix (start := 8) (count := 8) qP04_16 pP04_8

private noncomputable def vP04_0 : Nat :=
  sevenBlock! P 4549 20 0 4 0 8 vP04_8

private theorem pP04_0 : Dense.pack (P.take 8) 4549 20 0 4 vP04_8 = vP04_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_0 : Dense.pack P 4549 20 0 4 0 = vP04_0 :=
  Dense.first (count := 8) qP04_8 pP04_0

private noncomputable def vQ04_104 : Nat :=
  sevenBlock! Q 4549 20 0 4 104 5 0

private theorem qQ04_104 : Dense.pack (Q.drop 104) 4549 20 0 4 0 = vQ04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ04_96 : Nat :=
  sevenBlock! Q 4549 20 0 4 96 8 vQ04_104

private theorem pQ04_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 20 0 4 vQ04_104 = vQ04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_96 : Dense.pack (Q.drop 96) 4549 20 0 4 0 = vQ04_96 :=
  Dense.suffix (start := 96) (count := 8) qQ04_104 pQ04_96

private noncomputable def vQ04_88 : Nat :=
  sevenBlock! Q 4549 20 0 4 88 8 vQ04_96

private theorem pQ04_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 20 0 4 vQ04_96 = vQ04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_88 : Dense.pack (Q.drop 88) 4549 20 0 4 0 = vQ04_88 :=
  Dense.suffix (start := 88) (count := 8) qQ04_96 pQ04_88

private noncomputable def vQ04_80 : Nat :=
  sevenBlock! Q 4549 20 0 4 80 8 vQ04_88

private theorem pQ04_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 20 0 4 vQ04_88 = vQ04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_80 : Dense.pack (Q.drop 80) 4549 20 0 4 0 = vQ04_80 :=
  Dense.suffix (start := 80) (count := 8) qQ04_88 pQ04_80

private noncomputable def vQ04_72 : Nat :=
  sevenBlock! Q 4549 20 0 4 72 8 vQ04_80

private theorem pQ04_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 20 0 4 vQ04_80 = vQ04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_72 : Dense.pack (Q.drop 72) 4549 20 0 4 0 = vQ04_72 :=
  Dense.suffix (start := 72) (count := 8) qQ04_80 pQ04_72

private noncomputable def vQ04_64 : Nat :=
  sevenBlock! Q 4549 20 0 4 64 8 vQ04_72

private theorem pQ04_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 20 0 4 vQ04_72 = vQ04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_64 : Dense.pack (Q.drop 64) 4549 20 0 4 0 = vQ04_64 :=
  Dense.suffix (start := 64) (count := 8) qQ04_72 pQ04_64

private noncomputable def vQ04_56 : Nat :=
  sevenBlock! Q 4549 20 0 4 56 8 vQ04_64

private theorem pQ04_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 20 0 4 vQ04_64 = vQ04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_56 : Dense.pack (Q.drop 56) 4549 20 0 4 0 = vQ04_56 :=
  Dense.suffix (start := 56) (count := 8) qQ04_64 pQ04_56

private noncomputable def vQ04_48 : Nat :=
  sevenBlock! Q 4549 20 0 4 48 8 vQ04_56

private theorem pQ04_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 20 0 4 vQ04_56 = vQ04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_48 : Dense.pack (Q.drop 48) 4549 20 0 4 0 = vQ04_48 :=
  Dense.suffix (start := 48) (count := 8) qQ04_56 pQ04_48

private noncomputable def vQ04_40 : Nat :=
  sevenBlock! Q 4549 20 0 4 40 8 vQ04_48

private theorem pQ04_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 20 0 4 vQ04_48 = vQ04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_40 : Dense.pack (Q.drop 40) 4549 20 0 4 0 = vQ04_40 :=
  Dense.suffix (start := 40) (count := 8) qQ04_48 pQ04_40

private noncomputable def vQ04_32 : Nat :=
  sevenBlock! Q 4549 20 0 4 32 8 vQ04_40

private theorem pQ04_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 20 0 4 vQ04_40 = vQ04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_32 : Dense.pack (Q.drop 32) 4549 20 0 4 0 = vQ04_32 :=
  Dense.suffix (start := 32) (count := 8) qQ04_40 pQ04_32

private noncomputable def vQ04_24 : Nat :=
  sevenBlock! Q 4549 20 0 4 24 8 vQ04_32

private theorem pQ04_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 20 0 4 vQ04_32 = vQ04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_24 : Dense.pack (Q.drop 24) 4549 20 0 4 0 = vQ04_24 :=
  Dense.suffix (start := 24) (count := 8) qQ04_32 pQ04_24

private noncomputable def vQ04_16 : Nat :=
  sevenBlock! Q 4549 20 0 4 16 8 vQ04_24

private theorem pQ04_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 20 0 4 vQ04_24 = vQ04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_16 : Dense.pack (Q.drop 16) 4549 20 0 4 0 = vQ04_16 :=
  Dense.suffix (start := 16) (count := 8) qQ04_24 pQ04_16

private noncomputable def vQ04_8 : Nat :=
  sevenBlock! Q 4549 20 0 4 8 8 vQ04_16

private theorem pQ04_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 20 0 4 vQ04_16 = vQ04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_8 : Dense.pack (Q.drop 8) 4549 20 0 4 0 = vQ04_8 :=
  Dense.suffix (start := 8) (count := 8) qQ04_16 pQ04_8

private theorem pQ04_0 : Dense.pack (Q.take 8) 4549 20 0 4 vQ04_8 = vP04_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_0 : Dense.pack Q 4549 20 0 4 0 = vP04_0 :=
  Dense.first (count := 8) qQ04_8 pQ04_0

theorem joinedB04 : Dense.widePack P 4549 20 0 4 0 = Dense.widePack Q 4549 20 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP04_0.trans qQ04_0.symm

private noncomputable def vP05_104 : Nat :=
  sevenBlock! P 4549 9 0 5 104 5 0

private theorem qP05_104 : Dense.pack (P.drop 104) 4549 9 0 5 0 = vP05_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP05_96 : Nat :=
  sevenBlock! P 4549 9 0 5 96 8 vP05_104

private theorem pP05_96 :
    Dense.pack ((P.drop 96).take 8) 4549 9 0 5 vP05_104 = vP05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_96 : Dense.pack (P.drop 96) 4549 9 0 5 0 = vP05_96 :=
  Dense.suffix (start := 96) (count := 8) qP05_104 pP05_96

private noncomputable def vP05_88 : Nat :=
  sevenBlock! P 4549 9 0 5 88 8 vP05_96

private theorem pP05_88 :
    Dense.pack ((P.drop 88).take 8) 4549 9 0 5 vP05_96 = vP05_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_88 : Dense.pack (P.drop 88) 4549 9 0 5 0 = vP05_88 :=
  Dense.suffix (start := 88) (count := 8) qP05_96 pP05_88

private noncomputable def vP05_80 : Nat :=
  sevenBlock! P 4549 9 0 5 80 8 vP05_88

private theorem pP05_80 :
    Dense.pack ((P.drop 80).take 8) 4549 9 0 5 vP05_88 = vP05_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_80 : Dense.pack (P.drop 80) 4549 9 0 5 0 = vP05_80 :=
  Dense.suffix (start := 80) (count := 8) qP05_88 pP05_80

private noncomputable def vP05_72 : Nat :=
  sevenBlock! P 4549 9 0 5 72 8 vP05_80

private theorem pP05_72 :
    Dense.pack ((P.drop 72).take 8) 4549 9 0 5 vP05_80 = vP05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_72 : Dense.pack (P.drop 72) 4549 9 0 5 0 = vP05_72 :=
  Dense.suffix (start := 72) (count := 8) qP05_80 pP05_72

private noncomputable def vP05_64 : Nat :=
  sevenBlock! P 4549 9 0 5 64 8 vP05_72

private theorem pP05_64 :
    Dense.pack ((P.drop 64).take 8) 4549 9 0 5 vP05_72 = vP05_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_64 : Dense.pack (P.drop 64) 4549 9 0 5 0 = vP05_64 :=
  Dense.suffix (start := 64) (count := 8) qP05_72 pP05_64

private noncomputable def vP05_56 : Nat :=
  sevenBlock! P 4549 9 0 5 56 8 vP05_64

private theorem pP05_56 :
    Dense.pack ((P.drop 56).take 8) 4549 9 0 5 vP05_64 = vP05_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_56 : Dense.pack (P.drop 56) 4549 9 0 5 0 = vP05_56 :=
  Dense.suffix (start := 56) (count := 8) qP05_64 pP05_56

private noncomputable def vP05_48 : Nat :=
  sevenBlock! P 4549 9 0 5 48 8 vP05_56

private theorem pP05_48 :
    Dense.pack ((P.drop 48).take 8) 4549 9 0 5 vP05_56 = vP05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_48 : Dense.pack (P.drop 48) 4549 9 0 5 0 = vP05_48 :=
  Dense.suffix (start := 48) (count := 8) qP05_56 pP05_48

private noncomputable def vP05_40 : Nat :=
  sevenBlock! P 4549 9 0 5 40 8 vP05_48

private theorem pP05_40 :
    Dense.pack ((P.drop 40).take 8) 4549 9 0 5 vP05_48 = vP05_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_40 : Dense.pack (P.drop 40) 4549 9 0 5 0 = vP05_40 :=
  Dense.suffix (start := 40) (count := 8) qP05_48 pP05_40

private noncomputable def vP05_32 : Nat :=
  sevenBlock! P 4549 9 0 5 32 8 vP05_40

private theorem pP05_32 :
    Dense.pack ((P.drop 32).take 8) 4549 9 0 5 vP05_40 = vP05_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_32 : Dense.pack (P.drop 32) 4549 9 0 5 0 = vP05_32 :=
  Dense.suffix (start := 32) (count := 8) qP05_40 pP05_32

private noncomputable def vP05_24 : Nat :=
  sevenBlock! P 4549 9 0 5 24 8 vP05_32

private theorem pP05_24 :
    Dense.pack ((P.drop 24).take 8) 4549 9 0 5 vP05_32 = vP05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_24 : Dense.pack (P.drop 24) 4549 9 0 5 0 = vP05_24 :=
  Dense.suffix (start := 24) (count := 8) qP05_32 pP05_24

private noncomputable def vP05_16 : Nat :=
  sevenBlock! P 4549 9 0 5 16 8 vP05_24

private theorem pP05_16 :
    Dense.pack ((P.drop 16).take 8) 4549 9 0 5 vP05_24 = vP05_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_16 : Dense.pack (P.drop 16) 4549 9 0 5 0 = vP05_16 :=
  Dense.suffix (start := 16) (count := 8) qP05_24 pP05_16

private noncomputable def vP05_8 : Nat :=
  sevenBlock! P 4549 9 0 5 8 8 vP05_16

private theorem pP05_8 :
    Dense.pack ((P.drop 8).take 8) 4549 9 0 5 vP05_16 = vP05_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_8 : Dense.pack (P.drop 8) 4549 9 0 5 0 = vP05_8 :=
  Dense.suffix (start := 8) (count := 8) qP05_16 pP05_8

private noncomputable def vP05_0 : Nat :=
  sevenBlock! P 4549 9 0 5 0 8 vP05_8

private theorem pP05_0 : Dense.pack (P.take 8) 4549 9 0 5 vP05_8 = vP05_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_0 : Dense.pack P 4549 9 0 5 0 = vP05_0 :=
  Dense.first (count := 8) qP05_8 pP05_0

private noncomputable def vQ05_104 : Nat :=
  sevenBlock! Q 4549 9 0 5 104 5 0

private theorem qQ05_104 : Dense.pack (Q.drop 104) 4549 9 0 5 0 = vQ05_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ05_96 : Nat :=
  sevenBlock! Q 4549 9 0 5 96 8 vQ05_104

private theorem pQ05_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 9 0 5 vQ05_104 = vQ05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_96 : Dense.pack (Q.drop 96) 4549 9 0 5 0 = vQ05_96 :=
  Dense.suffix (start := 96) (count := 8) qQ05_104 pQ05_96

private noncomputable def vQ05_88 : Nat :=
  sevenBlock! Q 4549 9 0 5 88 8 vQ05_96

private theorem pQ05_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 9 0 5 vQ05_96 = vQ05_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_88 : Dense.pack (Q.drop 88) 4549 9 0 5 0 = vQ05_88 :=
  Dense.suffix (start := 88) (count := 8) qQ05_96 pQ05_88

private noncomputable def vQ05_80 : Nat :=
  sevenBlock! Q 4549 9 0 5 80 8 vQ05_88

private theorem pQ05_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 9 0 5 vQ05_88 = vQ05_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_80 : Dense.pack (Q.drop 80) 4549 9 0 5 0 = vQ05_80 :=
  Dense.suffix (start := 80) (count := 8) qQ05_88 pQ05_80

private noncomputable def vQ05_72 : Nat :=
  sevenBlock! Q 4549 9 0 5 72 8 vQ05_80

private theorem pQ05_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 9 0 5 vQ05_80 = vQ05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_72 : Dense.pack (Q.drop 72) 4549 9 0 5 0 = vQ05_72 :=
  Dense.suffix (start := 72) (count := 8) qQ05_80 pQ05_72

private noncomputable def vQ05_64 : Nat :=
  sevenBlock! Q 4549 9 0 5 64 8 vQ05_72

private theorem pQ05_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 9 0 5 vQ05_72 = vQ05_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_64 : Dense.pack (Q.drop 64) 4549 9 0 5 0 = vQ05_64 :=
  Dense.suffix (start := 64) (count := 8) qQ05_72 pQ05_64

private noncomputable def vQ05_56 : Nat :=
  sevenBlock! Q 4549 9 0 5 56 8 vQ05_64

private theorem pQ05_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 9 0 5 vQ05_64 = vQ05_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_56 : Dense.pack (Q.drop 56) 4549 9 0 5 0 = vQ05_56 :=
  Dense.suffix (start := 56) (count := 8) qQ05_64 pQ05_56

private noncomputable def vQ05_48 : Nat :=
  sevenBlock! Q 4549 9 0 5 48 8 vQ05_56

private theorem pQ05_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 9 0 5 vQ05_56 = vQ05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_48 : Dense.pack (Q.drop 48) 4549 9 0 5 0 = vQ05_48 :=
  Dense.suffix (start := 48) (count := 8) qQ05_56 pQ05_48

private noncomputable def vQ05_40 : Nat :=
  sevenBlock! Q 4549 9 0 5 40 8 vQ05_48

private theorem pQ05_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 9 0 5 vQ05_48 = vQ05_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_40 : Dense.pack (Q.drop 40) 4549 9 0 5 0 = vQ05_40 :=
  Dense.suffix (start := 40) (count := 8) qQ05_48 pQ05_40

private noncomputable def vQ05_32 : Nat :=
  sevenBlock! Q 4549 9 0 5 32 8 vQ05_40

private theorem pQ05_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 9 0 5 vQ05_40 = vQ05_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_32 : Dense.pack (Q.drop 32) 4549 9 0 5 0 = vQ05_32 :=
  Dense.suffix (start := 32) (count := 8) qQ05_40 pQ05_32

private noncomputable def vQ05_24 : Nat :=
  sevenBlock! Q 4549 9 0 5 24 8 vQ05_32

private theorem pQ05_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 9 0 5 vQ05_32 = vQ05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_24 : Dense.pack (Q.drop 24) 4549 9 0 5 0 = vQ05_24 :=
  Dense.suffix (start := 24) (count := 8) qQ05_32 pQ05_24

private noncomputable def vQ05_16 : Nat :=
  sevenBlock! Q 4549 9 0 5 16 8 vQ05_24

private theorem pQ05_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 9 0 5 vQ05_24 = vQ05_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_16 : Dense.pack (Q.drop 16) 4549 9 0 5 0 = vQ05_16 :=
  Dense.suffix (start := 16) (count := 8) qQ05_24 pQ05_16

private noncomputable def vQ05_8 : Nat :=
  sevenBlock! Q 4549 9 0 5 8 8 vQ05_16

private theorem pQ05_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 9 0 5 vQ05_16 = vQ05_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_8 : Dense.pack (Q.drop 8) 4549 9 0 5 0 = vQ05_8 :=
  Dense.suffix (start := 8) (count := 8) qQ05_16 pQ05_8

private theorem pQ05_0 : Dense.pack (Q.take 8) 4549 9 0 5 vQ05_8 = vP05_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_0 : Dense.pack Q 4549 9 0 5 0 = vP05_0 :=
  Dense.first (count := 8) qQ05_8 pQ05_0

theorem joinedB05 : Dense.widePack P 4549 9 0 5 0 = Dense.widePack Q 4549 9 0 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP05_0.trans qQ05_0.symm

end Erdos699.Peaks.Eight.Flip1206.Poly
