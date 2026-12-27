module

public import Erdos699.EightEarlyFlip1206PolyBData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 2
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip1206.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP20_104 : Nat :=
  sevenBlock! P 4549 8 2 0 104 5 0

private theorem qP20_104 : Dense.pack (P.drop 104) 4549 8 2 0 0 = vP20_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP20_96 : Nat :=
  sevenBlock! P 4549 8 2 0 96 8 vP20_104

private theorem pP20_96 :
    Dense.pack ((P.drop 96).take 8) 4549 8 2 0 vP20_104 = vP20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_96 : Dense.pack (P.drop 96) 4549 8 2 0 0 = vP20_96 :=
  Dense.suffix (start := 96) (count := 8) qP20_104 pP20_96

private noncomputable def vP20_88 : Nat :=
  sevenBlock! P 4549 8 2 0 88 8 vP20_96

private theorem pP20_88 :
    Dense.pack ((P.drop 88).take 8) 4549 8 2 0 vP20_96 = vP20_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_88 : Dense.pack (P.drop 88) 4549 8 2 0 0 = vP20_88 :=
  Dense.suffix (start := 88) (count := 8) qP20_96 pP20_88

private noncomputable def vP20_80 : Nat :=
  sevenBlock! P 4549 8 2 0 80 8 vP20_88

private theorem pP20_80 :
    Dense.pack ((P.drop 80).take 8) 4549 8 2 0 vP20_88 = vP20_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_80 : Dense.pack (P.drop 80) 4549 8 2 0 0 = vP20_80 :=
  Dense.suffix (start := 80) (count := 8) qP20_88 pP20_80

private noncomputable def vP20_72 : Nat :=
  sevenBlock! P 4549 8 2 0 72 8 vP20_80

private theorem pP20_72 :
    Dense.pack ((P.drop 72).take 8) 4549 8 2 0 vP20_80 = vP20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_72 : Dense.pack (P.drop 72) 4549 8 2 0 0 = vP20_72 :=
  Dense.suffix (start := 72) (count := 8) qP20_80 pP20_72

private noncomputable def vP20_64 : Nat :=
  sevenBlock! P 4549 8 2 0 64 8 vP20_72

private theorem pP20_64 :
    Dense.pack ((P.drop 64).take 8) 4549 8 2 0 vP20_72 = vP20_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_64 : Dense.pack (P.drop 64) 4549 8 2 0 0 = vP20_64 :=
  Dense.suffix (start := 64) (count := 8) qP20_72 pP20_64

private noncomputable def vP20_56 : Nat :=
  sevenBlock! P 4549 8 2 0 56 8 vP20_64

private theorem pP20_56 :
    Dense.pack ((P.drop 56).take 8) 4549 8 2 0 vP20_64 = vP20_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_56 : Dense.pack (P.drop 56) 4549 8 2 0 0 = vP20_56 :=
  Dense.suffix (start := 56) (count := 8) qP20_64 pP20_56

private noncomputable def vP20_48 : Nat :=
  sevenBlock! P 4549 8 2 0 48 8 vP20_56

private theorem pP20_48 :
    Dense.pack ((P.drop 48).take 8) 4549 8 2 0 vP20_56 = vP20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_48 : Dense.pack (P.drop 48) 4549 8 2 0 0 = vP20_48 :=
  Dense.suffix (start := 48) (count := 8) qP20_56 pP20_48

private noncomputable def vP20_40 : Nat :=
  sevenBlock! P 4549 8 2 0 40 8 vP20_48

private theorem pP20_40 :
    Dense.pack ((P.drop 40).take 8) 4549 8 2 0 vP20_48 = vP20_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_40 : Dense.pack (P.drop 40) 4549 8 2 0 0 = vP20_40 :=
  Dense.suffix (start := 40) (count := 8) qP20_48 pP20_40

private noncomputable def vP20_32 : Nat :=
  sevenBlock! P 4549 8 2 0 32 8 vP20_40

private theorem pP20_32 :
    Dense.pack ((P.drop 32).take 8) 4549 8 2 0 vP20_40 = vP20_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_32 : Dense.pack (P.drop 32) 4549 8 2 0 0 = vP20_32 :=
  Dense.suffix (start := 32) (count := 8) qP20_40 pP20_32

private noncomputable def vP20_24 : Nat :=
  sevenBlock! P 4549 8 2 0 24 8 vP20_32

private theorem pP20_24 :
    Dense.pack ((P.drop 24).take 8) 4549 8 2 0 vP20_32 = vP20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_24 : Dense.pack (P.drop 24) 4549 8 2 0 0 = vP20_24 :=
  Dense.suffix (start := 24) (count := 8) qP20_32 pP20_24

private noncomputable def vP20_16 : Nat :=
  sevenBlock! P 4549 8 2 0 16 8 vP20_24

private theorem pP20_16 :
    Dense.pack ((P.drop 16).take 8) 4549 8 2 0 vP20_24 = vP20_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_16 : Dense.pack (P.drop 16) 4549 8 2 0 0 = vP20_16 :=
  Dense.suffix (start := 16) (count := 8) qP20_24 pP20_16

private noncomputable def vP20_8 : Nat :=
  sevenBlock! P 4549 8 2 0 8 8 vP20_16

private theorem pP20_8 :
    Dense.pack ((P.drop 8).take 8) 4549 8 2 0 vP20_16 = vP20_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_8 : Dense.pack (P.drop 8) 4549 8 2 0 0 = vP20_8 :=
  Dense.suffix (start := 8) (count := 8) qP20_16 pP20_8

private noncomputable def vP20_0 : Nat :=
  sevenBlock! P 4549 8 2 0 0 8 vP20_8

private theorem pP20_0 : Dense.pack (P.take 8) 4549 8 2 0 vP20_8 = vP20_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_0 : Dense.pack P 4549 8 2 0 0 = vP20_0 :=
  Dense.first (count := 8) qP20_8 pP20_0

private noncomputable def vQ20_104 : Nat :=
  sevenBlock! Q 4549 8 2 0 104 5 0

private theorem qQ20_104 : Dense.pack (Q.drop 104) 4549 8 2 0 0 = vQ20_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ20_96 : Nat :=
  sevenBlock! Q 4549 8 2 0 96 8 vQ20_104

private theorem pQ20_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 8 2 0 vQ20_104 = vQ20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_96 : Dense.pack (Q.drop 96) 4549 8 2 0 0 = vQ20_96 :=
  Dense.suffix (start := 96) (count := 8) qQ20_104 pQ20_96

private noncomputable def vQ20_88 : Nat :=
  sevenBlock! Q 4549 8 2 0 88 8 vQ20_96

private theorem pQ20_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 8 2 0 vQ20_96 = vQ20_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_88 : Dense.pack (Q.drop 88) 4549 8 2 0 0 = vQ20_88 :=
  Dense.suffix (start := 88) (count := 8) qQ20_96 pQ20_88

private noncomputable def vQ20_80 : Nat :=
  sevenBlock! Q 4549 8 2 0 80 8 vQ20_88

private theorem pQ20_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 8 2 0 vQ20_88 = vQ20_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_80 : Dense.pack (Q.drop 80) 4549 8 2 0 0 = vQ20_80 :=
  Dense.suffix (start := 80) (count := 8) qQ20_88 pQ20_80

private noncomputable def vQ20_72 : Nat :=
  sevenBlock! Q 4549 8 2 0 72 8 vQ20_80

private theorem pQ20_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 8 2 0 vQ20_80 = vQ20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_72 : Dense.pack (Q.drop 72) 4549 8 2 0 0 = vQ20_72 :=
  Dense.suffix (start := 72) (count := 8) qQ20_80 pQ20_72

private noncomputable def vQ20_64 : Nat :=
  sevenBlock! Q 4549 8 2 0 64 8 vQ20_72

private theorem pQ20_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 8 2 0 vQ20_72 = vQ20_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_64 : Dense.pack (Q.drop 64) 4549 8 2 0 0 = vQ20_64 :=
  Dense.suffix (start := 64) (count := 8) qQ20_72 pQ20_64

private noncomputable def vQ20_56 : Nat :=
  sevenBlock! Q 4549 8 2 0 56 8 vQ20_64

private theorem pQ20_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 8 2 0 vQ20_64 = vQ20_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_56 : Dense.pack (Q.drop 56) 4549 8 2 0 0 = vQ20_56 :=
  Dense.suffix (start := 56) (count := 8) qQ20_64 pQ20_56

private noncomputable def vQ20_48 : Nat :=
  sevenBlock! Q 4549 8 2 0 48 8 vQ20_56

private theorem pQ20_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 8 2 0 vQ20_56 = vQ20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_48 : Dense.pack (Q.drop 48) 4549 8 2 0 0 = vQ20_48 :=
  Dense.suffix (start := 48) (count := 8) qQ20_56 pQ20_48

private noncomputable def vQ20_40 : Nat :=
  sevenBlock! Q 4549 8 2 0 40 8 vQ20_48

private theorem pQ20_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 8 2 0 vQ20_48 = vQ20_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_40 : Dense.pack (Q.drop 40) 4549 8 2 0 0 = vQ20_40 :=
  Dense.suffix (start := 40) (count := 8) qQ20_48 pQ20_40

private noncomputable def vQ20_32 : Nat :=
  sevenBlock! Q 4549 8 2 0 32 8 vQ20_40

private theorem pQ20_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 8 2 0 vQ20_40 = vQ20_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_32 : Dense.pack (Q.drop 32) 4549 8 2 0 0 = vQ20_32 :=
  Dense.suffix (start := 32) (count := 8) qQ20_40 pQ20_32

private noncomputable def vQ20_24 : Nat :=
  sevenBlock! Q 4549 8 2 0 24 8 vQ20_32

private theorem pQ20_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 8 2 0 vQ20_32 = vQ20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_24 : Dense.pack (Q.drop 24) 4549 8 2 0 0 = vQ20_24 :=
  Dense.suffix (start := 24) (count := 8) qQ20_32 pQ20_24

private noncomputable def vQ20_16 : Nat :=
  sevenBlock! Q 4549 8 2 0 16 8 vQ20_24

private theorem pQ20_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 8 2 0 vQ20_24 = vQ20_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_16 : Dense.pack (Q.drop 16) 4549 8 2 0 0 = vQ20_16 :=
  Dense.suffix (start := 16) (count := 8) qQ20_24 pQ20_16

private noncomputable def vQ20_8 : Nat :=
  sevenBlock! Q 4549 8 2 0 8 8 vQ20_16

private theorem pQ20_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 8 2 0 vQ20_16 = vQ20_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_8 : Dense.pack (Q.drop 8) 4549 8 2 0 0 = vQ20_8 :=
  Dense.suffix (start := 8) (count := 8) qQ20_16 pQ20_8

private theorem pQ20_0 : Dense.pack (Q.take 8) 4549 8 2 0 vQ20_8 = vP20_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_0 : Dense.pack Q 4549 8 2 0 0 = vP20_0 :=
  Dense.first (count := 8) qQ20_8 pQ20_0

theorem joinedB20 : Dense.widePack P 4549 8 2 0 0 = Dense.widePack Q 4549 8 2 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP20_0.trans qQ20_0.symm

private noncomputable def vP21_104 : Nat :=
  sevenBlock! P 4549 28 2 1 104 5 0

private theorem qP21_104 : Dense.pack (P.drop 104) 4549 28 2 1 0 = vP21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP21_96 : Nat :=
  sevenBlock! P 4549 28 2 1 96 8 vP21_104

private theorem pP21_96 :
    Dense.pack ((P.drop 96).take 8) 4549 28 2 1 vP21_104 = vP21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_96 : Dense.pack (P.drop 96) 4549 28 2 1 0 = vP21_96 :=
  Dense.suffix (start := 96) (count := 8) qP21_104 pP21_96

private noncomputable def vP21_88 : Nat :=
  sevenBlock! P 4549 28 2 1 88 8 vP21_96

private theorem pP21_88 :
    Dense.pack ((P.drop 88).take 8) 4549 28 2 1 vP21_96 = vP21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_88 : Dense.pack (P.drop 88) 4549 28 2 1 0 = vP21_88 :=
  Dense.suffix (start := 88) (count := 8) qP21_96 pP21_88

private noncomputable def vP21_80 : Nat :=
  sevenBlock! P 4549 28 2 1 80 8 vP21_88

private theorem pP21_80 :
    Dense.pack ((P.drop 80).take 8) 4549 28 2 1 vP21_88 = vP21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_80 : Dense.pack (P.drop 80) 4549 28 2 1 0 = vP21_80 :=
  Dense.suffix (start := 80) (count := 8) qP21_88 pP21_80

private noncomputable def vP21_72 : Nat :=
  sevenBlock! P 4549 28 2 1 72 8 vP21_80

private theorem pP21_72 :
    Dense.pack ((P.drop 72).take 8) 4549 28 2 1 vP21_80 = vP21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_72 : Dense.pack (P.drop 72) 4549 28 2 1 0 = vP21_72 :=
  Dense.suffix (start := 72) (count := 8) qP21_80 pP21_72

private noncomputable def vP21_64 : Nat :=
  sevenBlock! P 4549 28 2 1 64 8 vP21_72

private theorem pP21_64 :
    Dense.pack ((P.drop 64).take 8) 4549 28 2 1 vP21_72 = vP21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_64 : Dense.pack (P.drop 64) 4549 28 2 1 0 = vP21_64 :=
  Dense.suffix (start := 64) (count := 8) qP21_72 pP21_64

private noncomputable def vP21_56 : Nat :=
  sevenBlock! P 4549 28 2 1 56 8 vP21_64

private theorem pP21_56 :
    Dense.pack ((P.drop 56).take 8) 4549 28 2 1 vP21_64 = vP21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_56 : Dense.pack (P.drop 56) 4549 28 2 1 0 = vP21_56 :=
  Dense.suffix (start := 56) (count := 8) qP21_64 pP21_56

private noncomputable def vP21_48 : Nat :=
  sevenBlock! P 4549 28 2 1 48 8 vP21_56

private theorem pP21_48 :
    Dense.pack ((P.drop 48).take 8) 4549 28 2 1 vP21_56 = vP21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_48 : Dense.pack (P.drop 48) 4549 28 2 1 0 = vP21_48 :=
  Dense.suffix (start := 48) (count := 8) qP21_56 pP21_48

private noncomputable def vP21_40 : Nat :=
  sevenBlock! P 4549 28 2 1 40 8 vP21_48

private theorem pP21_40 :
    Dense.pack ((P.drop 40).take 8) 4549 28 2 1 vP21_48 = vP21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_40 : Dense.pack (P.drop 40) 4549 28 2 1 0 = vP21_40 :=
  Dense.suffix (start := 40) (count := 8) qP21_48 pP21_40

private noncomputable def vP21_32 : Nat :=
  sevenBlock! P 4549 28 2 1 32 8 vP21_40

private theorem pP21_32 :
    Dense.pack ((P.drop 32).take 8) 4549 28 2 1 vP21_40 = vP21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_32 : Dense.pack (P.drop 32) 4549 28 2 1 0 = vP21_32 :=
  Dense.suffix (start := 32) (count := 8) qP21_40 pP21_32

private noncomputable def vP21_24 : Nat :=
  sevenBlock! P 4549 28 2 1 24 8 vP21_32

private theorem pP21_24 :
    Dense.pack ((P.drop 24).take 8) 4549 28 2 1 vP21_32 = vP21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_24 : Dense.pack (P.drop 24) 4549 28 2 1 0 = vP21_24 :=
  Dense.suffix (start := 24) (count := 8) qP21_32 pP21_24

private noncomputable def vP21_16 : Nat :=
  sevenBlock! P 4549 28 2 1 16 8 vP21_24

private theorem pP21_16 :
    Dense.pack ((P.drop 16).take 8) 4549 28 2 1 vP21_24 = vP21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_16 : Dense.pack (P.drop 16) 4549 28 2 1 0 = vP21_16 :=
  Dense.suffix (start := 16) (count := 8) qP21_24 pP21_16

private noncomputable def vP21_8 : Nat :=
  sevenBlock! P 4549 28 2 1 8 8 vP21_16

private theorem pP21_8 :
    Dense.pack ((P.drop 8).take 8) 4549 28 2 1 vP21_16 = vP21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_8 : Dense.pack (P.drop 8) 4549 28 2 1 0 = vP21_8 :=
  Dense.suffix (start := 8) (count := 8) qP21_16 pP21_8

private noncomputable def vP21_0 : Nat :=
  sevenBlock! P 4549 28 2 1 0 8 vP21_8

private theorem pP21_0 : Dense.pack (P.take 8) 4549 28 2 1 vP21_8 = vP21_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_0 : Dense.pack P 4549 28 2 1 0 = vP21_0 :=
  Dense.first (count := 8) qP21_8 pP21_0

private noncomputable def vQ21_104 : Nat :=
  sevenBlock! Q 4549 28 2 1 104 5 0

private theorem qQ21_104 : Dense.pack (Q.drop 104) 4549 28 2 1 0 = vQ21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ21_96 : Nat :=
  sevenBlock! Q 4549 28 2 1 96 8 vQ21_104

private theorem pQ21_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 28 2 1 vQ21_104 = vQ21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_96 : Dense.pack (Q.drop 96) 4549 28 2 1 0 = vQ21_96 :=
  Dense.suffix (start := 96) (count := 8) qQ21_104 pQ21_96

private noncomputable def vQ21_88 : Nat :=
  sevenBlock! Q 4549 28 2 1 88 8 vQ21_96

private theorem pQ21_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 28 2 1 vQ21_96 = vQ21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_88 : Dense.pack (Q.drop 88) 4549 28 2 1 0 = vQ21_88 :=
  Dense.suffix (start := 88) (count := 8) qQ21_96 pQ21_88

private noncomputable def vQ21_80 : Nat :=
  sevenBlock! Q 4549 28 2 1 80 8 vQ21_88

private theorem pQ21_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 28 2 1 vQ21_88 = vQ21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_80 : Dense.pack (Q.drop 80) 4549 28 2 1 0 = vQ21_80 :=
  Dense.suffix (start := 80) (count := 8) qQ21_88 pQ21_80

private noncomputable def vQ21_72 : Nat :=
  sevenBlock! Q 4549 28 2 1 72 8 vQ21_80

private theorem pQ21_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 28 2 1 vQ21_80 = vQ21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_72 : Dense.pack (Q.drop 72) 4549 28 2 1 0 = vQ21_72 :=
  Dense.suffix (start := 72) (count := 8) qQ21_80 pQ21_72

private noncomputable def vQ21_64 : Nat :=
  sevenBlock! Q 4549 28 2 1 64 8 vQ21_72

private theorem pQ21_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 28 2 1 vQ21_72 = vQ21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_64 : Dense.pack (Q.drop 64) 4549 28 2 1 0 = vQ21_64 :=
  Dense.suffix (start := 64) (count := 8) qQ21_72 pQ21_64

private noncomputable def vQ21_56 : Nat :=
  sevenBlock! Q 4549 28 2 1 56 8 vQ21_64

private theorem pQ21_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 28 2 1 vQ21_64 = vQ21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_56 : Dense.pack (Q.drop 56) 4549 28 2 1 0 = vQ21_56 :=
  Dense.suffix (start := 56) (count := 8) qQ21_64 pQ21_56

private noncomputable def vQ21_48 : Nat :=
  sevenBlock! Q 4549 28 2 1 48 8 vQ21_56

private theorem pQ21_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 28 2 1 vQ21_56 = vQ21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_48 : Dense.pack (Q.drop 48) 4549 28 2 1 0 = vQ21_48 :=
  Dense.suffix (start := 48) (count := 8) qQ21_56 pQ21_48

private noncomputable def vQ21_40 : Nat :=
  sevenBlock! Q 4549 28 2 1 40 8 vQ21_48

private theorem pQ21_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 28 2 1 vQ21_48 = vQ21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_40 : Dense.pack (Q.drop 40) 4549 28 2 1 0 = vQ21_40 :=
  Dense.suffix (start := 40) (count := 8) qQ21_48 pQ21_40

private noncomputable def vQ21_32 : Nat :=
  sevenBlock! Q 4549 28 2 1 32 8 vQ21_40

private theorem pQ21_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 28 2 1 vQ21_40 = vQ21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_32 : Dense.pack (Q.drop 32) 4549 28 2 1 0 = vQ21_32 :=
  Dense.suffix (start := 32) (count := 8) qQ21_40 pQ21_32

private noncomputable def vQ21_24 : Nat :=
  sevenBlock! Q 4549 28 2 1 24 8 vQ21_32

private theorem pQ21_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 28 2 1 vQ21_32 = vQ21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_24 : Dense.pack (Q.drop 24) 4549 28 2 1 0 = vQ21_24 :=
  Dense.suffix (start := 24) (count := 8) qQ21_32 pQ21_24

private noncomputable def vQ21_16 : Nat :=
  sevenBlock! Q 4549 28 2 1 16 8 vQ21_24

private theorem pQ21_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 28 2 1 vQ21_24 = vQ21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_16 : Dense.pack (Q.drop 16) 4549 28 2 1 0 = vQ21_16 :=
  Dense.suffix (start := 16) (count := 8) qQ21_24 pQ21_16

private noncomputable def vQ21_8 : Nat :=
  sevenBlock! Q 4549 28 2 1 8 8 vQ21_16

private theorem pQ21_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 28 2 1 vQ21_16 = vQ21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_8 : Dense.pack (Q.drop 8) 4549 28 2 1 0 = vQ21_8 :=
  Dense.suffix (start := 8) (count := 8) qQ21_16 pQ21_8

private theorem pQ21_0 : Dense.pack (Q.take 8) 4549 28 2 1 vQ21_8 = vP21_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_0 : Dense.pack Q 4549 28 2 1 0 = vP21_0 :=
  Dense.first (count := 8) qQ21_8 pQ21_0

theorem joinedB21 : Dense.widePack P 4549 28 2 1 0 = Dense.widePack Q 4549 28 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP21_0.trans qQ21_0.symm

private noncomputable def vP22_104 : Nat :=
  sevenBlock! P 4549 20 2 2 104 5 0

private theorem qP22_104 : Dense.pack (P.drop 104) 4549 20 2 2 0 = vP22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP22_96 : Nat :=
  sevenBlock! P 4549 20 2 2 96 8 vP22_104

private theorem pP22_96 :
    Dense.pack ((P.drop 96).take 8) 4549 20 2 2 vP22_104 = vP22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_96 : Dense.pack (P.drop 96) 4549 20 2 2 0 = vP22_96 :=
  Dense.suffix (start := 96) (count := 8) qP22_104 pP22_96

private noncomputable def vP22_88 : Nat :=
  sevenBlock! P 4549 20 2 2 88 8 vP22_96

private theorem pP22_88 :
    Dense.pack ((P.drop 88).take 8) 4549 20 2 2 vP22_96 = vP22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_88 : Dense.pack (P.drop 88) 4549 20 2 2 0 = vP22_88 :=
  Dense.suffix (start := 88) (count := 8) qP22_96 pP22_88

private noncomputable def vP22_80 : Nat :=
  sevenBlock! P 4549 20 2 2 80 8 vP22_88

private theorem pP22_80 :
    Dense.pack ((P.drop 80).take 8) 4549 20 2 2 vP22_88 = vP22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_80 : Dense.pack (P.drop 80) 4549 20 2 2 0 = vP22_80 :=
  Dense.suffix (start := 80) (count := 8) qP22_88 pP22_80

private noncomputable def vP22_72 : Nat :=
  sevenBlock! P 4549 20 2 2 72 8 vP22_80

private theorem pP22_72 :
    Dense.pack ((P.drop 72).take 8) 4549 20 2 2 vP22_80 = vP22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_72 : Dense.pack (P.drop 72) 4549 20 2 2 0 = vP22_72 :=
  Dense.suffix (start := 72) (count := 8) qP22_80 pP22_72

private noncomputable def vP22_64 : Nat :=
  sevenBlock! P 4549 20 2 2 64 8 vP22_72

private theorem pP22_64 :
    Dense.pack ((P.drop 64).take 8) 4549 20 2 2 vP22_72 = vP22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_64 : Dense.pack (P.drop 64) 4549 20 2 2 0 = vP22_64 :=
  Dense.suffix (start := 64) (count := 8) qP22_72 pP22_64

private noncomputable def vP22_56 : Nat :=
  sevenBlock! P 4549 20 2 2 56 8 vP22_64

private theorem pP22_56 :
    Dense.pack ((P.drop 56).take 8) 4549 20 2 2 vP22_64 = vP22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_56 : Dense.pack (P.drop 56) 4549 20 2 2 0 = vP22_56 :=
  Dense.suffix (start := 56) (count := 8) qP22_64 pP22_56

private noncomputable def vP22_48 : Nat :=
  sevenBlock! P 4549 20 2 2 48 8 vP22_56

private theorem pP22_48 :
    Dense.pack ((P.drop 48).take 8) 4549 20 2 2 vP22_56 = vP22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_48 : Dense.pack (P.drop 48) 4549 20 2 2 0 = vP22_48 :=
  Dense.suffix (start := 48) (count := 8) qP22_56 pP22_48

private noncomputable def vP22_40 : Nat :=
  sevenBlock! P 4549 20 2 2 40 8 vP22_48

private theorem pP22_40 :
    Dense.pack ((P.drop 40).take 8) 4549 20 2 2 vP22_48 = vP22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_40 : Dense.pack (P.drop 40) 4549 20 2 2 0 = vP22_40 :=
  Dense.suffix (start := 40) (count := 8) qP22_48 pP22_40

private noncomputable def vP22_32 : Nat :=
  sevenBlock! P 4549 20 2 2 32 8 vP22_40

private theorem pP22_32 :
    Dense.pack ((P.drop 32).take 8) 4549 20 2 2 vP22_40 = vP22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_32 : Dense.pack (P.drop 32) 4549 20 2 2 0 = vP22_32 :=
  Dense.suffix (start := 32) (count := 8) qP22_40 pP22_32

private noncomputable def vP22_24 : Nat :=
  sevenBlock! P 4549 20 2 2 24 8 vP22_32

private theorem pP22_24 :
    Dense.pack ((P.drop 24).take 8) 4549 20 2 2 vP22_32 = vP22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_24 : Dense.pack (P.drop 24) 4549 20 2 2 0 = vP22_24 :=
  Dense.suffix (start := 24) (count := 8) qP22_32 pP22_24

private noncomputable def vP22_16 : Nat :=
  sevenBlock! P 4549 20 2 2 16 8 vP22_24

private theorem pP22_16 :
    Dense.pack ((P.drop 16).take 8) 4549 20 2 2 vP22_24 = vP22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_16 : Dense.pack (P.drop 16) 4549 20 2 2 0 = vP22_16 :=
  Dense.suffix (start := 16) (count := 8) qP22_24 pP22_16

private noncomputable def vP22_8 : Nat :=
  sevenBlock! P 4549 20 2 2 8 8 vP22_16

private theorem pP22_8 :
    Dense.pack ((P.drop 8).take 8) 4549 20 2 2 vP22_16 = vP22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_8 : Dense.pack (P.drop 8) 4549 20 2 2 0 = vP22_8 :=
  Dense.suffix (start := 8) (count := 8) qP22_16 pP22_8

private noncomputable def vP22_0 : Nat :=
  sevenBlock! P 4549 20 2 2 0 8 vP22_8

private theorem pP22_0 : Dense.pack (P.take 8) 4549 20 2 2 vP22_8 = vP22_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_0 : Dense.pack P 4549 20 2 2 0 = vP22_0 :=
  Dense.first (count := 8) qP22_8 pP22_0

private noncomputable def vQ22_104 : Nat :=
  sevenBlock! Q 4549 20 2 2 104 5 0

private theorem qQ22_104 : Dense.pack (Q.drop 104) 4549 20 2 2 0 = vQ22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ22_96 : Nat :=
  sevenBlock! Q 4549 20 2 2 96 8 vQ22_104

private theorem pQ22_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 20 2 2 vQ22_104 = vQ22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_96 : Dense.pack (Q.drop 96) 4549 20 2 2 0 = vQ22_96 :=
  Dense.suffix (start := 96) (count := 8) qQ22_104 pQ22_96

private noncomputable def vQ22_88 : Nat :=
  sevenBlock! Q 4549 20 2 2 88 8 vQ22_96

private theorem pQ22_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 20 2 2 vQ22_96 = vQ22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_88 : Dense.pack (Q.drop 88) 4549 20 2 2 0 = vQ22_88 :=
  Dense.suffix (start := 88) (count := 8) qQ22_96 pQ22_88

private noncomputable def vQ22_80 : Nat :=
  sevenBlock! Q 4549 20 2 2 80 8 vQ22_88

private theorem pQ22_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 20 2 2 vQ22_88 = vQ22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_80 : Dense.pack (Q.drop 80) 4549 20 2 2 0 = vQ22_80 :=
  Dense.suffix (start := 80) (count := 8) qQ22_88 pQ22_80

private noncomputable def vQ22_72 : Nat :=
  sevenBlock! Q 4549 20 2 2 72 8 vQ22_80

private theorem pQ22_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 20 2 2 vQ22_80 = vQ22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_72 : Dense.pack (Q.drop 72) 4549 20 2 2 0 = vQ22_72 :=
  Dense.suffix (start := 72) (count := 8) qQ22_80 pQ22_72

private noncomputable def vQ22_64 : Nat :=
  sevenBlock! Q 4549 20 2 2 64 8 vQ22_72

private theorem pQ22_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 20 2 2 vQ22_72 = vQ22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_64 : Dense.pack (Q.drop 64) 4549 20 2 2 0 = vQ22_64 :=
  Dense.suffix (start := 64) (count := 8) qQ22_72 pQ22_64

private noncomputable def vQ22_56 : Nat :=
  sevenBlock! Q 4549 20 2 2 56 8 vQ22_64

private theorem pQ22_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 20 2 2 vQ22_64 = vQ22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_56 : Dense.pack (Q.drop 56) 4549 20 2 2 0 = vQ22_56 :=
  Dense.suffix (start := 56) (count := 8) qQ22_64 pQ22_56

private noncomputable def vQ22_48 : Nat :=
  sevenBlock! Q 4549 20 2 2 48 8 vQ22_56

private theorem pQ22_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 20 2 2 vQ22_56 = vQ22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_48 : Dense.pack (Q.drop 48) 4549 20 2 2 0 = vQ22_48 :=
  Dense.suffix (start := 48) (count := 8) qQ22_56 pQ22_48

private noncomputable def vQ22_40 : Nat :=
  sevenBlock! Q 4549 20 2 2 40 8 vQ22_48

private theorem pQ22_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 20 2 2 vQ22_48 = vQ22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_40 : Dense.pack (Q.drop 40) 4549 20 2 2 0 = vQ22_40 :=
  Dense.suffix (start := 40) (count := 8) qQ22_48 pQ22_40

private noncomputable def vQ22_32 : Nat :=
  sevenBlock! Q 4549 20 2 2 32 8 vQ22_40

private theorem pQ22_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 20 2 2 vQ22_40 = vQ22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_32 : Dense.pack (Q.drop 32) 4549 20 2 2 0 = vQ22_32 :=
  Dense.suffix (start := 32) (count := 8) qQ22_40 pQ22_32

private noncomputable def vQ22_24 : Nat :=
  sevenBlock! Q 4549 20 2 2 24 8 vQ22_32

private theorem pQ22_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 20 2 2 vQ22_32 = vQ22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_24 : Dense.pack (Q.drop 24) 4549 20 2 2 0 = vQ22_24 :=
  Dense.suffix (start := 24) (count := 8) qQ22_32 pQ22_24

private noncomputable def vQ22_16 : Nat :=
  sevenBlock! Q 4549 20 2 2 16 8 vQ22_24

private theorem pQ22_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 20 2 2 vQ22_24 = vQ22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_16 : Dense.pack (Q.drop 16) 4549 20 2 2 0 = vQ22_16 :=
  Dense.suffix (start := 16) (count := 8) qQ22_24 pQ22_16

private noncomputable def vQ22_8 : Nat :=
  sevenBlock! Q 4549 20 2 2 8 8 vQ22_16

private theorem pQ22_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 20 2 2 vQ22_16 = vQ22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_8 : Dense.pack (Q.drop 8) 4549 20 2 2 0 = vQ22_8 :=
  Dense.suffix (start := 8) (count := 8) qQ22_16 pQ22_8

private theorem pQ22_0 : Dense.pack (Q.take 8) 4549 20 2 2 vQ22_8 = vP22_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_0 : Dense.pack Q 4549 20 2 2 0 = vP22_0 :=
  Dense.first (count := 8) qQ22_8 pQ22_0

theorem joinedB22 : Dense.widePack P 4549 20 2 2 0 = Dense.widePack Q 4549 20 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP22_0.trans qQ22_0.symm

private noncomputable def vP23_104 : Nat :=
  sevenBlock! P 4549 21 2 3 104 5 0

private theorem qP23_104 : Dense.pack (P.drop 104) 4549 21 2 3 0 = vP23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP23_96 : Nat :=
  sevenBlock! P 4549 21 2 3 96 8 vP23_104

private theorem pP23_96 :
    Dense.pack ((P.drop 96).take 8) 4549 21 2 3 vP23_104 = vP23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_96 : Dense.pack (P.drop 96) 4549 21 2 3 0 = vP23_96 :=
  Dense.suffix (start := 96) (count := 8) qP23_104 pP23_96

private noncomputable def vP23_88 : Nat :=
  sevenBlock! P 4549 21 2 3 88 8 vP23_96

private theorem pP23_88 :
    Dense.pack ((P.drop 88).take 8) 4549 21 2 3 vP23_96 = vP23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_88 : Dense.pack (P.drop 88) 4549 21 2 3 0 = vP23_88 :=
  Dense.suffix (start := 88) (count := 8) qP23_96 pP23_88

private noncomputable def vP23_80 : Nat :=
  sevenBlock! P 4549 21 2 3 80 8 vP23_88

private theorem pP23_80 :
    Dense.pack ((P.drop 80).take 8) 4549 21 2 3 vP23_88 = vP23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_80 : Dense.pack (P.drop 80) 4549 21 2 3 0 = vP23_80 :=
  Dense.suffix (start := 80) (count := 8) qP23_88 pP23_80

private noncomputable def vP23_72 : Nat :=
  sevenBlock! P 4549 21 2 3 72 8 vP23_80

private theorem pP23_72 :
    Dense.pack ((P.drop 72).take 8) 4549 21 2 3 vP23_80 = vP23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_72 : Dense.pack (P.drop 72) 4549 21 2 3 0 = vP23_72 :=
  Dense.suffix (start := 72) (count := 8) qP23_80 pP23_72

private noncomputable def vP23_64 : Nat :=
  sevenBlock! P 4549 21 2 3 64 8 vP23_72

private theorem pP23_64 :
    Dense.pack ((P.drop 64).take 8) 4549 21 2 3 vP23_72 = vP23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_64 : Dense.pack (P.drop 64) 4549 21 2 3 0 = vP23_64 :=
  Dense.suffix (start := 64) (count := 8) qP23_72 pP23_64

private noncomputable def vP23_56 : Nat :=
  sevenBlock! P 4549 21 2 3 56 8 vP23_64

private theorem pP23_56 :
    Dense.pack ((P.drop 56).take 8) 4549 21 2 3 vP23_64 = vP23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_56 : Dense.pack (P.drop 56) 4549 21 2 3 0 = vP23_56 :=
  Dense.suffix (start := 56) (count := 8) qP23_64 pP23_56

private noncomputable def vP23_48 : Nat :=
  sevenBlock! P 4549 21 2 3 48 8 vP23_56

private theorem pP23_48 :
    Dense.pack ((P.drop 48).take 8) 4549 21 2 3 vP23_56 = vP23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_48 : Dense.pack (P.drop 48) 4549 21 2 3 0 = vP23_48 :=
  Dense.suffix (start := 48) (count := 8) qP23_56 pP23_48

private noncomputable def vP23_40 : Nat :=
  sevenBlock! P 4549 21 2 3 40 8 vP23_48

private theorem pP23_40 :
    Dense.pack ((P.drop 40).take 8) 4549 21 2 3 vP23_48 = vP23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_40 : Dense.pack (P.drop 40) 4549 21 2 3 0 = vP23_40 :=
  Dense.suffix (start := 40) (count := 8) qP23_48 pP23_40

private noncomputable def vP23_32 : Nat :=
  sevenBlock! P 4549 21 2 3 32 8 vP23_40

private theorem pP23_32 :
    Dense.pack ((P.drop 32).take 8) 4549 21 2 3 vP23_40 = vP23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_32 : Dense.pack (P.drop 32) 4549 21 2 3 0 = vP23_32 :=
  Dense.suffix (start := 32) (count := 8) qP23_40 pP23_32

private noncomputable def vP23_24 : Nat :=
  sevenBlock! P 4549 21 2 3 24 8 vP23_32

private theorem pP23_24 :
    Dense.pack ((P.drop 24).take 8) 4549 21 2 3 vP23_32 = vP23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_24 : Dense.pack (P.drop 24) 4549 21 2 3 0 = vP23_24 :=
  Dense.suffix (start := 24) (count := 8) qP23_32 pP23_24

private noncomputable def vP23_16 : Nat :=
  sevenBlock! P 4549 21 2 3 16 8 vP23_24

private theorem pP23_16 :
    Dense.pack ((P.drop 16).take 8) 4549 21 2 3 vP23_24 = vP23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_16 : Dense.pack (P.drop 16) 4549 21 2 3 0 = vP23_16 :=
  Dense.suffix (start := 16) (count := 8) qP23_24 pP23_16

private noncomputable def vP23_8 : Nat :=
  sevenBlock! P 4549 21 2 3 8 8 vP23_16

private theorem pP23_8 :
    Dense.pack ((P.drop 8).take 8) 4549 21 2 3 vP23_16 = vP23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_8 : Dense.pack (P.drop 8) 4549 21 2 3 0 = vP23_8 :=
  Dense.suffix (start := 8) (count := 8) qP23_16 pP23_8

private noncomputable def vP23_0 : Nat :=
  sevenBlock! P 4549 21 2 3 0 8 vP23_8

private theorem pP23_0 : Dense.pack (P.take 8) 4549 21 2 3 vP23_8 = vP23_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_0 : Dense.pack P 4549 21 2 3 0 = vP23_0 :=
  Dense.first (count := 8) qP23_8 pP23_0

private noncomputable def vQ23_104 : Nat :=
  sevenBlock! Q 4549 21 2 3 104 5 0

private theorem qQ23_104 : Dense.pack (Q.drop 104) 4549 21 2 3 0 = vQ23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ23_96 : Nat :=
  sevenBlock! Q 4549 21 2 3 96 8 vQ23_104

private theorem pQ23_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 21 2 3 vQ23_104 = vQ23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_96 : Dense.pack (Q.drop 96) 4549 21 2 3 0 = vQ23_96 :=
  Dense.suffix (start := 96) (count := 8) qQ23_104 pQ23_96

private noncomputable def vQ23_88 : Nat :=
  sevenBlock! Q 4549 21 2 3 88 8 vQ23_96

private theorem pQ23_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 21 2 3 vQ23_96 = vQ23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_88 : Dense.pack (Q.drop 88) 4549 21 2 3 0 = vQ23_88 :=
  Dense.suffix (start := 88) (count := 8) qQ23_96 pQ23_88

private noncomputable def vQ23_80 : Nat :=
  sevenBlock! Q 4549 21 2 3 80 8 vQ23_88

private theorem pQ23_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 21 2 3 vQ23_88 = vQ23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_80 : Dense.pack (Q.drop 80) 4549 21 2 3 0 = vQ23_80 :=
  Dense.suffix (start := 80) (count := 8) qQ23_88 pQ23_80

private noncomputable def vQ23_72 : Nat :=
  sevenBlock! Q 4549 21 2 3 72 8 vQ23_80

private theorem pQ23_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 21 2 3 vQ23_80 = vQ23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_72 : Dense.pack (Q.drop 72) 4549 21 2 3 0 = vQ23_72 :=
  Dense.suffix (start := 72) (count := 8) qQ23_80 pQ23_72

private noncomputable def vQ23_64 : Nat :=
  sevenBlock! Q 4549 21 2 3 64 8 vQ23_72

private theorem pQ23_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 21 2 3 vQ23_72 = vQ23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_64 : Dense.pack (Q.drop 64) 4549 21 2 3 0 = vQ23_64 :=
  Dense.suffix (start := 64) (count := 8) qQ23_72 pQ23_64

private noncomputable def vQ23_56 : Nat :=
  sevenBlock! Q 4549 21 2 3 56 8 vQ23_64

private theorem pQ23_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 21 2 3 vQ23_64 = vQ23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_56 : Dense.pack (Q.drop 56) 4549 21 2 3 0 = vQ23_56 :=
  Dense.suffix (start := 56) (count := 8) qQ23_64 pQ23_56

private noncomputable def vQ23_48 : Nat :=
  sevenBlock! Q 4549 21 2 3 48 8 vQ23_56

private theorem pQ23_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 21 2 3 vQ23_56 = vQ23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_48 : Dense.pack (Q.drop 48) 4549 21 2 3 0 = vQ23_48 :=
  Dense.suffix (start := 48) (count := 8) qQ23_56 pQ23_48

private noncomputable def vQ23_40 : Nat :=
  sevenBlock! Q 4549 21 2 3 40 8 vQ23_48

private theorem pQ23_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 21 2 3 vQ23_48 = vQ23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_40 : Dense.pack (Q.drop 40) 4549 21 2 3 0 = vQ23_40 :=
  Dense.suffix (start := 40) (count := 8) qQ23_48 pQ23_40

private noncomputable def vQ23_32 : Nat :=
  sevenBlock! Q 4549 21 2 3 32 8 vQ23_40

private theorem pQ23_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 21 2 3 vQ23_40 = vQ23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_32 : Dense.pack (Q.drop 32) 4549 21 2 3 0 = vQ23_32 :=
  Dense.suffix (start := 32) (count := 8) qQ23_40 pQ23_32

private noncomputable def vQ23_24 : Nat :=
  sevenBlock! Q 4549 21 2 3 24 8 vQ23_32

private theorem pQ23_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 21 2 3 vQ23_32 = vQ23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_24 : Dense.pack (Q.drop 24) 4549 21 2 3 0 = vQ23_24 :=
  Dense.suffix (start := 24) (count := 8) qQ23_32 pQ23_24

private noncomputable def vQ23_16 : Nat :=
  sevenBlock! Q 4549 21 2 3 16 8 vQ23_24

private theorem pQ23_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 21 2 3 vQ23_24 = vQ23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_16 : Dense.pack (Q.drop 16) 4549 21 2 3 0 = vQ23_16 :=
  Dense.suffix (start := 16) (count := 8) qQ23_24 pQ23_16

private noncomputable def vQ23_8 : Nat :=
  sevenBlock! Q 4549 21 2 3 8 8 vQ23_16

private theorem pQ23_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 21 2 3 vQ23_16 = vQ23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_8 : Dense.pack (Q.drop 8) 4549 21 2 3 0 = vQ23_8 :=
  Dense.suffix (start := 8) (count := 8) qQ23_16 pQ23_8

private theorem pQ23_0 : Dense.pack (Q.take 8) 4549 21 2 3 vQ23_8 = vP23_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_0 : Dense.pack Q 4549 21 2 3 0 = vP23_0 :=
  Dense.first (count := 8) qQ23_8 pQ23_0

theorem joinedB23 : Dense.widePack P 4549 21 2 3 0 = Dense.widePack Q 4549 21 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP23_0.trans qQ23_0.symm

private noncomputable def vP24_104 : Nat :=
  sevenBlock! P 4549 11 2 4 104 5 0

private theorem qP24_104 : Dense.pack (P.drop 104) 4549 11 2 4 0 = vP24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP24_96 : Nat :=
  sevenBlock! P 4549 11 2 4 96 8 vP24_104

private theorem pP24_96 :
    Dense.pack ((P.drop 96).take 8) 4549 11 2 4 vP24_104 = vP24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_96 : Dense.pack (P.drop 96) 4549 11 2 4 0 = vP24_96 :=
  Dense.suffix (start := 96) (count := 8) qP24_104 pP24_96

private noncomputable def vP24_88 : Nat :=
  sevenBlock! P 4549 11 2 4 88 8 vP24_96

private theorem pP24_88 :
    Dense.pack ((P.drop 88).take 8) 4549 11 2 4 vP24_96 = vP24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_88 : Dense.pack (P.drop 88) 4549 11 2 4 0 = vP24_88 :=
  Dense.suffix (start := 88) (count := 8) qP24_96 pP24_88

private noncomputable def vP24_80 : Nat :=
  sevenBlock! P 4549 11 2 4 80 8 vP24_88

private theorem pP24_80 :
    Dense.pack ((P.drop 80).take 8) 4549 11 2 4 vP24_88 = vP24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_80 : Dense.pack (P.drop 80) 4549 11 2 4 0 = vP24_80 :=
  Dense.suffix (start := 80) (count := 8) qP24_88 pP24_80

private noncomputable def vP24_72 : Nat :=
  sevenBlock! P 4549 11 2 4 72 8 vP24_80

private theorem pP24_72 :
    Dense.pack ((P.drop 72).take 8) 4549 11 2 4 vP24_80 = vP24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_72 : Dense.pack (P.drop 72) 4549 11 2 4 0 = vP24_72 :=
  Dense.suffix (start := 72) (count := 8) qP24_80 pP24_72

private noncomputable def vP24_64 : Nat :=
  sevenBlock! P 4549 11 2 4 64 8 vP24_72

private theorem pP24_64 :
    Dense.pack ((P.drop 64).take 8) 4549 11 2 4 vP24_72 = vP24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_64 : Dense.pack (P.drop 64) 4549 11 2 4 0 = vP24_64 :=
  Dense.suffix (start := 64) (count := 8) qP24_72 pP24_64

private noncomputable def vP24_56 : Nat :=
  sevenBlock! P 4549 11 2 4 56 8 vP24_64

private theorem pP24_56 :
    Dense.pack ((P.drop 56).take 8) 4549 11 2 4 vP24_64 = vP24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_56 : Dense.pack (P.drop 56) 4549 11 2 4 0 = vP24_56 :=
  Dense.suffix (start := 56) (count := 8) qP24_64 pP24_56

private noncomputable def vP24_48 : Nat :=
  sevenBlock! P 4549 11 2 4 48 8 vP24_56

private theorem pP24_48 :
    Dense.pack ((P.drop 48).take 8) 4549 11 2 4 vP24_56 = vP24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_48 : Dense.pack (P.drop 48) 4549 11 2 4 0 = vP24_48 :=
  Dense.suffix (start := 48) (count := 8) qP24_56 pP24_48

private noncomputable def vP24_40 : Nat :=
  sevenBlock! P 4549 11 2 4 40 8 vP24_48

private theorem pP24_40 :
    Dense.pack ((P.drop 40).take 8) 4549 11 2 4 vP24_48 = vP24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_40 : Dense.pack (P.drop 40) 4549 11 2 4 0 = vP24_40 :=
  Dense.suffix (start := 40) (count := 8) qP24_48 pP24_40

private noncomputable def vP24_32 : Nat :=
  sevenBlock! P 4549 11 2 4 32 8 vP24_40

private theorem pP24_32 :
    Dense.pack ((P.drop 32).take 8) 4549 11 2 4 vP24_40 = vP24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_32 : Dense.pack (P.drop 32) 4549 11 2 4 0 = vP24_32 :=
  Dense.suffix (start := 32) (count := 8) qP24_40 pP24_32

private noncomputable def vP24_24 : Nat :=
  sevenBlock! P 4549 11 2 4 24 8 vP24_32

private theorem pP24_24 :
    Dense.pack ((P.drop 24).take 8) 4549 11 2 4 vP24_32 = vP24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_24 : Dense.pack (P.drop 24) 4549 11 2 4 0 = vP24_24 :=
  Dense.suffix (start := 24) (count := 8) qP24_32 pP24_24

private noncomputable def vP24_16 : Nat :=
  sevenBlock! P 4549 11 2 4 16 8 vP24_24

private theorem pP24_16 :
    Dense.pack ((P.drop 16).take 8) 4549 11 2 4 vP24_24 = vP24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_16 : Dense.pack (P.drop 16) 4549 11 2 4 0 = vP24_16 :=
  Dense.suffix (start := 16) (count := 8) qP24_24 pP24_16

private noncomputable def vP24_8 : Nat :=
  sevenBlock! P 4549 11 2 4 8 8 vP24_16

private theorem pP24_8 :
    Dense.pack ((P.drop 8).take 8) 4549 11 2 4 vP24_16 = vP24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_8 : Dense.pack (P.drop 8) 4549 11 2 4 0 = vP24_8 :=
  Dense.suffix (start := 8) (count := 8) qP24_16 pP24_8

private noncomputable def vP24_0 : Nat :=
  sevenBlock! P 4549 11 2 4 0 8 vP24_8

private theorem pP24_0 : Dense.pack (P.take 8) 4549 11 2 4 vP24_8 = vP24_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_0 : Dense.pack P 4549 11 2 4 0 = vP24_0 :=
  Dense.first (count := 8) qP24_8 pP24_0

private noncomputable def vQ24_104 : Nat :=
  sevenBlock! Q 4549 11 2 4 104 5 0

private theorem qQ24_104 : Dense.pack (Q.drop 104) 4549 11 2 4 0 = vQ24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ24_96 : Nat :=
  sevenBlock! Q 4549 11 2 4 96 8 vQ24_104

private theorem pQ24_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 11 2 4 vQ24_104 = vQ24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_96 : Dense.pack (Q.drop 96) 4549 11 2 4 0 = vQ24_96 :=
  Dense.suffix (start := 96) (count := 8) qQ24_104 pQ24_96

private noncomputable def vQ24_88 : Nat :=
  sevenBlock! Q 4549 11 2 4 88 8 vQ24_96

private theorem pQ24_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 11 2 4 vQ24_96 = vQ24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_88 : Dense.pack (Q.drop 88) 4549 11 2 4 0 = vQ24_88 :=
  Dense.suffix (start := 88) (count := 8) qQ24_96 pQ24_88

private noncomputable def vQ24_80 : Nat :=
  sevenBlock! Q 4549 11 2 4 80 8 vQ24_88

private theorem pQ24_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 11 2 4 vQ24_88 = vQ24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_80 : Dense.pack (Q.drop 80) 4549 11 2 4 0 = vQ24_80 :=
  Dense.suffix (start := 80) (count := 8) qQ24_88 pQ24_80

private noncomputable def vQ24_72 : Nat :=
  sevenBlock! Q 4549 11 2 4 72 8 vQ24_80

private theorem pQ24_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 11 2 4 vQ24_80 = vQ24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_72 : Dense.pack (Q.drop 72) 4549 11 2 4 0 = vQ24_72 :=
  Dense.suffix (start := 72) (count := 8) qQ24_80 pQ24_72

private noncomputable def vQ24_64 : Nat :=
  sevenBlock! Q 4549 11 2 4 64 8 vQ24_72

private theorem pQ24_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 11 2 4 vQ24_72 = vQ24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_64 : Dense.pack (Q.drop 64) 4549 11 2 4 0 = vQ24_64 :=
  Dense.suffix (start := 64) (count := 8) qQ24_72 pQ24_64

private noncomputable def vQ24_56 : Nat :=
  sevenBlock! Q 4549 11 2 4 56 8 vQ24_64

private theorem pQ24_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 11 2 4 vQ24_64 = vQ24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_56 : Dense.pack (Q.drop 56) 4549 11 2 4 0 = vQ24_56 :=
  Dense.suffix (start := 56) (count := 8) qQ24_64 pQ24_56

private noncomputable def vQ24_48 : Nat :=
  sevenBlock! Q 4549 11 2 4 48 8 vQ24_56

private theorem pQ24_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 11 2 4 vQ24_56 = vQ24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_48 : Dense.pack (Q.drop 48) 4549 11 2 4 0 = vQ24_48 :=
  Dense.suffix (start := 48) (count := 8) qQ24_56 pQ24_48

private noncomputable def vQ24_40 : Nat :=
  sevenBlock! Q 4549 11 2 4 40 8 vQ24_48

private theorem pQ24_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 11 2 4 vQ24_48 = vQ24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_40 : Dense.pack (Q.drop 40) 4549 11 2 4 0 = vQ24_40 :=
  Dense.suffix (start := 40) (count := 8) qQ24_48 pQ24_40

private noncomputable def vQ24_32 : Nat :=
  sevenBlock! Q 4549 11 2 4 32 8 vQ24_40

private theorem pQ24_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 11 2 4 vQ24_40 = vQ24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_32 : Dense.pack (Q.drop 32) 4549 11 2 4 0 = vQ24_32 :=
  Dense.suffix (start := 32) (count := 8) qQ24_40 pQ24_32

private noncomputable def vQ24_24 : Nat :=
  sevenBlock! Q 4549 11 2 4 24 8 vQ24_32

private theorem pQ24_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 11 2 4 vQ24_32 = vQ24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_24 : Dense.pack (Q.drop 24) 4549 11 2 4 0 = vQ24_24 :=
  Dense.suffix (start := 24) (count := 8) qQ24_32 pQ24_24

private noncomputable def vQ24_16 : Nat :=
  sevenBlock! Q 4549 11 2 4 16 8 vQ24_24

private theorem pQ24_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 11 2 4 vQ24_24 = vQ24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_16 : Dense.pack (Q.drop 16) 4549 11 2 4 0 = vQ24_16 :=
  Dense.suffix (start := 16) (count := 8) qQ24_24 pQ24_16

private noncomputable def vQ24_8 : Nat :=
  sevenBlock! Q 4549 11 2 4 8 8 vQ24_16

private theorem pQ24_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 11 2 4 vQ24_16 = vQ24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_8 : Dense.pack (Q.drop 8) 4549 11 2 4 0 = vQ24_8 :=
  Dense.suffix (start := 8) (count := 8) qQ24_16 pQ24_8

private theorem pQ24_0 : Dense.pack (Q.take 8) 4549 11 2 4 vQ24_8 = vP24_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_0 : Dense.pack Q 4549 11 2 4 0 = vP24_0 :=
  Dense.first (count := 8) qQ24_8 pQ24_0

theorem joinedB24 : Dense.widePack P 4549 11 2 4 0 = Dense.widePack Q 4549 11 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP24_0.trans qQ24_0.symm

private noncomputable def vP25_104 : Nat :=
  sevenBlock! P 4549 17 2 5 104 5 0

private theorem qP25_104 : Dense.pack (P.drop 104) 4549 17 2 5 0 = vP25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP25_96 : Nat :=
  sevenBlock! P 4549 17 2 5 96 8 vP25_104

private theorem pP25_96 :
    Dense.pack ((P.drop 96).take 8) 4549 17 2 5 vP25_104 = vP25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_96 : Dense.pack (P.drop 96) 4549 17 2 5 0 = vP25_96 :=
  Dense.suffix (start := 96) (count := 8) qP25_104 pP25_96

private noncomputable def vP25_88 : Nat :=
  sevenBlock! P 4549 17 2 5 88 8 vP25_96

private theorem pP25_88 :
    Dense.pack ((P.drop 88).take 8) 4549 17 2 5 vP25_96 = vP25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_88 : Dense.pack (P.drop 88) 4549 17 2 5 0 = vP25_88 :=
  Dense.suffix (start := 88) (count := 8) qP25_96 pP25_88

private noncomputable def vP25_80 : Nat :=
  sevenBlock! P 4549 17 2 5 80 8 vP25_88

private theorem pP25_80 :
    Dense.pack ((P.drop 80).take 8) 4549 17 2 5 vP25_88 = vP25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_80 : Dense.pack (P.drop 80) 4549 17 2 5 0 = vP25_80 :=
  Dense.suffix (start := 80) (count := 8) qP25_88 pP25_80

private noncomputable def vP25_72 : Nat :=
  sevenBlock! P 4549 17 2 5 72 8 vP25_80

private theorem pP25_72 :
    Dense.pack ((P.drop 72).take 8) 4549 17 2 5 vP25_80 = vP25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_72 : Dense.pack (P.drop 72) 4549 17 2 5 0 = vP25_72 :=
  Dense.suffix (start := 72) (count := 8) qP25_80 pP25_72

private noncomputable def vP25_64 : Nat :=
  sevenBlock! P 4549 17 2 5 64 8 vP25_72

private theorem pP25_64 :
    Dense.pack ((P.drop 64).take 8) 4549 17 2 5 vP25_72 = vP25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_64 : Dense.pack (P.drop 64) 4549 17 2 5 0 = vP25_64 :=
  Dense.suffix (start := 64) (count := 8) qP25_72 pP25_64

private noncomputable def vP25_56 : Nat :=
  sevenBlock! P 4549 17 2 5 56 8 vP25_64

private theorem pP25_56 :
    Dense.pack ((P.drop 56).take 8) 4549 17 2 5 vP25_64 = vP25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_56 : Dense.pack (P.drop 56) 4549 17 2 5 0 = vP25_56 :=
  Dense.suffix (start := 56) (count := 8) qP25_64 pP25_56

private noncomputable def vP25_48 : Nat :=
  sevenBlock! P 4549 17 2 5 48 8 vP25_56

private theorem pP25_48 :
    Dense.pack ((P.drop 48).take 8) 4549 17 2 5 vP25_56 = vP25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_48 : Dense.pack (P.drop 48) 4549 17 2 5 0 = vP25_48 :=
  Dense.suffix (start := 48) (count := 8) qP25_56 pP25_48

private noncomputable def vP25_40 : Nat :=
  sevenBlock! P 4549 17 2 5 40 8 vP25_48

private theorem pP25_40 :
    Dense.pack ((P.drop 40).take 8) 4549 17 2 5 vP25_48 = vP25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_40 : Dense.pack (P.drop 40) 4549 17 2 5 0 = vP25_40 :=
  Dense.suffix (start := 40) (count := 8) qP25_48 pP25_40

private noncomputable def vP25_32 : Nat :=
  sevenBlock! P 4549 17 2 5 32 8 vP25_40

private theorem pP25_32 :
    Dense.pack ((P.drop 32).take 8) 4549 17 2 5 vP25_40 = vP25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_32 : Dense.pack (P.drop 32) 4549 17 2 5 0 = vP25_32 :=
  Dense.suffix (start := 32) (count := 8) qP25_40 pP25_32

private noncomputable def vP25_24 : Nat :=
  sevenBlock! P 4549 17 2 5 24 8 vP25_32

private theorem pP25_24 :
    Dense.pack ((P.drop 24).take 8) 4549 17 2 5 vP25_32 = vP25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_24 : Dense.pack (P.drop 24) 4549 17 2 5 0 = vP25_24 :=
  Dense.suffix (start := 24) (count := 8) qP25_32 pP25_24

private noncomputable def vP25_16 : Nat :=
  sevenBlock! P 4549 17 2 5 16 8 vP25_24

private theorem pP25_16 :
    Dense.pack ((P.drop 16).take 8) 4549 17 2 5 vP25_24 = vP25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_16 : Dense.pack (P.drop 16) 4549 17 2 5 0 = vP25_16 :=
  Dense.suffix (start := 16) (count := 8) qP25_24 pP25_16

private noncomputable def vP25_8 : Nat :=
  sevenBlock! P 4549 17 2 5 8 8 vP25_16

private theorem pP25_8 :
    Dense.pack ((P.drop 8).take 8) 4549 17 2 5 vP25_16 = vP25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_8 : Dense.pack (P.drop 8) 4549 17 2 5 0 = vP25_8 :=
  Dense.suffix (start := 8) (count := 8) qP25_16 pP25_8

private noncomputable def vP25_0 : Nat :=
  sevenBlock! P 4549 17 2 5 0 8 vP25_8

private theorem pP25_0 : Dense.pack (P.take 8) 4549 17 2 5 vP25_8 = vP25_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_0 : Dense.pack P 4549 17 2 5 0 = vP25_0 :=
  Dense.first (count := 8) qP25_8 pP25_0

private noncomputable def vQ25_104 : Nat :=
  sevenBlock! Q 4549 17 2 5 104 5 0

private theorem qQ25_104 : Dense.pack (Q.drop 104) 4549 17 2 5 0 = vQ25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ25_96 : Nat :=
  sevenBlock! Q 4549 17 2 5 96 8 vQ25_104

private theorem pQ25_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 17 2 5 vQ25_104 = vQ25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_96 : Dense.pack (Q.drop 96) 4549 17 2 5 0 = vQ25_96 :=
  Dense.suffix (start := 96) (count := 8) qQ25_104 pQ25_96

private noncomputable def vQ25_88 : Nat :=
  sevenBlock! Q 4549 17 2 5 88 8 vQ25_96

private theorem pQ25_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 17 2 5 vQ25_96 = vQ25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_88 : Dense.pack (Q.drop 88) 4549 17 2 5 0 = vQ25_88 :=
  Dense.suffix (start := 88) (count := 8) qQ25_96 pQ25_88

private noncomputable def vQ25_80 : Nat :=
  sevenBlock! Q 4549 17 2 5 80 8 vQ25_88

private theorem pQ25_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 17 2 5 vQ25_88 = vQ25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_80 : Dense.pack (Q.drop 80) 4549 17 2 5 0 = vQ25_80 :=
  Dense.suffix (start := 80) (count := 8) qQ25_88 pQ25_80

private noncomputable def vQ25_72 : Nat :=
  sevenBlock! Q 4549 17 2 5 72 8 vQ25_80

private theorem pQ25_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 17 2 5 vQ25_80 = vQ25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_72 : Dense.pack (Q.drop 72) 4549 17 2 5 0 = vQ25_72 :=
  Dense.suffix (start := 72) (count := 8) qQ25_80 pQ25_72

private noncomputable def vQ25_64 : Nat :=
  sevenBlock! Q 4549 17 2 5 64 8 vQ25_72

private theorem pQ25_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 17 2 5 vQ25_72 = vQ25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_64 : Dense.pack (Q.drop 64) 4549 17 2 5 0 = vQ25_64 :=
  Dense.suffix (start := 64) (count := 8) qQ25_72 pQ25_64

private noncomputable def vQ25_56 : Nat :=
  sevenBlock! Q 4549 17 2 5 56 8 vQ25_64

private theorem pQ25_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 17 2 5 vQ25_64 = vQ25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_56 : Dense.pack (Q.drop 56) 4549 17 2 5 0 = vQ25_56 :=
  Dense.suffix (start := 56) (count := 8) qQ25_64 pQ25_56

private noncomputable def vQ25_48 : Nat :=
  sevenBlock! Q 4549 17 2 5 48 8 vQ25_56

private theorem pQ25_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 17 2 5 vQ25_56 = vQ25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_48 : Dense.pack (Q.drop 48) 4549 17 2 5 0 = vQ25_48 :=
  Dense.suffix (start := 48) (count := 8) qQ25_56 pQ25_48

private noncomputable def vQ25_40 : Nat :=
  sevenBlock! Q 4549 17 2 5 40 8 vQ25_48

private theorem pQ25_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 17 2 5 vQ25_48 = vQ25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_40 : Dense.pack (Q.drop 40) 4549 17 2 5 0 = vQ25_40 :=
  Dense.suffix (start := 40) (count := 8) qQ25_48 pQ25_40

private noncomputable def vQ25_32 : Nat :=
  sevenBlock! Q 4549 17 2 5 32 8 vQ25_40

private theorem pQ25_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 17 2 5 vQ25_40 = vQ25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_32 : Dense.pack (Q.drop 32) 4549 17 2 5 0 = vQ25_32 :=
  Dense.suffix (start := 32) (count := 8) qQ25_40 pQ25_32

private noncomputable def vQ25_24 : Nat :=
  sevenBlock! Q 4549 17 2 5 24 8 vQ25_32

private theorem pQ25_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 17 2 5 vQ25_32 = vQ25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_24 : Dense.pack (Q.drop 24) 4549 17 2 5 0 = vQ25_24 :=
  Dense.suffix (start := 24) (count := 8) qQ25_32 pQ25_24

private noncomputable def vQ25_16 : Nat :=
  sevenBlock! Q 4549 17 2 5 16 8 vQ25_24

private theorem pQ25_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 17 2 5 vQ25_24 = vQ25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_16 : Dense.pack (Q.drop 16) 4549 17 2 5 0 = vQ25_16 :=
  Dense.suffix (start := 16) (count := 8) qQ25_24 pQ25_16

private noncomputable def vQ25_8 : Nat :=
  sevenBlock! Q 4549 17 2 5 8 8 vQ25_16

private theorem pQ25_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 17 2 5 vQ25_16 = vQ25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_8 : Dense.pack (Q.drop 8) 4549 17 2 5 0 = vQ25_8 :=
  Dense.suffix (start := 8) (count := 8) qQ25_16 pQ25_8

private theorem pQ25_0 : Dense.pack (Q.take 8) 4549 17 2 5 vQ25_8 = vP25_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_0 : Dense.pack Q 4549 17 2 5 0 = vP25_0 :=
  Dense.first (count := 8) qQ25_8 pQ25_0

theorem joinedB25 : Dense.widePack P 4549 17 2 5 0 = Dense.widePack Q 4549 17 2 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP25_0.trans qQ25_0.symm

end Erdos699.Peaks.Eight.Flip1206.Poly
