module

public import Erdos699.EightEarlyFlip1206PolyBData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 6
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip1206.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP61_104 : Nat :=
  sevenBlock! P 4549 7 6 1 104 5 0

private theorem qP61_104 : Dense.pack (P.drop 104) 4549 7 6 1 0 = vP61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP61_96 : Nat :=
  sevenBlock! P 4549 7 6 1 96 8 vP61_104

private theorem pP61_96 :
    Dense.pack ((P.drop 96).take 8) 4549 7 6 1 vP61_104 = vP61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_96 : Dense.pack (P.drop 96) 4549 7 6 1 0 = vP61_96 :=
  Dense.suffix (start := 96) (count := 8) qP61_104 pP61_96

private noncomputable def vP61_88 : Nat :=
  sevenBlock! P 4549 7 6 1 88 8 vP61_96

private theorem pP61_88 :
    Dense.pack ((P.drop 88).take 8) 4549 7 6 1 vP61_96 = vP61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_88 : Dense.pack (P.drop 88) 4549 7 6 1 0 = vP61_88 :=
  Dense.suffix (start := 88) (count := 8) qP61_96 pP61_88

private noncomputable def vP61_80 : Nat :=
  sevenBlock! P 4549 7 6 1 80 8 vP61_88

private theorem pP61_80 :
    Dense.pack ((P.drop 80).take 8) 4549 7 6 1 vP61_88 = vP61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_80 : Dense.pack (P.drop 80) 4549 7 6 1 0 = vP61_80 :=
  Dense.suffix (start := 80) (count := 8) qP61_88 pP61_80

private noncomputable def vP61_72 : Nat :=
  sevenBlock! P 4549 7 6 1 72 8 vP61_80

private theorem pP61_72 :
    Dense.pack ((P.drop 72).take 8) 4549 7 6 1 vP61_80 = vP61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_72 : Dense.pack (P.drop 72) 4549 7 6 1 0 = vP61_72 :=
  Dense.suffix (start := 72) (count := 8) qP61_80 pP61_72

private noncomputable def vP61_64 : Nat :=
  sevenBlock! P 4549 7 6 1 64 8 vP61_72

private theorem pP61_64 :
    Dense.pack ((P.drop 64).take 8) 4549 7 6 1 vP61_72 = vP61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_64 : Dense.pack (P.drop 64) 4549 7 6 1 0 = vP61_64 :=
  Dense.suffix (start := 64) (count := 8) qP61_72 pP61_64

private noncomputable def vP61_56 : Nat :=
  sevenBlock! P 4549 7 6 1 56 8 vP61_64

private theorem pP61_56 :
    Dense.pack ((P.drop 56).take 8) 4549 7 6 1 vP61_64 = vP61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_56 : Dense.pack (P.drop 56) 4549 7 6 1 0 = vP61_56 :=
  Dense.suffix (start := 56) (count := 8) qP61_64 pP61_56

private noncomputable def vP61_48 : Nat :=
  sevenBlock! P 4549 7 6 1 48 8 vP61_56

private theorem pP61_48 :
    Dense.pack ((P.drop 48).take 8) 4549 7 6 1 vP61_56 = vP61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_48 : Dense.pack (P.drop 48) 4549 7 6 1 0 = vP61_48 :=
  Dense.suffix (start := 48) (count := 8) qP61_56 pP61_48

private noncomputable def vP61_40 : Nat :=
  sevenBlock! P 4549 7 6 1 40 8 vP61_48

private theorem pP61_40 :
    Dense.pack ((P.drop 40).take 8) 4549 7 6 1 vP61_48 = vP61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_40 : Dense.pack (P.drop 40) 4549 7 6 1 0 = vP61_40 :=
  Dense.suffix (start := 40) (count := 8) qP61_48 pP61_40

private noncomputable def vP61_32 : Nat :=
  sevenBlock! P 4549 7 6 1 32 8 vP61_40

private theorem pP61_32 :
    Dense.pack ((P.drop 32).take 8) 4549 7 6 1 vP61_40 = vP61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_32 : Dense.pack (P.drop 32) 4549 7 6 1 0 = vP61_32 :=
  Dense.suffix (start := 32) (count := 8) qP61_40 pP61_32

private noncomputable def vP61_24 : Nat :=
  sevenBlock! P 4549 7 6 1 24 8 vP61_32

private theorem pP61_24 :
    Dense.pack ((P.drop 24).take 8) 4549 7 6 1 vP61_32 = vP61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_24 : Dense.pack (P.drop 24) 4549 7 6 1 0 = vP61_24 :=
  Dense.suffix (start := 24) (count := 8) qP61_32 pP61_24

private noncomputable def vP61_16 : Nat :=
  sevenBlock! P 4549 7 6 1 16 8 vP61_24

private theorem pP61_16 :
    Dense.pack ((P.drop 16).take 8) 4549 7 6 1 vP61_24 = vP61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_16 : Dense.pack (P.drop 16) 4549 7 6 1 0 = vP61_16 :=
  Dense.suffix (start := 16) (count := 8) qP61_24 pP61_16

private noncomputable def vP61_8 : Nat :=
  sevenBlock! P 4549 7 6 1 8 8 vP61_16

private theorem pP61_8 :
    Dense.pack ((P.drop 8).take 8) 4549 7 6 1 vP61_16 = vP61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_8 : Dense.pack (P.drop 8) 4549 7 6 1 0 = vP61_8 :=
  Dense.suffix (start := 8) (count := 8) qP61_16 pP61_8

private noncomputable def vP61_0 : Nat :=
  sevenBlock! P 4549 7 6 1 0 8 vP61_8

private theorem pP61_0 : Dense.pack (P.take 8) 4549 7 6 1 vP61_8 = vP61_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_0 : Dense.pack P 4549 7 6 1 0 = vP61_0 :=
  Dense.first (count := 8) qP61_8 pP61_0

private noncomputable def vQ61_104 : Nat :=
  sevenBlock! Q 4549 7 6 1 104 5 0

private theorem qQ61_104 : Dense.pack (Q.drop 104) 4549 7 6 1 0 = vQ61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ61_96 : Nat :=
  sevenBlock! Q 4549 7 6 1 96 8 vQ61_104

private theorem pQ61_96 :
    Dense.pack ((Q.drop 96).take 8) 4549 7 6 1 vQ61_104 = vQ61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_96 : Dense.pack (Q.drop 96) 4549 7 6 1 0 = vQ61_96 :=
  Dense.suffix (start := 96) (count := 8) qQ61_104 pQ61_96

private noncomputable def vQ61_88 : Nat :=
  sevenBlock! Q 4549 7 6 1 88 8 vQ61_96

private theorem pQ61_88 :
    Dense.pack ((Q.drop 88).take 8) 4549 7 6 1 vQ61_96 = vQ61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_88 : Dense.pack (Q.drop 88) 4549 7 6 1 0 = vQ61_88 :=
  Dense.suffix (start := 88) (count := 8) qQ61_96 pQ61_88

private noncomputable def vQ61_80 : Nat :=
  sevenBlock! Q 4549 7 6 1 80 8 vQ61_88

private theorem pQ61_80 :
    Dense.pack ((Q.drop 80).take 8) 4549 7 6 1 vQ61_88 = vQ61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_80 : Dense.pack (Q.drop 80) 4549 7 6 1 0 = vQ61_80 :=
  Dense.suffix (start := 80) (count := 8) qQ61_88 pQ61_80

private noncomputable def vQ61_72 : Nat :=
  sevenBlock! Q 4549 7 6 1 72 8 vQ61_80

private theorem pQ61_72 :
    Dense.pack ((Q.drop 72).take 8) 4549 7 6 1 vQ61_80 = vQ61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_72 : Dense.pack (Q.drop 72) 4549 7 6 1 0 = vQ61_72 :=
  Dense.suffix (start := 72) (count := 8) qQ61_80 pQ61_72

private noncomputable def vQ61_64 : Nat :=
  sevenBlock! Q 4549 7 6 1 64 8 vQ61_72

private theorem pQ61_64 :
    Dense.pack ((Q.drop 64).take 8) 4549 7 6 1 vQ61_72 = vQ61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_64 : Dense.pack (Q.drop 64) 4549 7 6 1 0 = vQ61_64 :=
  Dense.suffix (start := 64) (count := 8) qQ61_72 pQ61_64

private noncomputable def vQ61_56 : Nat :=
  sevenBlock! Q 4549 7 6 1 56 8 vQ61_64

private theorem pQ61_56 :
    Dense.pack ((Q.drop 56).take 8) 4549 7 6 1 vQ61_64 = vQ61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_56 : Dense.pack (Q.drop 56) 4549 7 6 1 0 = vQ61_56 :=
  Dense.suffix (start := 56) (count := 8) qQ61_64 pQ61_56

private noncomputable def vQ61_48 : Nat :=
  sevenBlock! Q 4549 7 6 1 48 8 vQ61_56

private theorem pQ61_48 :
    Dense.pack ((Q.drop 48).take 8) 4549 7 6 1 vQ61_56 = vQ61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_48 : Dense.pack (Q.drop 48) 4549 7 6 1 0 = vQ61_48 :=
  Dense.suffix (start := 48) (count := 8) qQ61_56 pQ61_48

private noncomputable def vQ61_40 : Nat :=
  sevenBlock! Q 4549 7 6 1 40 8 vQ61_48

private theorem pQ61_40 :
    Dense.pack ((Q.drop 40).take 8) 4549 7 6 1 vQ61_48 = vQ61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_40 : Dense.pack (Q.drop 40) 4549 7 6 1 0 = vQ61_40 :=
  Dense.suffix (start := 40) (count := 8) qQ61_48 pQ61_40

private noncomputable def vQ61_32 : Nat :=
  sevenBlock! Q 4549 7 6 1 32 8 vQ61_40

private theorem pQ61_32 :
    Dense.pack ((Q.drop 32).take 8) 4549 7 6 1 vQ61_40 = vQ61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_32 : Dense.pack (Q.drop 32) 4549 7 6 1 0 = vQ61_32 :=
  Dense.suffix (start := 32) (count := 8) qQ61_40 pQ61_32

private noncomputable def vQ61_24 : Nat :=
  sevenBlock! Q 4549 7 6 1 24 8 vQ61_32

private theorem pQ61_24 :
    Dense.pack ((Q.drop 24).take 8) 4549 7 6 1 vQ61_32 = vQ61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_24 : Dense.pack (Q.drop 24) 4549 7 6 1 0 = vQ61_24 :=
  Dense.suffix (start := 24) (count := 8) qQ61_32 pQ61_24

private noncomputable def vQ61_16 : Nat :=
  sevenBlock! Q 4549 7 6 1 16 8 vQ61_24

private theorem pQ61_16 :
    Dense.pack ((Q.drop 16).take 8) 4549 7 6 1 vQ61_24 = vQ61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_16 : Dense.pack (Q.drop 16) 4549 7 6 1 0 = vQ61_16 :=
  Dense.suffix (start := 16) (count := 8) qQ61_24 pQ61_16

private noncomputable def vQ61_8 : Nat :=
  sevenBlock! Q 4549 7 6 1 8 8 vQ61_16

private theorem pQ61_8 :
    Dense.pack ((Q.drop 8).take 8) 4549 7 6 1 vQ61_16 = vQ61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_8 : Dense.pack (Q.drop 8) 4549 7 6 1 0 = vQ61_8 :=
  Dense.suffix (start := 8) (count := 8) qQ61_16 pQ61_8

private theorem pQ61_0 : Dense.pack (Q.take 8) 4549 7 6 1 vQ61_8 = vP61_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_0 : Dense.pack Q 4549 7 6 1 0 = vP61_0 :=
  Dense.first (count := 8) qQ61_8 pQ61_0

theorem joinedB61 : Dense.widePack P 4549 7 6 1 0 = Dense.widePack Q 4549 7 6 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP61_0.trans qQ61_0.symm

end Erdos699.Peaks.Eight.Flip1206.Poly
