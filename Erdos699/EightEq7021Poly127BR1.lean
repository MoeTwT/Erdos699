module

public import Erdos699.EightEq7021Poly127BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021.P127
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check10 : Dense.widePack P 2733 7 1 0 0 = Dense.widePack Q 2733 7 1 0 0 := by
  decide +kernel

private noncomputable def vP11_120 : Nat :=
  sevenBlock! P 2733 22 1 1 120 8 0

private theorem qP11_120 : Dense.pack (P.drop 120) 2733 22 1 1 0 = vP11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP11_112 : Nat :=
  sevenBlock! P 2733 22 1 1 112 8 vP11_120

private theorem pP11_112 :
    Dense.pack ((P.drop 112).take 8) 2733 22 1 1 vP11_120 = vP11_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_112 : Dense.pack (P.drop 112) 2733 22 1 1 0 = vP11_112 :=
  Dense.suffix (start := 112) (count := 8) qP11_120 pP11_112

private noncomputable def vP11_104 : Nat :=
  sevenBlock! P 2733 22 1 1 104 8 vP11_112

private theorem pP11_104 :
    Dense.pack ((P.drop 104).take 8) 2733 22 1 1 vP11_112 = vP11_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_104 : Dense.pack (P.drop 104) 2733 22 1 1 0 = vP11_104 :=
  Dense.suffix (start := 104) (count := 8) qP11_112 pP11_104

private noncomputable def vP11_96 : Nat :=
  sevenBlock! P 2733 22 1 1 96 8 vP11_104

private theorem pP11_96 :
    Dense.pack ((P.drop 96).take 8) 2733 22 1 1 vP11_104 = vP11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_96 : Dense.pack (P.drop 96) 2733 22 1 1 0 = vP11_96 :=
  Dense.suffix (start := 96) (count := 8) qP11_104 pP11_96

private noncomputable def vP11_88 : Nat :=
  sevenBlock! P 2733 22 1 1 88 8 vP11_96

private theorem pP11_88 :
    Dense.pack ((P.drop 88).take 8) 2733 22 1 1 vP11_96 = vP11_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_88 : Dense.pack (P.drop 88) 2733 22 1 1 0 = vP11_88 :=
  Dense.suffix (start := 88) (count := 8) qP11_96 pP11_88

private noncomputable def vP11_80 : Nat :=
  sevenBlock! P 2733 22 1 1 80 8 vP11_88

private theorem pP11_80 :
    Dense.pack ((P.drop 80).take 8) 2733 22 1 1 vP11_88 = vP11_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_80 : Dense.pack (P.drop 80) 2733 22 1 1 0 = vP11_80 :=
  Dense.suffix (start := 80) (count := 8) qP11_88 pP11_80

private noncomputable def vP11_72 : Nat :=
  sevenBlock! P 2733 22 1 1 72 8 vP11_80

private theorem pP11_72 :
    Dense.pack ((P.drop 72).take 8) 2733 22 1 1 vP11_80 = vP11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_72 : Dense.pack (P.drop 72) 2733 22 1 1 0 = vP11_72 :=
  Dense.suffix (start := 72) (count := 8) qP11_80 pP11_72

private noncomputable def vP11_64 : Nat :=
  sevenBlock! P 2733 22 1 1 64 8 vP11_72

private theorem pP11_64 :
    Dense.pack ((P.drop 64).take 8) 2733 22 1 1 vP11_72 = vP11_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_64 : Dense.pack (P.drop 64) 2733 22 1 1 0 = vP11_64 :=
  Dense.suffix (start := 64) (count := 8) qP11_72 pP11_64

private noncomputable def vP11_56 : Nat :=
  sevenBlock! P 2733 22 1 1 56 8 vP11_64

private theorem pP11_56 :
    Dense.pack ((P.drop 56).take 8) 2733 22 1 1 vP11_64 = vP11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_56 : Dense.pack (P.drop 56) 2733 22 1 1 0 = vP11_56 :=
  Dense.suffix (start := 56) (count := 8) qP11_64 pP11_56

private noncomputable def vP11_48 : Nat :=
  sevenBlock! P 2733 22 1 1 48 8 vP11_56

private theorem pP11_48 :
    Dense.pack ((P.drop 48).take 8) 2733 22 1 1 vP11_56 = vP11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_48 : Dense.pack (P.drop 48) 2733 22 1 1 0 = vP11_48 :=
  Dense.suffix (start := 48) (count := 8) qP11_56 pP11_48

private noncomputable def vP11_40 : Nat :=
  sevenBlock! P 2733 22 1 1 40 8 vP11_48

private theorem pP11_40 :
    Dense.pack ((P.drop 40).take 8) 2733 22 1 1 vP11_48 = vP11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_40 : Dense.pack (P.drop 40) 2733 22 1 1 0 = vP11_40 :=
  Dense.suffix (start := 40) (count := 8) qP11_48 pP11_40

private noncomputable def vP11_32 : Nat :=
  sevenBlock! P 2733 22 1 1 32 8 vP11_40

private theorem pP11_32 :
    Dense.pack ((P.drop 32).take 8) 2733 22 1 1 vP11_40 = vP11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_32 : Dense.pack (P.drop 32) 2733 22 1 1 0 = vP11_32 :=
  Dense.suffix (start := 32) (count := 8) qP11_40 pP11_32

private noncomputable def vP11_24 : Nat :=
  sevenBlock! P 2733 22 1 1 24 8 vP11_32

private theorem pP11_24 :
    Dense.pack ((P.drop 24).take 8) 2733 22 1 1 vP11_32 = vP11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_24 : Dense.pack (P.drop 24) 2733 22 1 1 0 = vP11_24 :=
  Dense.suffix (start := 24) (count := 8) qP11_32 pP11_24

private noncomputable def vP11_16 : Nat :=
  sevenBlock! P 2733 22 1 1 16 8 vP11_24

private theorem pP11_16 :
    Dense.pack ((P.drop 16).take 8) 2733 22 1 1 vP11_24 = vP11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_16 : Dense.pack (P.drop 16) 2733 22 1 1 0 = vP11_16 :=
  Dense.suffix (start := 16) (count := 8) qP11_24 pP11_16

private noncomputable def vP11_8 : Nat :=
  sevenBlock! P 2733 22 1 1 8 8 vP11_16

private theorem pP11_8 :
    Dense.pack ((P.drop 8).take 8) 2733 22 1 1 vP11_16 = vP11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_8 : Dense.pack (P.drop 8) 2733 22 1 1 0 = vP11_8 :=
  Dense.suffix (start := 8) (count := 8) qP11_16 pP11_8

private noncomputable def result11 : Nat :=
  sevenBlock! P 2733 22 1 1 0 8 vP11_8

private theorem pP11_0 :
    Dense.pack (P.take 8) 2733 22 1 1 vP11_8 = result11 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_0 : Dense.pack P 2733 22 1 1 0 = result11 :=
  Dense.first (count := 8) qP11_8 pP11_0

private noncomputable def vQ11_120 : Nat :=
  sevenBlock! Q 2733 22 1 1 120 8 0

private theorem qQ11_120 : Dense.pack (Q.drop 120) 2733 22 1 1 0 = vQ11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ11_112 : Nat :=
  sevenBlock! Q 2733 22 1 1 112 8 vQ11_120

private theorem pQ11_112 :
    Dense.pack ((Q.drop 112).take 8) 2733 22 1 1 vQ11_120 = vQ11_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_112 : Dense.pack (Q.drop 112) 2733 22 1 1 0 = vQ11_112 :=
  Dense.suffix (start := 112) (count := 8) qQ11_120 pQ11_112

private noncomputable def vQ11_104 : Nat :=
  sevenBlock! Q 2733 22 1 1 104 8 vQ11_112

private theorem pQ11_104 :
    Dense.pack ((Q.drop 104).take 8) 2733 22 1 1 vQ11_112 = vQ11_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_104 : Dense.pack (Q.drop 104) 2733 22 1 1 0 = vQ11_104 :=
  Dense.suffix (start := 104) (count := 8) qQ11_112 pQ11_104

private noncomputable def vQ11_96 : Nat :=
  sevenBlock! Q 2733 22 1 1 96 8 vQ11_104

private theorem pQ11_96 :
    Dense.pack ((Q.drop 96).take 8) 2733 22 1 1 vQ11_104 = vQ11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_96 : Dense.pack (Q.drop 96) 2733 22 1 1 0 = vQ11_96 :=
  Dense.suffix (start := 96) (count := 8) qQ11_104 pQ11_96

private noncomputable def vQ11_88 : Nat :=
  sevenBlock! Q 2733 22 1 1 88 8 vQ11_96

private theorem pQ11_88 :
    Dense.pack ((Q.drop 88).take 8) 2733 22 1 1 vQ11_96 = vQ11_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_88 : Dense.pack (Q.drop 88) 2733 22 1 1 0 = vQ11_88 :=
  Dense.suffix (start := 88) (count := 8) qQ11_96 pQ11_88

private noncomputable def vQ11_80 : Nat :=
  sevenBlock! Q 2733 22 1 1 80 8 vQ11_88

private theorem pQ11_80 :
    Dense.pack ((Q.drop 80).take 8) 2733 22 1 1 vQ11_88 = vQ11_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_80 : Dense.pack (Q.drop 80) 2733 22 1 1 0 = vQ11_80 :=
  Dense.suffix (start := 80) (count := 8) qQ11_88 pQ11_80

private noncomputable def vQ11_72 : Nat :=
  sevenBlock! Q 2733 22 1 1 72 8 vQ11_80

private theorem pQ11_72 :
    Dense.pack ((Q.drop 72).take 8) 2733 22 1 1 vQ11_80 = vQ11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_72 : Dense.pack (Q.drop 72) 2733 22 1 1 0 = vQ11_72 :=
  Dense.suffix (start := 72) (count := 8) qQ11_80 pQ11_72

private noncomputable def vQ11_64 : Nat :=
  sevenBlock! Q 2733 22 1 1 64 8 vQ11_72

private theorem pQ11_64 :
    Dense.pack ((Q.drop 64).take 8) 2733 22 1 1 vQ11_72 = vQ11_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_64 : Dense.pack (Q.drop 64) 2733 22 1 1 0 = vQ11_64 :=
  Dense.suffix (start := 64) (count := 8) qQ11_72 pQ11_64

private noncomputable def vQ11_56 : Nat :=
  sevenBlock! Q 2733 22 1 1 56 8 vQ11_64

private theorem pQ11_56 :
    Dense.pack ((Q.drop 56).take 8) 2733 22 1 1 vQ11_64 = vQ11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_56 : Dense.pack (Q.drop 56) 2733 22 1 1 0 = vQ11_56 :=
  Dense.suffix (start := 56) (count := 8) qQ11_64 pQ11_56

private noncomputable def vQ11_48 : Nat :=
  sevenBlock! Q 2733 22 1 1 48 8 vQ11_56

private theorem pQ11_48 :
    Dense.pack ((Q.drop 48).take 8) 2733 22 1 1 vQ11_56 = vQ11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_48 : Dense.pack (Q.drop 48) 2733 22 1 1 0 = vQ11_48 :=
  Dense.suffix (start := 48) (count := 8) qQ11_56 pQ11_48

private noncomputable def vQ11_40 : Nat :=
  sevenBlock! Q 2733 22 1 1 40 8 vQ11_48

private theorem pQ11_40 :
    Dense.pack ((Q.drop 40).take 8) 2733 22 1 1 vQ11_48 = vQ11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_40 : Dense.pack (Q.drop 40) 2733 22 1 1 0 = vQ11_40 :=
  Dense.suffix (start := 40) (count := 8) qQ11_48 pQ11_40

private noncomputable def vQ11_32 : Nat :=
  sevenBlock! Q 2733 22 1 1 32 8 vQ11_40

private theorem pQ11_32 :
    Dense.pack ((Q.drop 32).take 8) 2733 22 1 1 vQ11_40 = vQ11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_32 : Dense.pack (Q.drop 32) 2733 22 1 1 0 = vQ11_32 :=
  Dense.suffix (start := 32) (count := 8) qQ11_40 pQ11_32

private noncomputable def vQ11_24 : Nat :=
  sevenBlock! Q 2733 22 1 1 24 8 vQ11_32

private theorem pQ11_24 :
    Dense.pack ((Q.drop 24).take 8) 2733 22 1 1 vQ11_32 = vQ11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_24 : Dense.pack (Q.drop 24) 2733 22 1 1 0 = vQ11_24 :=
  Dense.suffix (start := 24) (count := 8) qQ11_32 pQ11_24

private noncomputable def vQ11_16 : Nat :=
  sevenBlock! Q 2733 22 1 1 16 8 vQ11_24

private theorem pQ11_16 :
    Dense.pack ((Q.drop 16).take 8) 2733 22 1 1 vQ11_24 = vQ11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_16 : Dense.pack (Q.drop 16) 2733 22 1 1 0 = vQ11_16 :=
  Dense.suffix (start := 16) (count := 8) qQ11_24 pQ11_16

private noncomputable def vQ11_8 : Nat :=
  sevenBlock! Q 2733 22 1 1 8 8 vQ11_16

private theorem pQ11_8 :
    Dense.pack ((Q.drop 8).take 8) 2733 22 1 1 vQ11_16 = vQ11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_8 : Dense.pack (Q.drop 8) 2733 22 1 1 0 = vQ11_8 :=
  Dense.suffix (start := 8) (count := 8) qQ11_16 pQ11_8

private theorem pQ11_0 :
    Dense.pack (Q.take 8) 2733 22 1 1 vQ11_8 = result11 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_0 : Dense.pack Q 2733 22 1 1 0 = result11 :=
  Dense.first (count := 8) qQ11_8 pQ11_0

private theorem check11 : Dense.widePack P 2733 22 1 1 0 = Dense.widePack Q 2733 22 1 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP11_0,qQ11_0]

private noncomputable def vP12_120 : Nat :=
  sevenBlock! P 2733 29 1 2 120 8 0

private theorem qP12_120 : Dense.pack (P.drop 120) 2733 29 1 2 0 = vP12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP12_112 : Nat :=
  sevenBlock! P 2733 29 1 2 112 8 vP12_120

private theorem pP12_112 :
    Dense.pack ((P.drop 112).take 8) 2733 29 1 2 vP12_120 = vP12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_112 : Dense.pack (P.drop 112) 2733 29 1 2 0 = vP12_112 :=
  Dense.suffix (start := 112) (count := 8) qP12_120 pP12_112

private noncomputable def vP12_104 : Nat :=
  sevenBlock! P 2733 29 1 2 104 8 vP12_112

private theorem pP12_104 :
    Dense.pack ((P.drop 104).take 8) 2733 29 1 2 vP12_112 = vP12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_104 : Dense.pack (P.drop 104) 2733 29 1 2 0 = vP12_104 :=
  Dense.suffix (start := 104) (count := 8) qP12_112 pP12_104

private noncomputable def vP12_96 : Nat :=
  sevenBlock! P 2733 29 1 2 96 8 vP12_104

private theorem pP12_96 :
    Dense.pack ((P.drop 96).take 8) 2733 29 1 2 vP12_104 = vP12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_96 : Dense.pack (P.drop 96) 2733 29 1 2 0 = vP12_96 :=
  Dense.suffix (start := 96) (count := 8) qP12_104 pP12_96

private noncomputable def vP12_88 : Nat :=
  sevenBlock! P 2733 29 1 2 88 8 vP12_96

private theorem pP12_88 :
    Dense.pack ((P.drop 88).take 8) 2733 29 1 2 vP12_96 = vP12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_88 : Dense.pack (P.drop 88) 2733 29 1 2 0 = vP12_88 :=
  Dense.suffix (start := 88) (count := 8) qP12_96 pP12_88

private noncomputable def vP12_80 : Nat :=
  sevenBlock! P 2733 29 1 2 80 8 vP12_88

private theorem pP12_80 :
    Dense.pack ((P.drop 80).take 8) 2733 29 1 2 vP12_88 = vP12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_80 : Dense.pack (P.drop 80) 2733 29 1 2 0 = vP12_80 :=
  Dense.suffix (start := 80) (count := 8) qP12_88 pP12_80

private noncomputable def vP12_72 : Nat :=
  sevenBlock! P 2733 29 1 2 72 8 vP12_80

private theorem pP12_72 :
    Dense.pack ((P.drop 72).take 8) 2733 29 1 2 vP12_80 = vP12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_72 : Dense.pack (P.drop 72) 2733 29 1 2 0 = vP12_72 :=
  Dense.suffix (start := 72) (count := 8) qP12_80 pP12_72

private noncomputable def vP12_64 : Nat :=
  sevenBlock! P 2733 29 1 2 64 8 vP12_72

private theorem pP12_64 :
    Dense.pack ((P.drop 64).take 8) 2733 29 1 2 vP12_72 = vP12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_64 : Dense.pack (P.drop 64) 2733 29 1 2 0 = vP12_64 :=
  Dense.suffix (start := 64) (count := 8) qP12_72 pP12_64

private noncomputable def vP12_56 : Nat :=
  sevenBlock! P 2733 29 1 2 56 8 vP12_64

private theorem pP12_56 :
    Dense.pack ((P.drop 56).take 8) 2733 29 1 2 vP12_64 = vP12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_56 : Dense.pack (P.drop 56) 2733 29 1 2 0 = vP12_56 :=
  Dense.suffix (start := 56) (count := 8) qP12_64 pP12_56

private noncomputable def vP12_48 : Nat :=
  sevenBlock! P 2733 29 1 2 48 8 vP12_56

private theorem pP12_48 :
    Dense.pack ((P.drop 48).take 8) 2733 29 1 2 vP12_56 = vP12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_48 : Dense.pack (P.drop 48) 2733 29 1 2 0 = vP12_48 :=
  Dense.suffix (start := 48) (count := 8) qP12_56 pP12_48

private noncomputable def vP12_40 : Nat :=
  sevenBlock! P 2733 29 1 2 40 8 vP12_48

private theorem pP12_40 :
    Dense.pack ((P.drop 40).take 8) 2733 29 1 2 vP12_48 = vP12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_40 : Dense.pack (P.drop 40) 2733 29 1 2 0 = vP12_40 :=
  Dense.suffix (start := 40) (count := 8) qP12_48 pP12_40

private noncomputable def vP12_32 : Nat :=
  sevenBlock! P 2733 29 1 2 32 8 vP12_40

private theorem pP12_32 :
    Dense.pack ((P.drop 32).take 8) 2733 29 1 2 vP12_40 = vP12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_32 : Dense.pack (P.drop 32) 2733 29 1 2 0 = vP12_32 :=
  Dense.suffix (start := 32) (count := 8) qP12_40 pP12_32

private noncomputable def vP12_24 : Nat :=
  sevenBlock! P 2733 29 1 2 24 8 vP12_32

private theorem pP12_24 :
    Dense.pack ((P.drop 24).take 8) 2733 29 1 2 vP12_32 = vP12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_24 : Dense.pack (P.drop 24) 2733 29 1 2 0 = vP12_24 :=
  Dense.suffix (start := 24) (count := 8) qP12_32 pP12_24

private noncomputable def vP12_16 : Nat :=
  sevenBlock! P 2733 29 1 2 16 8 vP12_24

private theorem pP12_16 :
    Dense.pack ((P.drop 16).take 8) 2733 29 1 2 vP12_24 = vP12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_16 : Dense.pack (P.drop 16) 2733 29 1 2 0 = vP12_16 :=
  Dense.suffix (start := 16) (count := 8) qP12_24 pP12_16

private noncomputable def vP12_8 : Nat :=
  sevenBlock! P 2733 29 1 2 8 8 vP12_16

private theorem pP12_8 :
    Dense.pack ((P.drop 8).take 8) 2733 29 1 2 vP12_16 = vP12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_8 : Dense.pack (P.drop 8) 2733 29 1 2 0 = vP12_8 :=
  Dense.suffix (start := 8) (count := 8) qP12_16 pP12_8

private noncomputable def result12 : Nat :=
  sevenBlock! P 2733 29 1 2 0 8 vP12_8

private theorem pP12_0 :
    Dense.pack (P.take 8) 2733 29 1 2 vP12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_0 : Dense.pack P 2733 29 1 2 0 = result12 :=
  Dense.first (count := 8) qP12_8 pP12_0

private noncomputable def vQ12_120 : Nat :=
  sevenBlock! Q 2733 29 1 2 120 8 0

private theorem qQ12_120 : Dense.pack (Q.drop 120) 2733 29 1 2 0 = vQ12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ12_112 : Nat :=
  sevenBlock! Q 2733 29 1 2 112 8 vQ12_120

private theorem pQ12_112 :
    Dense.pack ((Q.drop 112).take 8) 2733 29 1 2 vQ12_120 = vQ12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_112 : Dense.pack (Q.drop 112) 2733 29 1 2 0 = vQ12_112 :=
  Dense.suffix (start := 112) (count := 8) qQ12_120 pQ12_112

private noncomputable def vQ12_104 : Nat :=
  sevenBlock! Q 2733 29 1 2 104 8 vQ12_112

private theorem pQ12_104 :
    Dense.pack ((Q.drop 104).take 8) 2733 29 1 2 vQ12_112 = vQ12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_104 : Dense.pack (Q.drop 104) 2733 29 1 2 0 = vQ12_104 :=
  Dense.suffix (start := 104) (count := 8) qQ12_112 pQ12_104

private noncomputable def vQ12_96 : Nat :=
  sevenBlock! Q 2733 29 1 2 96 8 vQ12_104

private theorem pQ12_96 :
    Dense.pack ((Q.drop 96).take 8) 2733 29 1 2 vQ12_104 = vQ12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_96 : Dense.pack (Q.drop 96) 2733 29 1 2 0 = vQ12_96 :=
  Dense.suffix (start := 96) (count := 8) qQ12_104 pQ12_96

private noncomputable def vQ12_88 : Nat :=
  sevenBlock! Q 2733 29 1 2 88 8 vQ12_96

private theorem pQ12_88 :
    Dense.pack ((Q.drop 88).take 8) 2733 29 1 2 vQ12_96 = vQ12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_88 : Dense.pack (Q.drop 88) 2733 29 1 2 0 = vQ12_88 :=
  Dense.suffix (start := 88) (count := 8) qQ12_96 pQ12_88

private noncomputable def vQ12_80 : Nat :=
  sevenBlock! Q 2733 29 1 2 80 8 vQ12_88

private theorem pQ12_80 :
    Dense.pack ((Q.drop 80).take 8) 2733 29 1 2 vQ12_88 = vQ12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_80 : Dense.pack (Q.drop 80) 2733 29 1 2 0 = vQ12_80 :=
  Dense.suffix (start := 80) (count := 8) qQ12_88 pQ12_80

private noncomputable def vQ12_72 : Nat :=
  sevenBlock! Q 2733 29 1 2 72 8 vQ12_80

private theorem pQ12_72 :
    Dense.pack ((Q.drop 72).take 8) 2733 29 1 2 vQ12_80 = vQ12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_72 : Dense.pack (Q.drop 72) 2733 29 1 2 0 = vQ12_72 :=
  Dense.suffix (start := 72) (count := 8) qQ12_80 pQ12_72

private noncomputable def vQ12_64 : Nat :=
  sevenBlock! Q 2733 29 1 2 64 8 vQ12_72

private theorem pQ12_64 :
    Dense.pack ((Q.drop 64).take 8) 2733 29 1 2 vQ12_72 = vQ12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_64 : Dense.pack (Q.drop 64) 2733 29 1 2 0 = vQ12_64 :=
  Dense.suffix (start := 64) (count := 8) qQ12_72 pQ12_64

private noncomputable def vQ12_56 : Nat :=
  sevenBlock! Q 2733 29 1 2 56 8 vQ12_64

private theorem pQ12_56 :
    Dense.pack ((Q.drop 56).take 8) 2733 29 1 2 vQ12_64 = vQ12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_56 : Dense.pack (Q.drop 56) 2733 29 1 2 0 = vQ12_56 :=
  Dense.suffix (start := 56) (count := 8) qQ12_64 pQ12_56

private noncomputable def vQ12_48 : Nat :=
  sevenBlock! Q 2733 29 1 2 48 8 vQ12_56

private theorem pQ12_48 :
    Dense.pack ((Q.drop 48).take 8) 2733 29 1 2 vQ12_56 = vQ12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_48 : Dense.pack (Q.drop 48) 2733 29 1 2 0 = vQ12_48 :=
  Dense.suffix (start := 48) (count := 8) qQ12_56 pQ12_48

private noncomputable def vQ12_40 : Nat :=
  sevenBlock! Q 2733 29 1 2 40 8 vQ12_48

private theorem pQ12_40 :
    Dense.pack ((Q.drop 40).take 8) 2733 29 1 2 vQ12_48 = vQ12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_40 : Dense.pack (Q.drop 40) 2733 29 1 2 0 = vQ12_40 :=
  Dense.suffix (start := 40) (count := 8) qQ12_48 pQ12_40

private noncomputable def vQ12_32 : Nat :=
  sevenBlock! Q 2733 29 1 2 32 8 vQ12_40

private theorem pQ12_32 :
    Dense.pack ((Q.drop 32).take 8) 2733 29 1 2 vQ12_40 = vQ12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_32 : Dense.pack (Q.drop 32) 2733 29 1 2 0 = vQ12_32 :=
  Dense.suffix (start := 32) (count := 8) qQ12_40 pQ12_32

private noncomputable def vQ12_24 : Nat :=
  sevenBlock! Q 2733 29 1 2 24 8 vQ12_32

private theorem pQ12_24 :
    Dense.pack ((Q.drop 24).take 8) 2733 29 1 2 vQ12_32 = vQ12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_24 : Dense.pack (Q.drop 24) 2733 29 1 2 0 = vQ12_24 :=
  Dense.suffix (start := 24) (count := 8) qQ12_32 pQ12_24

private noncomputable def vQ12_16 : Nat :=
  sevenBlock! Q 2733 29 1 2 16 8 vQ12_24

private theorem pQ12_16 :
    Dense.pack ((Q.drop 16).take 8) 2733 29 1 2 vQ12_24 = vQ12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_16 : Dense.pack (Q.drop 16) 2733 29 1 2 0 = vQ12_16 :=
  Dense.suffix (start := 16) (count := 8) qQ12_24 pQ12_16

private noncomputable def vQ12_8 : Nat :=
  sevenBlock! Q 2733 29 1 2 8 8 vQ12_16

private theorem pQ12_8 :
    Dense.pack ((Q.drop 8).take 8) 2733 29 1 2 vQ12_16 = vQ12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_8 : Dense.pack (Q.drop 8) 2733 29 1 2 0 = vQ12_8 :=
  Dense.suffix (start := 8) (count := 8) qQ12_16 pQ12_8

private theorem pQ12_0 :
    Dense.pack (Q.take 8) 2733 29 1 2 vQ12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_0 : Dense.pack Q 2733 29 1 2 0 = result12 :=
  Dense.first (count := 8) qQ12_8 pQ12_0

private theorem check12 : Dense.widePack P 2733 29 1 2 0 = Dense.widePack Q 2733 29 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP12_0,qQ12_0]

private noncomputable def vP13_120 : Nat :=
  sevenBlock! P 2733 23 1 3 120 8 0

private theorem qP13_120 : Dense.pack (P.drop 120) 2733 23 1 3 0 = vP13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP13_112 : Nat :=
  sevenBlock! P 2733 23 1 3 112 8 vP13_120

private theorem pP13_112 :
    Dense.pack ((P.drop 112).take 8) 2733 23 1 3 vP13_120 = vP13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_112 : Dense.pack (P.drop 112) 2733 23 1 3 0 = vP13_112 :=
  Dense.suffix (start := 112) (count := 8) qP13_120 pP13_112

private noncomputable def vP13_104 : Nat :=
  sevenBlock! P 2733 23 1 3 104 8 vP13_112

private theorem pP13_104 :
    Dense.pack ((P.drop 104).take 8) 2733 23 1 3 vP13_112 = vP13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_104 : Dense.pack (P.drop 104) 2733 23 1 3 0 = vP13_104 :=
  Dense.suffix (start := 104) (count := 8) qP13_112 pP13_104

private noncomputable def vP13_96 : Nat :=
  sevenBlock! P 2733 23 1 3 96 8 vP13_104

private theorem pP13_96 :
    Dense.pack ((P.drop 96).take 8) 2733 23 1 3 vP13_104 = vP13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_96 : Dense.pack (P.drop 96) 2733 23 1 3 0 = vP13_96 :=
  Dense.suffix (start := 96) (count := 8) qP13_104 pP13_96

private noncomputable def vP13_88 : Nat :=
  sevenBlock! P 2733 23 1 3 88 8 vP13_96

private theorem pP13_88 :
    Dense.pack ((P.drop 88).take 8) 2733 23 1 3 vP13_96 = vP13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_88 : Dense.pack (P.drop 88) 2733 23 1 3 0 = vP13_88 :=
  Dense.suffix (start := 88) (count := 8) qP13_96 pP13_88

private noncomputable def vP13_80 : Nat :=
  sevenBlock! P 2733 23 1 3 80 8 vP13_88

private theorem pP13_80 :
    Dense.pack ((P.drop 80).take 8) 2733 23 1 3 vP13_88 = vP13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_80 : Dense.pack (P.drop 80) 2733 23 1 3 0 = vP13_80 :=
  Dense.suffix (start := 80) (count := 8) qP13_88 pP13_80

private noncomputable def vP13_72 : Nat :=
  sevenBlock! P 2733 23 1 3 72 8 vP13_80

private theorem pP13_72 :
    Dense.pack ((P.drop 72).take 8) 2733 23 1 3 vP13_80 = vP13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_72 : Dense.pack (P.drop 72) 2733 23 1 3 0 = vP13_72 :=
  Dense.suffix (start := 72) (count := 8) qP13_80 pP13_72

private noncomputable def vP13_64 : Nat :=
  sevenBlock! P 2733 23 1 3 64 8 vP13_72

private theorem pP13_64 :
    Dense.pack ((P.drop 64).take 8) 2733 23 1 3 vP13_72 = vP13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_64 : Dense.pack (P.drop 64) 2733 23 1 3 0 = vP13_64 :=
  Dense.suffix (start := 64) (count := 8) qP13_72 pP13_64

private noncomputable def vP13_56 : Nat :=
  sevenBlock! P 2733 23 1 3 56 8 vP13_64

private theorem pP13_56 :
    Dense.pack ((P.drop 56).take 8) 2733 23 1 3 vP13_64 = vP13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_56 : Dense.pack (P.drop 56) 2733 23 1 3 0 = vP13_56 :=
  Dense.suffix (start := 56) (count := 8) qP13_64 pP13_56

private noncomputable def vP13_48 : Nat :=
  sevenBlock! P 2733 23 1 3 48 8 vP13_56

private theorem pP13_48 :
    Dense.pack ((P.drop 48).take 8) 2733 23 1 3 vP13_56 = vP13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_48 : Dense.pack (P.drop 48) 2733 23 1 3 0 = vP13_48 :=
  Dense.suffix (start := 48) (count := 8) qP13_56 pP13_48

private noncomputable def vP13_40 : Nat :=
  sevenBlock! P 2733 23 1 3 40 8 vP13_48

private theorem pP13_40 :
    Dense.pack ((P.drop 40).take 8) 2733 23 1 3 vP13_48 = vP13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_40 : Dense.pack (P.drop 40) 2733 23 1 3 0 = vP13_40 :=
  Dense.suffix (start := 40) (count := 8) qP13_48 pP13_40

private noncomputable def vP13_32 : Nat :=
  sevenBlock! P 2733 23 1 3 32 8 vP13_40

private theorem pP13_32 :
    Dense.pack ((P.drop 32).take 8) 2733 23 1 3 vP13_40 = vP13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_32 : Dense.pack (P.drop 32) 2733 23 1 3 0 = vP13_32 :=
  Dense.suffix (start := 32) (count := 8) qP13_40 pP13_32

private noncomputable def vP13_24 : Nat :=
  sevenBlock! P 2733 23 1 3 24 8 vP13_32

private theorem pP13_24 :
    Dense.pack ((P.drop 24).take 8) 2733 23 1 3 vP13_32 = vP13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_24 : Dense.pack (P.drop 24) 2733 23 1 3 0 = vP13_24 :=
  Dense.suffix (start := 24) (count := 8) qP13_32 pP13_24

private noncomputable def vP13_16 : Nat :=
  sevenBlock! P 2733 23 1 3 16 8 vP13_24

private theorem pP13_16 :
    Dense.pack ((P.drop 16).take 8) 2733 23 1 3 vP13_24 = vP13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_16 : Dense.pack (P.drop 16) 2733 23 1 3 0 = vP13_16 :=
  Dense.suffix (start := 16) (count := 8) qP13_24 pP13_16

private noncomputable def vP13_8 : Nat :=
  sevenBlock! P 2733 23 1 3 8 8 vP13_16

private theorem pP13_8 :
    Dense.pack ((P.drop 8).take 8) 2733 23 1 3 vP13_16 = vP13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_8 : Dense.pack (P.drop 8) 2733 23 1 3 0 = vP13_8 :=
  Dense.suffix (start := 8) (count := 8) qP13_16 pP13_8

private noncomputable def result13 : Nat :=
  sevenBlock! P 2733 23 1 3 0 8 vP13_8

private theorem pP13_0 :
    Dense.pack (P.take 8) 2733 23 1 3 vP13_8 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_0 : Dense.pack P 2733 23 1 3 0 = result13 :=
  Dense.first (count := 8) qP13_8 pP13_0

private noncomputable def vQ13_120 : Nat :=
  sevenBlock! Q 2733 23 1 3 120 8 0

private theorem qQ13_120 : Dense.pack (Q.drop 120) 2733 23 1 3 0 = vQ13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ13_112 : Nat :=
  sevenBlock! Q 2733 23 1 3 112 8 vQ13_120

private theorem pQ13_112 :
    Dense.pack ((Q.drop 112).take 8) 2733 23 1 3 vQ13_120 = vQ13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_112 : Dense.pack (Q.drop 112) 2733 23 1 3 0 = vQ13_112 :=
  Dense.suffix (start := 112) (count := 8) qQ13_120 pQ13_112

private noncomputable def vQ13_104 : Nat :=
  sevenBlock! Q 2733 23 1 3 104 8 vQ13_112

private theorem pQ13_104 :
    Dense.pack ((Q.drop 104).take 8) 2733 23 1 3 vQ13_112 = vQ13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_104 : Dense.pack (Q.drop 104) 2733 23 1 3 0 = vQ13_104 :=
  Dense.suffix (start := 104) (count := 8) qQ13_112 pQ13_104

private noncomputable def vQ13_96 : Nat :=
  sevenBlock! Q 2733 23 1 3 96 8 vQ13_104

private theorem pQ13_96 :
    Dense.pack ((Q.drop 96).take 8) 2733 23 1 3 vQ13_104 = vQ13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_96 : Dense.pack (Q.drop 96) 2733 23 1 3 0 = vQ13_96 :=
  Dense.suffix (start := 96) (count := 8) qQ13_104 pQ13_96

private noncomputable def vQ13_88 : Nat :=
  sevenBlock! Q 2733 23 1 3 88 8 vQ13_96

private theorem pQ13_88 :
    Dense.pack ((Q.drop 88).take 8) 2733 23 1 3 vQ13_96 = vQ13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_88 : Dense.pack (Q.drop 88) 2733 23 1 3 0 = vQ13_88 :=
  Dense.suffix (start := 88) (count := 8) qQ13_96 pQ13_88

private noncomputable def vQ13_80 : Nat :=
  sevenBlock! Q 2733 23 1 3 80 8 vQ13_88

private theorem pQ13_80 :
    Dense.pack ((Q.drop 80).take 8) 2733 23 1 3 vQ13_88 = vQ13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_80 : Dense.pack (Q.drop 80) 2733 23 1 3 0 = vQ13_80 :=
  Dense.suffix (start := 80) (count := 8) qQ13_88 pQ13_80

private noncomputable def vQ13_72 : Nat :=
  sevenBlock! Q 2733 23 1 3 72 8 vQ13_80

private theorem pQ13_72 :
    Dense.pack ((Q.drop 72).take 8) 2733 23 1 3 vQ13_80 = vQ13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_72 : Dense.pack (Q.drop 72) 2733 23 1 3 0 = vQ13_72 :=
  Dense.suffix (start := 72) (count := 8) qQ13_80 pQ13_72

private noncomputable def vQ13_64 : Nat :=
  sevenBlock! Q 2733 23 1 3 64 8 vQ13_72

private theorem pQ13_64 :
    Dense.pack ((Q.drop 64).take 8) 2733 23 1 3 vQ13_72 = vQ13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_64 : Dense.pack (Q.drop 64) 2733 23 1 3 0 = vQ13_64 :=
  Dense.suffix (start := 64) (count := 8) qQ13_72 pQ13_64

private noncomputable def vQ13_56 : Nat :=
  sevenBlock! Q 2733 23 1 3 56 8 vQ13_64

private theorem pQ13_56 :
    Dense.pack ((Q.drop 56).take 8) 2733 23 1 3 vQ13_64 = vQ13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_56 : Dense.pack (Q.drop 56) 2733 23 1 3 0 = vQ13_56 :=
  Dense.suffix (start := 56) (count := 8) qQ13_64 pQ13_56

private noncomputable def vQ13_48 : Nat :=
  sevenBlock! Q 2733 23 1 3 48 8 vQ13_56

private theorem pQ13_48 :
    Dense.pack ((Q.drop 48).take 8) 2733 23 1 3 vQ13_56 = vQ13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_48 : Dense.pack (Q.drop 48) 2733 23 1 3 0 = vQ13_48 :=
  Dense.suffix (start := 48) (count := 8) qQ13_56 pQ13_48

private noncomputable def vQ13_40 : Nat :=
  sevenBlock! Q 2733 23 1 3 40 8 vQ13_48

private theorem pQ13_40 :
    Dense.pack ((Q.drop 40).take 8) 2733 23 1 3 vQ13_48 = vQ13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_40 : Dense.pack (Q.drop 40) 2733 23 1 3 0 = vQ13_40 :=
  Dense.suffix (start := 40) (count := 8) qQ13_48 pQ13_40

private noncomputable def vQ13_32 : Nat :=
  sevenBlock! Q 2733 23 1 3 32 8 vQ13_40

private theorem pQ13_32 :
    Dense.pack ((Q.drop 32).take 8) 2733 23 1 3 vQ13_40 = vQ13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_32 : Dense.pack (Q.drop 32) 2733 23 1 3 0 = vQ13_32 :=
  Dense.suffix (start := 32) (count := 8) qQ13_40 pQ13_32

private noncomputable def vQ13_24 : Nat :=
  sevenBlock! Q 2733 23 1 3 24 8 vQ13_32

private theorem pQ13_24 :
    Dense.pack ((Q.drop 24).take 8) 2733 23 1 3 vQ13_32 = vQ13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_24 : Dense.pack (Q.drop 24) 2733 23 1 3 0 = vQ13_24 :=
  Dense.suffix (start := 24) (count := 8) qQ13_32 pQ13_24

private noncomputable def vQ13_16 : Nat :=
  sevenBlock! Q 2733 23 1 3 16 8 vQ13_24

private theorem pQ13_16 :
    Dense.pack ((Q.drop 16).take 8) 2733 23 1 3 vQ13_24 = vQ13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_16 : Dense.pack (Q.drop 16) 2733 23 1 3 0 = vQ13_16 :=
  Dense.suffix (start := 16) (count := 8) qQ13_24 pQ13_16

private noncomputable def vQ13_8 : Nat :=
  sevenBlock! Q 2733 23 1 3 8 8 vQ13_16

private theorem pQ13_8 :
    Dense.pack ((Q.drop 8).take 8) 2733 23 1 3 vQ13_16 = vQ13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_8 : Dense.pack (Q.drop 8) 2733 23 1 3 0 = vQ13_8 :=
  Dense.suffix (start := 8) (count := 8) qQ13_16 pQ13_8

private theorem pQ13_0 :
    Dense.pack (Q.take 8) 2733 23 1 3 vQ13_8 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_0 : Dense.pack Q 2733 23 1 3 0 = result13 :=
  Dense.first (count := 8) qQ13_8 pQ13_0

private theorem check13 : Dense.widePack P 2733 23 1 3 0 = Dense.widePack Q 2733 23 1 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP13_0,qQ13_0]

private noncomputable def vP14_120 : Nat :=
  sevenBlock! P 2733 28 1 4 120 8 0

private theorem qP14_120 : Dense.pack (P.drop 120) 2733 28 1 4 0 = vP14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP14_112 : Nat :=
  sevenBlock! P 2733 28 1 4 112 8 vP14_120

private theorem pP14_112 :
    Dense.pack ((P.drop 112).take 8) 2733 28 1 4 vP14_120 = vP14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_112 : Dense.pack (P.drop 112) 2733 28 1 4 0 = vP14_112 :=
  Dense.suffix (start := 112) (count := 8) qP14_120 pP14_112

private noncomputable def vP14_104 : Nat :=
  sevenBlock! P 2733 28 1 4 104 8 vP14_112

private theorem pP14_104 :
    Dense.pack ((P.drop 104).take 8) 2733 28 1 4 vP14_112 = vP14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_104 : Dense.pack (P.drop 104) 2733 28 1 4 0 = vP14_104 :=
  Dense.suffix (start := 104) (count := 8) qP14_112 pP14_104

private noncomputable def vP14_96 : Nat :=
  sevenBlock! P 2733 28 1 4 96 8 vP14_104

private theorem pP14_96 :
    Dense.pack ((P.drop 96).take 8) 2733 28 1 4 vP14_104 = vP14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_96 : Dense.pack (P.drop 96) 2733 28 1 4 0 = vP14_96 :=
  Dense.suffix (start := 96) (count := 8) qP14_104 pP14_96

private noncomputable def vP14_88 : Nat :=
  sevenBlock! P 2733 28 1 4 88 8 vP14_96

private theorem pP14_88 :
    Dense.pack ((P.drop 88).take 8) 2733 28 1 4 vP14_96 = vP14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_88 : Dense.pack (P.drop 88) 2733 28 1 4 0 = vP14_88 :=
  Dense.suffix (start := 88) (count := 8) qP14_96 pP14_88

private noncomputable def vP14_80 : Nat :=
  sevenBlock! P 2733 28 1 4 80 8 vP14_88

private theorem pP14_80 :
    Dense.pack ((P.drop 80).take 8) 2733 28 1 4 vP14_88 = vP14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_80 : Dense.pack (P.drop 80) 2733 28 1 4 0 = vP14_80 :=
  Dense.suffix (start := 80) (count := 8) qP14_88 pP14_80

private noncomputable def vP14_72 : Nat :=
  sevenBlock! P 2733 28 1 4 72 8 vP14_80

private theorem pP14_72 :
    Dense.pack ((P.drop 72).take 8) 2733 28 1 4 vP14_80 = vP14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_72 : Dense.pack (P.drop 72) 2733 28 1 4 0 = vP14_72 :=
  Dense.suffix (start := 72) (count := 8) qP14_80 pP14_72

private noncomputable def vP14_64 : Nat :=
  sevenBlock! P 2733 28 1 4 64 8 vP14_72

private theorem pP14_64 :
    Dense.pack ((P.drop 64).take 8) 2733 28 1 4 vP14_72 = vP14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_64 : Dense.pack (P.drop 64) 2733 28 1 4 0 = vP14_64 :=
  Dense.suffix (start := 64) (count := 8) qP14_72 pP14_64

private noncomputable def vP14_56 : Nat :=
  sevenBlock! P 2733 28 1 4 56 8 vP14_64

private theorem pP14_56 :
    Dense.pack ((P.drop 56).take 8) 2733 28 1 4 vP14_64 = vP14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_56 : Dense.pack (P.drop 56) 2733 28 1 4 0 = vP14_56 :=
  Dense.suffix (start := 56) (count := 8) qP14_64 pP14_56

private noncomputable def vP14_48 : Nat :=
  sevenBlock! P 2733 28 1 4 48 8 vP14_56

private theorem pP14_48 :
    Dense.pack ((P.drop 48).take 8) 2733 28 1 4 vP14_56 = vP14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_48 : Dense.pack (P.drop 48) 2733 28 1 4 0 = vP14_48 :=
  Dense.suffix (start := 48) (count := 8) qP14_56 pP14_48

private noncomputable def vP14_40 : Nat :=
  sevenBlock! P 2733 28 1 4 40 8 vP14_48

private theorem pP14_40 :
    Dense.pack ((P.drop 40).take 8) 2733 28 1 4 vP14_48 = vP14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_40 : Dense.pack (P.drop 40) 2733 28 1 4 0 = vP14_40 :=
  Dense.suffix (start := 40) (count := 8) qP14_48 pP14_40

private noncomputable def vP14_32 : Nat :=
  sevenBlock! P 2733 28 1 4 32 8 vP14_40

private theorem pP14_32 :
    Dense.pack ((P.drop 32).take 8) 2733 28 1 4 vP14_40 = vP14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_32 : Dense.pack (P.drop 32) 2733 28 1 4 0 = vP14_32 :=
  Dense.suffix (start := 32) (count := 8) qP14_40 pP14_32

private noncomputable def vP14_24 : Nat :=
  sevenBlock! P 2733 28 1 4 24 8 vP14_32

private theorem pP14_24 :
    Dense.pack ((P.drop 24).take 8) 2733 28 1 4 vP14_32 = vP14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_24 : Dense.pack (P.drop 24) 2733 28 1 4 0 = vP14_24 :=
  Dense.suffix (start := 24) (count := 8) qP14_32 pP14_24

private noncomputable def vP14_16 : Nat :=
  sevenBlock! P 2733 28 1 4 16 8 vP14_24

private theorem pP14_16 :
    Dense.pack ((P.drop 16).take 8) 2733 28 1 4 vP14_24 = vP14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_16 : Dense.pack (P.drop 16) 2733 28 1 4 0 = vP14_16 :=
  Dense.suffix (start := 16) (count := 8) qP14_24 pP14_16

private noncomputable def vP14_8 : Nat :=
  sevenBlock! P 2733 28 1 4 8 8 vP14_16

private theorem pP14_8 :
    Dense.pack ((P.drop 8).take 8) 2733 28 1 4 vP14_16 = vP14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_8 : Dense.pack (P.drop 8) 2733 28 1 4 0 = vP14_8 :=
  Dense.suffix (start := 8) (count := 8) qP14_16 pP14_8

private noncomputable def result14 : Nat :=
  sevenBlock! P 2733 28 1 4 0 8 vP14_8

private theorem pP14_0 :
    Dense.pack (P.take 8) 2733 28 1 4 vP14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_0 : Dense.pack P 2733 28 1 4 0 = result14 :=
  Dense.first (count := 8) qP14_8 pP14_0

private noncomputable def vQ14_120 : Nat :=
  sevenBlock! Q 2733 28 1 4 120 8 0

private theorem qQ14_120 : Dense.pack (Q.drop 120) 2733 28 1 4 0 = vQ14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ14_112 : Nat :=
  sevenBlock! Q 2733 28 1 4 112 8 vQ14_120

private theorem pQ14_112 :
    Dense.pack ((Q.drop 112).take 8) 2733 28 1 4 vQ14_120 = vQ14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_112 : Dense.pack (Q.drop 112) 2733 28 1 4 0 = vQ14_112 :=
  Dense.suffix (start := 112) (count := 8) qQ14_120 pQ14_112

private noncomputable def vQ14_104 : Nat :=
  sevenBlock! Q 2733 28 1 4 104 8 vQ14_112

private theorem pQ14_104 :
    Dense.pack ((Q.drop 104).take 8) 2733 28 1 4 vQ14_112 = vQ14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_104 : Dense.pack (Q.drop 104) 2733 28 1 4 0 = vQ14_104 :=
  Dense.suffix (start := 104) (count := 8) qQ14_112 pQ14_104

private noncomputable def vQ14_96 : Nat :=
  sevenBlock! Q 2733 28 1 4 96 8 vQ14_104

private theorem pQ14_96 :
    Dense.pack ((Q.drop 96).take 8) 2733 28 1 4 vQ14_104 = vQ14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_96 : Dense.pack (Q.drop 96) 2733 28 1 4 0 = vQ14_96 :=
  Dense.suffix (start := 96) (count := 8) qQ14_104 pQ14_96

private noncomputable def vQ14_88 : Nat :=
  sevenBlock! Q 2733 28 1 4 88 8 vQ14_96

private theorem pQ14_88 :
    Dense.pack ((Q.drop 88).take 8) 2733 28 1 4 vQ14_96 = vQ14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_88 : Dense.pack (Q.drop 88) 2733 28 1 4 0 = vQ14_88 :=
  Dense.suffix (start := 88) (count := 8) qQ14_96 pQ14_88

private noncomputable def vQ14_80 : Nat :=
  sevenBlock! Q 2733 28 1 4 80 8 vQ14_88

private theorem pQ14_80 :
    Dense.pack ((Q.drop 80).take 8) 2733 28 1 4 vQ14_88 = vQ14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_80 : Dense.pack (Q.drop 80) 2733 28 1 4 0 = vQ14_80 :=
  Dense.suffix (start := 80) (count := 8) qQ14_88 pQ14_80

private noncomputable def vQ14_72 : Nat :=
  sevenBlock! Q 2733 28 1 4 72 8 vQ14_80

private theorem pQ14_72 :
    Dense.pack ((Q.drop 72).take 8) 2733 28 1 4 vQ14_80 = vQ14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_72 : Dense.pack (Q.drop 72) 2733 28 1 4 0 = vQ14_72 :=
  Dense.suffix (start := 72) (count := 8) qQ14_80 pQ14_72

private noncomputable def vQ14_64 : Nat :=
  sevenBlock! Q 2733 28 1 4 64 8 vQ14_72

private theorem pQ14_64 :
    Dense.pack ((Q.drop 64).take 8) 2733 28 1 4 vQ14_72 = vQ14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_64 : Dense.pack (Q.drop 64) 2733 28 1 4 0 = vQ14_64 :=
  Dense.suffix (start := 64) (count := 8) qQ14_72 pQ14_64

private noncomputable def vQ14_56 : Nat :=
  sevenBlock! Q 2733 28 1 4 56 8 vQ14_64

private theorem pQ14_56 :
    Dense.pack ((Q.drop 56).take 8) 2733 28 1 4 vQ14_64 = vQ14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_56 : Dense.pack (Q.drop 56) 2733 28 1 4 0 = vQ14_56 :=
  Dense.suffix (start := 56) (count := 8) qQ14_64 pQ14_56

private noncomputable def vQ14_48 : Nat :=
  sevenBlock! Q 2733 28 1 4 48 8 vQ14_56

private theorem pQ14_48 :
    Dense.pack ((Q.drop 48).take 8) 2733 28 1 4 vQ14_56 = vQ14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_48 : Dense.pack (Q.drop 48) 2733 28 1 4 0 = vQ14_48 :=
  Dense.suffix (start := 48) (count := 8) qQ14_56 pQ14_48

private noncomputable def vQ14_40 : Nat :=
  sevenBlock! Q 2733 28 1 4 40 8 vQ14_48

private theorem pQ14_40 :
    Dense.pack ((Q.drop 40).take 8) 2733 28 1 4 vQ14_48 = vQ14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_40 : Dense.pack (Q.drop 40) 2733 28 1 4 0 = vQ14_40 :=
  Dense.suffix (start := 40) (count := 8) qQ14_48 pQ14_40

private noncomputable def vQ14_32 : Nat :=
  sevenBlock! Q 2733 28 1 4 32 8 vQ14_40

private theorem pQ14_32 :
    Dense.pack ((Q.drop 32).take 8) 2733 28 1 4 vQ14_40 = vQ14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_32 : Dense.pack (Q.drop 32) 2733 28 1 4 0 = vQ14_32 :=
  Dense.suffix (start := 32) (count := 8) qQ14_40 pQ14_32

private noncomputable def vQ14_24 : Nat :=
  sevenBlock! Q 2733 28 1 4 24 8 vQ14_32

private theorem pQ14_24 :
    Dense.pack ((Q.drop 24).take 8) 2733 28 1 4 vQ14_32 = vQ14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_24 : Dense.pack (Q.drop 24) 2733 28 1 4 0 = vQ14_24 :=
  Dense.suffix (start := 24) (count := 8) qQ14_32 pQ14_24

private noncomputable def vQ14_16 : Nat :=
  sevenBlock! Q 2733 28 1 4 16 8 vQ14_24

private theorem pQ14_16 :
    Dense.pack ((Q.drop 16).take 8) 2733 28 1 4 vQ14_24 = vQ14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_16 : Dense.pack (Q.drop 16) 2733 28 1 4 0 = vQ14_16 :=
  Dense.suffix (start := 16) (count := 8) qQ14_24 pQ14_16

private noncomputable def vQ14_8 : Nat :=
  sevenBlock! Q 2733 28 1 4 8 8 vQ14_16

private theorem pQ14_8 :
    Dense.pack ((Q.drop 8).take 8) 2733 28 1 4 vQ14_16 = vQ14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_8 : Dense.pack (Q.drop 8) 2733 28 1 4 0 = vQ14_8 :=
  Dense.suffix (start := 8) (count := 8) qQ14_16 pQ14_8

private theorem pQ14_0 :
    Dense.pack (Q.take 8) 2733 28 1 4 vQ14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_0 : Dense.pack Q 2733 28 1 4 0 = result14 :=
  Dense.first (count := 8) qQ14_8 pQ14_0

private theorem check14 : Dense.widePack P 2733 28 1 4 0 = Dense.widePack Q 2733 28 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP14_0,qQ14_0]

private noncomputable def vP15_120 : Nat :=
  sevenBlock! P 2733 17 1 5 120 8 0

private theorem qP15_120 : Dense.pack (P.drop 120) 2733 17 1 5 0 = vP15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP15_108 : Nat :=
  sevenBlock! P 2733 17 1 5 108 12 vP15_120

private theorem pP15_108 :
    Dense.pack ((P.drop 108).take 12) 2733 17 1 5 vP15_120 = vP15_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_108 : Dense.pack (P.drop 108) 2733 17 1 5 0 = vP15_108 :=
  Dense.suffix (start := 108) (count := 12) qP15_120 pP15_108

private noncomputable def vP15_96 : Nat :=
  sevenBlock! P 2733 17 1 5 96 12 vP15_108

private theorem pP15_96 :
    Dense.pack ((P.drop 96).take 12) 2733 17 1 5 vP15_108 = vP15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_96 : Dense.pack (P.drop 96) 2733 17 1 5 0 = vP15_96 :=
  Dense.suffix (start := 96) (count := 12) qP15_108 pP15_96

private noncomputable def vP15_84 : Nat :=
  sevenBlock! P 2733 17 1 5 84 12 vP15_96

private theorem pP15_84 :
    Dense.pack ((P.drop 84).take 12) 2733 17 1 5 vP15_96 = vP15_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_84 : Dense.pack (P.drop 84) 2733 17 1 5 0 = vP15_84 :=
  Dense.suffix (start := 84) (count := 12) qP15_96 pP15_84

private noncomputable def vP15_72 : Nat :=
  sevenBlock! P 2733 17 1 5 72 12 vP15_84

private theorem pP15_72 :
    Dense.pack ((P.drop 72).take 12) 2733 17 1 5 vP15_84 = vP15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_72 : Dense.pack (P.drop 72) 2733 17 1 5 0 = vP15_72 :=
  Dense.suffix (start := 72) (count := 12) qP15_84 pP15_72

private noncomputable def vP15_60 : Nat :=
  sevenBlock! P 2733 17 1 5 60 12 vP15_72

private theorem pP15_60 :
    Dense.pack ((P.drop 60).take 12) 2733 17 1 5 vP15_72 = vP15_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_60 : Dense.pack (P.drop 60) 2733 17 1 5 0 = vP15_60 :=
  Dense.suffix (start := 60) (count := 12) qP15_72 pP15_60

private noncomputable def vP15_48 : Nat :=
  sevenBlock! P 2733 17 1 5 48 12 vP15_60

private theorem pP15_48 :
    Dense.pack ((P.drop 48).take 12) 2733 17 1 5 vP15_60 = vP15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_48 : Dense.pack (P.drop 48) 2733 17 1 5 0 = vP15_48 :=
  Dense.suffix (start := 48) (count := 12) qP15_60 pP15_48

private noncomputable def vP15_36 : Nat :=
  sevenBlock! P 2733 17 1 5 36 12 vP15_48

private theorem pP15_36 :
    Dense.pack ((P.drop 36).take 12) 2733 17 1 5 vP15_48 = vP15_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_36 : Dense.pack (P.drop 36) 2733 17 1 5 0 = vP15_36 :=
  Dense.suffix (start := 36) (count := 12) qP15_48 pP15_36

private noncomputable def vP15_24 : Nat :=
  sevenBlock! P 2733 17 1 5 24 12 vP15_36

private theorem pP15_24 :
    Dense.pack ((P.drop 24).take 12) 2733 17 1 5 vP15_36 = vP15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_24 : Dense.pack (P.drop 24) 2733 17 1 5 0 = vP15_24 :=
  Dense.suffix (start := 24) (count := 12) qP15_36 pP15_24

private noncomputable def vP15_12 : Nat :=
  sevenBlock! P 2733 17 1 5 12 12 vP15_24

private theorem pP15_12 :
    Dense.pack ((P.drop 12).take 12) 2733 17 1 5 vP15_24 = vP15_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_12 : Dense.pack (P.drop 12) 2733 17 1 5 0 = vP15_12 :=
  Dense.suffix (start := 12) (count := 12) qP15_24 pP15_12

private noncomputable def result15 : Nat :=
  sevenBlock! P 2733 17 1 5 0 12 vP15_12

private theorem pP15_0 :
    Dense.pack (P.take 12) 2733 17 1 5 vP15_12 = result15 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_0 : Dense.pack P 2733 17 1 5 0 = result15 :=
  Dense.first (count := 12) qP15_12 pP15_0

private noncomputable def vQ15_120 : Nat :=
  sevenBlock! Q 2733 17 1 5 120 8 0

private theorem qQ15_120 : Dense.pack (Q.drop 120) 2733 17 1 5 0 = vQ15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ15_108 : Nat :=
  sevenBlock! Q 2733 17 1 5 108 12 vQ15_120

private theorem pQ15_108 :
    Dense.pack ((Q.drop 108).take 12) 2733 17 1 5 vQ15_120 = vQ15_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_108 : Dense.pack (Q.drop 108) 2733 17 1 5 0 = vQ15_108 :=
  Dense.suffix (start := 108) (count := 12) qQ15_120 pQ15_108

private noncomputable def vQ15_96 : Nat :=
  sevenBlock! Q 2733 17 1 5 96 12 vQ15_108

private theorem pQ15_96 :
    Dense.pack ((Q.drop 96).take 12) 2733 17 1 5 vQ15_108 = vQ15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_96 : Dense.pack (Q.drop 96) 2733 17 1 5 0 = vQ15_96 :=
  Dense.suffix (start := 96) (count := 12) qQ15_108 pQ15_96

private noncomputable def vQ15_84 : Nat :=
  sevenBlock! Q 2733 17 1 5 84 12 vQ15_96

private theorem pQ15_84 :
    Dense.pack ((Q.drop 84).take 12) 2733 17 1 5 vQ15_96 = vQ15_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_84 : Dense.pack (Q.drop 84) 2733 17 1 5 0 = vQ15_84 :=
  Dense.suffix (start := 84) (count := 12) qQ15_96 pQ15_84

private noncomputable def vQ15_72 : Nat :=
  sevenBlock! Q 2733 17 1 5 72 12 vQ15_84

private theorem pQ15_72 :
    Dense.pack ((Q.drop 72).take 12) 2733 17 1 5 vQ15_84 = vQ15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_72 : Dense.pack (Q.drop 72) 2733 17 1 5 0 = vQ15_72 :=
  Dense.suffix (start := 72) (count := 12) qQ15_84 pQ15_72

private noncomputable def vQ15_60 : Nat :=
  sevenBlock! Q 2733 17 1 5 60 12 vQ15_72

private theorem pQ15_60 :
    Dense.pack ((Q.drop 60).take 12) 2733 17 1 5 vQ15_72 = vQ15_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_60 : Dense.pack (Q.drop 60) 2733 17 1 5 0 = vQ15_60 :=
  Dense.suffix (start := 60) (count := 12) qQ15_72 pQ15_60

private noncomputable def vQ15_48 : Nat :=
  sevenBlock! Q 2733 17 1 5 48 12 vQ15_60

private theorem pQ15_48 :
    Dense.pack ((Q.drop 48).take 12) 2733 17 1 5 vQ15_60 = vQ15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_48 : Dense.pack (Q.drop 48) 2733 17 1 5 0 = vQ15_48 :=
  Dense.suffix (start := 48) (count := 12) qQ15_60 pQ15_48

private noncomputable def vQ15_36 : Nat :=
  sevenBlock! Q 2733 17 1 5 36 12 vQ15_48

private theorem pQ15_36 :
    Dense.pack ((Q.drop 36).take 12) 2733 17 1 5 vQ15_48 = vQ15_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_36 : Dense.pack (Q.drop 36) 2733 17 1 5 0 = vQ15_36 :=
  Dense.suffix (start := 36) (count := 12) qQ15_48 pQ15_36

private noncomputable def vQ15_24 : Nat :=
  sevenBlock! Q 2733 17 1 5 24 12 vQ15_36

private theorem pQ15_24 :
    Dense.pack ((Q.drop 24).take 12) 2733 17 1 5 vQ15_36 = vQ15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_24 : Dense.pack (Q.drop 24) 2733 17 1 5 0 = vQ15_24 :=
  Dense.suffix (start := 24) (count := 12) qQ15_36 pQ15_24

private noncomputable def vQ15_12 : Nat :=
  sevenBlock! Q 2733 17 1 5 12 12 vQ15_24

private theorem pQ15_12 :
    Dense.pack ((Q.drop 12).take 12) 2733 17 1 5 vQ15_24 = vQ15_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_12 : Dense.pack (Q.drop 12) 2733 17 1 5 0 = vQ15_12 :=
  Dense.suffix (start := 12) (count := 12) qQ15_24 pQ15_12

private theorem pQ15_0 :
    Dense.pack (Q.take 12) 2733 17 1 5 vQ15_12 = result15 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_0 : Dense.pack Q 2733 17 1 5 0 = result15 :=
  Dense.first (count := 12) qQ15_12 pQ15_0

private theorem check15 : Dense.widePack P 2733 17 1 5 0 = Dense.widePack Q 2733 17 1 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP15_0,qQ15_0]

theorem rowB1 : Signed.testRow P Q 2733 m axis 1 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 7 := ht
  interval_cases t
  · exact Or.inr check10
  · exact Or.inr check11
  · exact Or.inr check12
  · exact Or.inr check13
  · exact Or.inr check14
  · exact Or.inr check15
  · exact Or.inl (by decide)

end Erdos699.Peaks.Eight.Ord7021.P127
