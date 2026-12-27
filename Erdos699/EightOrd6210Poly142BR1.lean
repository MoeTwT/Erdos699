module

public import Erdos699.EightOrd6210Poly142BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.P142
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP10_136 : Nat :=
  sevenBlock! P 4419 31 1 0 136 7 0

private theorem qP10_136 : Dense.pack (P.drop 136) 4419 31 1 0 0 = vP10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP10_128 : Nat :=
  sevenBlock! P 4419 31 1 0 128 8 vP10_136

private theorem pP10_128 :
    Dense.pack ((P.drop 128).take 8) 4419 31 1 0 vP10_136 = vP10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_128 : Dense.pack (P.drop 128) 4419 31 1 0 0 = vP10_128 :=
  Dense.suffix (start := 128) (count := 8) qP10_136 pP10_128

private noncomputable def vP10_120 : Nat :=
  sevenBlock! P 4419 31 1 0 120 8 vP10_128

private theorem pP10_120 :
    Dense.pack ((P.drop 120).take 8) 4419 31 1 0 vP10_128 = vP10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_120 : Dense.pack (P.drop 120) 4419 31 1 0 0 = vP10_120 :=
  Dense.suffix (start := 120) (count := 8) qP10_128 pP10_120

private noncomputable def vP10_112 : Nat :=
  sevenBlock! P 4419 31 1 0 112 8 vP10_120

private theorem pP10_112 :
    Dense.pack ((P.drop 112).take 8) 4419 31 1 0 vP10_120 = vP10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_112 : Dense.pack (P.drop 112) 4419 31 1 0 0 = vP10_112 :=
  Dense.suffix (start := 112) (count := 8) qP10_120 pP10_112

private noncomputable def vP10_104 : Nat :=
  sevenBlock! P 4419 31 1 0 104 8 vP10_112

private theorem pP10_104 :
    Dense.pack ((P.drop 104).take 8) 4419 31 1 0 vP10_112 = vP10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_104 : Dense.pack (P.drop 104) 4419 31 1 0 0 = vP10_104 :=
  Dense.suffix (start := 104) (count := 8) qP10_112 pP10_104

private noncomputable def vP10_96 : Nat :=
  sevenBlock! P 4419 31 1 0 96 8 vP10_104

private theorem pP10_96 :
    Dense.pack ((P.drop 96).take 8) 4419 31 1 0 vP10_104 = vP10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_96 : Dense.pack (P.drop 96) 4419 31 1 0 0 = vP10_96 :=
  Dense.suffix (start := 96) (count := 8) qP10_104 pP10_96

private noncomputable def vP10_88 : Nat :=
  sevenBlock! P 4419 31 1 0 88 8 vP10_96

private theorem pP10_88 :
    Dense.pack ((P.drop 88).take 8) 4419 31 1 0 vP10_96 = vP10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_88 : Dense.pack (P.drop 88) 4419 31 1 0 0 = vP10_88 :=
  Dense.suffix (start := 88) (count := 8) qP10_96 pP10_88

private noncomputable def vP10_80 : Nat :=
  sevenBlock! P 4419 31 1 0 80 8 vP10_88

private theorem pP10_80 :
    Dense.pack ((P.drop 80).take 8) 4419 31 1 0 vP10_88 = vP10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_80 : Dense.pack (P.drop 80) 4419 31 1 0 0 = vP10_80 :=
  Dense.suffix (start := 80) (count := 8) qP10_88 pP10_80

private noncomputable def vP10_72 : Nat :=
  sevenBlock! P 4419 31 1 0 72 8 vP10_80

private theorem pP10_72 :
    Dense.pack ((P.drop 72).take 8) 4419 31 1 0 vP10_80 = vP10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_72 : Dense.pack (P.drop 72) 4419 31 1 0 0 = vP10_72 :=
  Dense.suffix (start := 72) (count := 8) qP10_80 pP10_72

private noncomputable def vP10_64 : Nat :=
  sevenBlock! P 4419 31 1 0 64 8 vP10_72

private theorem pP10_64 :
    Dense.pack ((P.drop 64).take 8) 4419 31 1 0 vP10_72 = vP10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_64 : Dense.pack (P.drop 64) 4419 31 1 0 0 = vP10_64 :=
  Dense.suffix (start := 64) (count := 8) qP10_72 pP10_64

private noncomputable def vP10_56 : Nat :=
  sevenBlock! P 4419 31 1 0 56 8 vP10_64

private theorem pP10_56 :
    Dense.pack ((P.drop 56).take 8) 4419 31 1 0 vP10_64 = vP10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_56 : Dense.pack (P.drop 56) 4419 31 1 0 0 = vP10_56 :=
  Dense.suffix (start := 56) (count := 8) qP10_64 pP10_56

private noncomputable def vP10_48 : Nat :=
  sevenBlock! P 4419 31 1 0 48 8 vP10_56

private theorem pP10_48 :
    Dense.pack ((P.drop 48).take 8) 4419 31 1 0 vP10_56 = vP10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_48 : Dense.pack (P.drop 48) 4419 31 1 0 0 = vP10_48 :=
  Dense.suffix (start := 48) (count := 8) qP10_56 pP10_48

private noncomputable def vP10_40 : Nat :=
  sevenBlock! P 4419 31 1 0 40 8 vP10_48

private theorem pP10_40 :
    Dense.pack ((P.drop 40).take 8) 4419 31 1 0 vP10_48 = vP10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_40 : Dense.pack (P.drop 40) 4419 31 1 0 0 = vP10_40 :=
  Dense.suffix (start := 40) (count := 8) qP10_48 pP10_40

private noncomputable def vP10_32 : Nat :=
  sevenBlock! P 4419 31 1 0 32 8 vP10_40

private theorem pP10_32 :
    Dense.pack ((P.drop 32).take 8) 4419 31 1 0 vP10_40 = vP10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_32 : Dense.pack (P.drop 32) 4419 31 1 0 0 = vP10_32 :=
  Dense.suffix (start := 32) (count := 8) qP10_40 pP10_32

private noncomputable def vP10_24 : Nat :=
  sevenBlock! P 4419 31 1 0 24 8 vP10_32

private theorem pP10_24 :
    Dense.pack ((P.drop 24).take 8) 4419 31 1 0 vP10_32 = vP10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_24 : Dense.pack (P.drop 24) 4419 31 1 0 0 = vP10_24 :=
  Dense.suffix (start := 24) (count := 8) qP10_32 pP10_24

private noncomputable def vP10_16 : Nat :=
  sevenBlock! P 4419 31 1 0 16 8 vP10_24

private theorem pP10_16 :
    Dense.pack ((P.drop 16).take 8) 4419 31 1 0 vP10_24 = vP10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_16 : Dense.pack (P.drop 16) 4419 31 1 0 0 = vP10_16 :=
  Dense.suffix (start := 16) (count := 8) qP10_24 pP10_16

private noncomputable def vP10_8 : Nat :=
  sevenBlock! P 4419 31 1 0 8 8 vP10_16

private theorem pP10_8 :
    Dense.pack ((P.drop 8).take 8) 4419 31 1 0 vP10_16 = vP10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_8 : Dense.pack (P.drop 8) 4419 31 1 0 0 = vP10_8 :=
  Dense.suffix (start := 8) (count := 8) qP10_16 pP10_8

private noncomputable def result10 : Nat :=
  sevenBlock! P 4419 31 1 0 0 8 vP10_8

private theorem pP10_0 :
    Dense.pack (P.take 8) 4419 31 1 0 vP10_8 = result10 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_0 : Dense.pack P 4419 31 1 0 0 = result10 :=
  Dense.first (count := 8) qP10_8 pP10_0

private noncomputable def vQ10_136 : Nat :=
  sevenBlock! Q 4419 31 1 0 136 7 0

private theorem qQ10_136 : Dense.pack (Q.drop 136) 4419 31 1 0 0 = vQ10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ10_128 : Nat :=
  sevenBlock! Q 4419 31 1 0 128 8 vQ10_136

private theorem pQ10_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 31 1 0 vQ10_136 = vQ10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_128 : Dense.pack (Q.drop 128) 4419 31 1 0 0 = vQ10_128 :=
  Dense.suffix (start := 128) (count := 8) qQ10_136 pQ10_128

private noncomputable def vQ10_120 : Nat :=
  sevenBlock! Q 4419 31 1 0 120 8 vQ10_128

private theorem pQ10_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 31 1 0 vQ10_128 = vQ10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_120 : Dense.pack (Q.drop 120) 4419 31 1 0 0 = vQ10_120 :=
  Dense.suffix (start := 120) (count := 8) qQ10_128 pQ10_120

private noncomputable def vQ10_112 : Nat :=
  sevenBlock! Q 4419 31 1 0 112 8 vQ10_120

private theorem pQ10_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 31 1 0 vQ10_120 = vQ10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_112 : Dense.pack (Q.drop 112) 4419 31 1 0 0 = vQ10_112 :=
  Dense.suffix (start := 112) (count := 8) qQ10_120 pQ10_112

private noncomputable def vQ10_104 : Nat :=
  sevenBlock! Q 4419 31 1 0 104 8 vQ10_112

private theorem pQ10_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 31 1 0 vQ10_112 = vQ10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_104 : Dense.pack (Q.drop 104) 4419 31 1 0 0 = vQ10_104 :=
  Dense.suffix (start := 104) (count := 8) qQ10_112 pQ10_104

private noncomputable def vQ10_96 : Nat :=
  sevenBlock! Q 4419 31 1 0 96 8 vQ10_104

private theorem pQ10_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 31 1 0 vQ10_104 = vQ10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_96 : Dense.pack (Q.drop 96) 4419 31 1 0 0 = vQ10_96 :=
  Dense.suffix (start := 96) (count := 8) qQ10_104 pQ10_96

private noncomputable def vQ10_88 : Nat :=
  sevenBlock! Q 4419 31 1 0 88 8 vQ10_96

private theorem pQ10_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 31 1 0 vQ10_96 = vQ10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_88 : Dense.pack (Q.drop 88) 4419 31 1 0 0 = vQ10_88 :=
  Dense.suffix (start := 88) (count := 8) qQ10_96 pQ10_88

private noncomputable def vQ10_80 : Nat :=
  sevenBlock! Q 4419 31 1 0 80 8 vQ10_88

private theorem pQ10_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 31 1 0 vQ10_88 = vQ10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_80 : Dense.pack (Q.drop 80) 4419 31 1 0 0 = vQ10_80 :=
  Dense.suffix (start := 80) (count := 8) qQ10_88 pQ10_80

private noncomputable def vQ10_72 : Nat :=
  sevenBlock! Q 4419 31 1 0 72 8 vQ10_80

private theorem pQ10_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 31 1 0 vQ10_80 = vQ10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_72 : Dense.pack (Q.drop 72) 4419 31 1 0 0 = vQ10_72 :=
  Dense.suffix (start := 72) (count := 8) qQ10_80 pQ10_72

private noncomputable def vQ10_64 : Nat :=
  sevenBlock! Q 4419 31 1 0 64 8 vQ10_72

private theorem pQ10_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 31 1 0 vQ10_72 = vQ10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_64 : Dense.pack (Q.drop 64) 4419 31 1 0 0 = vQ10_64 :=
  Dense.suffix (start := 64) (count := 8) qQ10_72 pQ10_64

private noncomputable def vQ10_56 : Nat :=
  sevenBlock! Q 4419 31 1 0 56 8 vQ10_64

private theorem pQ10_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 31 1 0 vQ10_64 = vQ10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_56 : Dense.pack (Q.drop 56) 4419 31 1 0 0 = vQ10_56 :=
  Dense.suffix (start := 56) (count := 8) qQ10_64 pQ10_56

private noncomputable def vQ10_48 : Nat :=
  sevenBlock! Q 4419 31 1 0 48 8 vQ10_56

private theorem pQ10_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 31 1 0 vQ10_56 = vQ10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_48 : Dense.pack (Q.drop 48) 4419 31 1 0 0 = vQ10_48 :=
  Dense.suffix (start := 48) (count := 8) qQ10_56 pQ10_48

private noncomputable def vQ10_40 : Nat :=
  sevenBlock! Q 4419 31 1 0 40 8 vQ10_48

private theorem pQ10_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 31 1 0 vQ10_48 = vQ10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_40 : Dense.pack (Q.drop 40) 4419 31 1 0 0 = vQ10_40 :=
  Dense.suffix (start := 40) (count := 8) qQ10_48 pQ10_40

private noncomputable def vQ10_32 : Nat :=
  sevenBlock! Q 4419 31 1 0 32 8 vQ10_40

private theorem pQ10_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 31 1 0 vQ10_40 = vQ10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_32 : Dense.pack (Q.drop 32) 4419 31 1 0 0 = vQ10_32 :=
  Dense.suffix (start := 32) (count := 8) qQ10_40 pQ10_32

private noncomputable def vQ10_24 : Nat :=
  sevenBlock! Q 4419 31 1 0 24 8 vQ10_32

private theorem pQ10_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 31 1 0 vQ10_32 = vQ10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_24 : Dense.pack (Q.drop 24) 4419 31 1 0 0 = vQ10_24 :=
  Dense.suffix (start := 24) (count := 8) qQ10_32 pQ10_24

private noncomputable def vQ10_16 : Nat :=
  sevenBlock! Q 4419 31 1 0 16 8 vQ10_24

private theorem pQ10_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 31 1 0 vQ10_24 = vQ10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_16 : Dense.pack (Q.drop 16) 4419 31 1 0 0 = vQ10_16 :=
  Dense.suffix (start := 16) (count := 8) qQ10_24 pQ10_16

private noncomputable def vQ10_8 : Nat :=
  sevenBlock! Q 4419 31 1 0 8 8 vQ10_16

private theorem pQ10_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 31 1 0 vQ10_16 = vQ10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_8 : Dense.pack (Q.drop 8) 4419 31 1 0 0 = vQ10_8 :=
  Dense.suffix (start := 8) (count := 8) qQ10_16 pQ10_8

private theorem pQ10_0 :
    Dense.pack (Q.take 8) 4419 31 1 0 vQ10_8 = result10 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_0 : Dense.pack Q 4419 31 1 0 0 = result10 :=
  Dense.first (count := 8) qQ10_8 pQ10_0

private theorem check10 : Dense.widePack P 4419 31 1 0 0 = Dense.widePack Q 4419 31 1 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP10_0,qQ10_0]

private theorem check11 : Dense.widePack P 4419 5 1 1 0 = Dense.widePack Q 4419 5 1 1 0 := by
  decide +kernel

private noncomputable def vP12_136 : Nat :=
  sevenBlock! P 4419 35 1 2 136 7 0

private theorem qP12_136 : Dense.pack (P.drop 136) 4419 35 1 2 0 = vP12_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP12_128 : Nat :=
  sevenBlock! P 4419 35 1 2 128 8 vP12_136

private theorem pP12_128 :
    Dense.pack ((P.drop 128).take 8) 4419 35 1 2 vP12_136 = vP12_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_128 : Dense.pack (P.drop 128) 4419 35 1 2 0 = vP12_128 :=
  Dense.suffix (start := 128) (count := 8) qP12_136 pP12_128

private noncomputable def vP12_120 : Nat :=
  sevenBlock! P 4419 35 1 2 120 8 vP12_128

private theorem pP12_120 :
    Dense.pack ((P.drop 120).take 8) 4419 35 1 2 vP12_128 = vP12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_120 : Dense.pack (P.drop 120) 4419 35 1 2 0 = vP12_120 :=
  Dense.suffix (start := 120) (count := 8) qP12_128 pP12_120

private noncomputable def vP12_112 : Nat :=
  sevenBlock! P 4419 35 1 2 112 8 vP12_120

private theorem pP12_112 :
    Dense.pack ((P.drop 112).take 8) 4419 35 1 2 vP12_120 = vP12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_112 : Dense.pack (P.drop 112) 4419 35 1 2 0 = vP12_112 :=
  Dense.suffix (start := 112) (count := 8) qP12_120 pP12_112

private noncomputable def vP12_104 : Nat :=
  sevenBlock! P 4419 35 1 2 104 8 vP12_112

private theorem pP12_104 :
    Dense.pack ((P.drop 104).take 8) 4419 35 1 2 vP12_112 = vP12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_104 : Dense.pack (P.drop 104) 4419 35 1 2 0 = vP12_104 :=
  Dense.suffix (start := 104) (count := 8) qP12_112 pP12_104

private noncomputable def vP12_96 : Nat :=
  sevenBlock! P 4419 35 1 2 96 8 vP12_104

private theorem pP12_96 :
    Dense.pack ((P.drop 96).take 8) 4419 35 1 2 vP12_104 = vP12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_96 : Dense.pack (P.drop 96) 4419 35 1 2 0 = vP12_96 :=
  Dense.suffix (start := 96) (count := 8) qP12_104 pP12_96

private noncomputable def vP12_88 : Nat :=
  sevenBlock! P 4419 35 1 2 88 8 vP12_96

private theorem pP12_88 :
    Dense.pack ((P.drop 88).take 8) 4419 35 1 2 vP12_96 = vP12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_88 : Dense.pack (P.drop 88) 4419 35 1 2 0 = vP12_88 :=
  Dense.suffix (start := 88) (count := 8) qP12_96 pP12_88

private noncomputable def vP12_80 : Nat :=
  sevenBlock! P 4419 35 1 2 80 8 vP12_88

private theorem pP12_80 :
    Dense.pack ((P.drop 80).take 8) 4419 35 1 2 vP12_88 = vP12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_80 : Dense.pack (P.drop 80) 4419 35 1 2 0 = vP12_80 :=
  Dense.suffix (start := 80) (count := 8) qP12_88 pP12_80

private noncomputable def vP12_72 : Nat :=
  sevenBlock! P 4419 35 1 2 72 8 vP12_80

private theorem pP12_72 :
    Dense.pack ((P.drop 72).take 8) 4419 35 1 2 vP12_80 = vP12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_72 : Dense.pack (P.drop 72) 4419 35 1 2 0 = vP12_72 :=
  Dense.suffix (start := 72) (count := 8) qP12_80 pP12_72

private noncomputable def vP12_64 : Nat :=
  sevenBlock! P 4419 35 1 2 64 8 vP12_72

private theorem pP12_64 :
    Dense.pack ((P.drop 64).take 8) 4419 35 1 2 vP12_72 = vP12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_64 : Dense.pack (P.drop 64) 4419 35 1 2 0 = vP12_64 :=
  Dense.suffix (start := 64) (count := 8) qP12_72 pP12_64

private noncomputable def vP12_56 : Nat :=
  sevenBlock! P 4419 35 1 2 56 8 vP12_64

private theorem pP12_56 :
    Dense.pack ((P.drop 56).take 8) 4419 35 1 2 vP12_64 = vP12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_56 : Dense.pack (P.drop 56) 4419 35 1 2 0 = vP12_56 :=
  Dense.suffix (start := 56) (count := 8) qP12_64 pP12_56

private noncomputable def vP12_48 : Nat :=
  sevenBlock! P 4419 35 1 2 48 8 vP12_56

private theorem pP12_48 :
    Dense.pack ((P.drop 48).take 8) 4419 35 1 2 vP12_56 = vP12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_48 : Dense.pack (P.drop 48) 4419 35 1 2 0 = vP12_48 :=
  Dense.suffix (start := 48) (count := 8) qP12_56 pP12_48

private noncomputable def vP12_40 : Nat :=
  sevenBlock! P 4419 35 1 2 40 8 vP12_48

private theorem pP12_40 :
    Dense.pack ((P.drop 40).take 8) 4419 35 1 2 vP12_48 = vP12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_40 : Dense.pack (P.drop 40) 4419 35 1 2 0 = vP12_40 :=
  Dense.suffix (start := 40) (count := 8) qP12_48 pP12_40

private noncomputable def vP12_32 : Nat :=
  sevenBlock! P 4419 35 1 2 32 8 vP12_40

private theorem pP12_32 :
    Dense.pack ((P.drop 32).take 8) 4419 35 1 2 vP12_40 = vP12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_32 : Dense.pack (P.drop 32) 4419 35 1 2 0 = vP12_32 :=
  Dense.suffix (start := 32) (count := 8) qP12_40 pP12_32

private noncomputable def vP12_24 : Nat :=
  sevenBlock! P 4419 35 1 2 24 8 vP12_32

private theorem pP12_24 :
    Dense.pack ((P.drop 24).take 8) 4419 35 1 2 vP12_32 = vP12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_24 : Dense.pack (P.drop 24) 4419 35 1 2 0 = vP12_24 :=
  Dense.suffix (start := 24) (count := 8) qP12_32 pP12_24

private noncomputable def vP12_16 : Nat :=
  sevenBlock! P 4419 35 1 2 16 8 vP12_24

private theorem pP12_16 :
    Dense.pack ((P.drop 16).take 8) 4419 35 1 2 vP12_24 = vP12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_16 : Dense.pack (P.drop 16) 4419 35 1 2 0 = vP12_16 :=
  Dense.suffix (start := 16) (count := 8) qP12_24 pP12_16

private noncomputable def vP12_8 : Nat :=
  sevenBlock! P 4419 35 1 2 8 8 vP12_16

private theorem pP12_8 :
    Dense.pack ((P.drop 8).take 8) 4419 35 1 2 vP12_16 = vP12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_8 : Dense.pack (P.drop 8) 4419 35 1 2 0 = vP12_8 :=
  Dense.suffix (start := 8) (count := 8) qP12_16 pP12_8

private noncomputable def result12 : Nat :=
  sevenBlock! P 4419 35 1 2 0 8 vP12_8

private theorem pP12_0 :
    Dense.pack (P.take 8) 4419 35 1 2 vP12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_0 : Dense.pack P 4419 35 1 2 0 = result12 :=
  Dense.first (count := 8) qP12_8 pP12_0

private noncomputable def vQ12_136 : Nat :=
  sevenBlock! Q 4419 35 1 2 136 7 0

private theorem qQ12_136 : Dense.pack (Q.drop 136) 4419 35 1 2 0 = vQ12_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ12_128 : Nat :=
  sevenBlock! Q 4419 35 1 2 128 8 vQ12_136

private theorem pQ12_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 35 1 2 vQ12_136 = vQ12_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_128 : Dense.pack (Q.drop 128) 4419 35 1 2 0 = vQ12_128 :=
  Dense.suffix (start := 128) (count := 8) qQ12_136 pQ12_128

private noncomputable def vQ12_120 : Nat :=
  sevenBlock! Q 4419 35 1 2 120 8 vQ12_128

private theorem pQ12_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 35 1 2 vQ12_128 = vQ12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_120 : Dense.pack (Q.drop 120) 4419 35 1 2 0 = vQ12_120 :=
  Dense.suffix (start := 120) (count := 8) qQ12_128 pQ12_120

private noncomputable def vQ12_112 : Nat :=
  sevenBlock! Q 4419 35 1 2 112 8 vQ12_120

private theorem pQ12_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 35 1 2 vQ12_120 = vQ12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_112 : Dense.pack (Q.drop 112) 4419 35 1 2 0 = vQ12_112 :=
  Dense.suffix (start := 112) (count := 8) qQ12_120 pQ12_112

private noncomputable def vQ12_104 : Nat :=
  sevenBlock! Q 4419 35 1 2 104 8 vQ12_112

private theorem pQ12_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 35 1 2 vQ12_112 = vQ12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_104 : Dense.pack (Q.drop 104) 4419 35 1 2 0 = vQ12_104 :=
  Dense.suffix (start := 104) (count := 8) qQ12_112 pQ12_104

private noncomputable def vQ12_96 : Nat :=
  sevenBlock! Q 4419 35 1 2 96 8 vQ12_104

private theorem pQ12_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 35 1 2 vQ12_104 = vQ12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_96 : Dense.pack (Q.drop 96) 4419 35 1 2 0 = vQ12_96 :=
  Dense.suffix (start := 96) (count := 8) qQ12_104 pQ12_96

private noncomputable def vQ12_88 : Nat :=
  sevenBlock! Q 4419 35 1 2 88 8 vQ12_96

private theorem pQ12_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 35 1 2 vQ12_96 = vQ12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_88 : Dense.pack (Q.drop 88) 4419 35 1 2 0 = vQ12_88 :=
  Dense.suffix (start := 88) (count := 8) qQ12_96 pQ12_88

private noncomputable def vQ12_80 : Nat :=
  sevenBlock! Q 4419 35 1 2 80 8 vQ12_88

private theorem pQ12_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 35 1 2 vQ12_88 = vQ12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_80 : Dense.pack (Q.drop 80) 4419 35 1 2 0 = vQ12_80 :=
  Dense.suffix (start := 80) (count := 8) qQ12_88 pQ12_80

private noncomputable def vQ12_72 : Nat :=
  sevenBlock! Q 4419 35 1 2 72 8 vQ12_80

private theorem pQ12_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 35 1 2 vQ12_80 = vQ12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_72 : Dense.pack (Q.drop 72) 4419 35 1 2 0 = vQ12_72 :=
  Dense.suffix (start := 72) (count := 8) qQ12_80 pQ12_72

private noncomputable def vQ12_64 : Nat :=
  sevenBlock! Q 4419 35 1 2 64 8 vQ12_72

private theorem pQ12_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 35 1 2 vQ12_72 = vQ12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_64 : Dense.pack (Q.drop 64) 4419 35 1 2 0 = vQ12_64 :=
  Dense.suffix (start := 64) (count := 8) qQ12_72 pQ12_64

private noncomputable def vQ12_56 : Nat :=
  sevenBlock! Q 4419 35 1 2 56 8 vQ12_64

private theorem pQ12_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 35 1 2 vQ12_64 = vQ12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_56 : Dense.pack (Q.drop 56) 4419 35 1 2 0 = vQ12_56 :=
  Dense.suffix (start := 56) (count := 8) qQ12_64 pQ12_56

private noncomputable def vQ12_48 : Nat :=
  sevenBlock! Q 4419 35 1 2 48 8 vQ12_56

private theorem pQ12_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 35 1 2 vQ12_56 = vQ12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_48 : Dense.pack (Q.drop 48) 4419 35 1 2 0 = vQ12_48 :=
  Dense.suffix (start := 48) (count := 8) qQ12_56 pQ12_48

private noncomputable def vQ12_40 : Nat :=
  sevenBlock! Q 4419 35 1 2 40 8 vQ12_48

private theorem pQ12_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 35 1 2 vQ12_48 = vQ12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_40 : Dense.pack (Q.drop 40) 4419 35 1 2 0 = vQ12_40 :=
  Dense.suffix (start := 40) (count := 8) qQ12_48 pQ12_40

private noncomputable def vQ12_32 : Nat :=
  sevenBlock! Q 4419 35 1 2 32 8 vQ12_40

private theorem pQ12_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 35 1 2 vQ12_40 = vQ12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_32 : Dense.pack (Q.drop 32) 4419 35 1 2 0 = vQ12_32 :=
  Dense.suffix (start := 32) (count := 8) qQ12_40 pQ12_32

private noncomputable def vQ12_24 : Nat :=
  sevenBlock! Q 4419 35 1 2 24 8 vQ12_32

private theorem pQ12_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 35 1 2 vQ12_32 = vQ12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_24 : Dense.pack (Q.drop 24) 4419 35 1 2 0 = vQ12_24 :=
  Dense.suffix (start := 24) (count := 8) qQ12_32 pQ12_24

private noncomputable def vQ12_16 : Nat :=
  sevenBlock! Q 4419 35 1 2 16 8 vQ12_24

private theorem pQ12_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 35 1 2 vQ12_24 = vQ12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_16 : Dense.pack (Q.drop 16) 4419 35 1 2 0 = vQ12_16 :=
  Dense.suffix (start := 16) (count := 8) qQ12_24 pQ12_16

private noncomputable def vQ12_8 : Nat :=
  sevenBlock! Q 4419 35 1 2 8 8 vQ12_16

private theorem pQ12_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 35 1 2 vQ12_16 = vQ12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_8 : Dense.pack (Q.drop 8) 4419 35 1 2 0 = vQ12_8 :=
  Dense.suffix (start := 8) (count := 8) qQ12_16 pQ12_8

private theorem pQ12_0 :
    Dense.pack (Q.take 8) 4419 35 1 2 vQ12_8 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_0 : Dense.pack Q 4419 35 1 2 0 = result12 :=
  Dense.first (count := 8) qQ12_8 pQ12_0

private theorem check12 : Dense.widePack P 4419 35 1 2 0 = Dense.widePack Q 4419 35 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP12_0,qQ12_0]

private noncomputable def vP13_136 : Nat :=
  sevenBlock! P 4419 26 1 3 136 7 0

private theorem qP13_136 : Dense.pack (P.drop 136) 4419 26 1 3 0 = vP13_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP13_128 : Nat :=
  sevenBlock! P 4419 26 1 3 128 8 vP13_136

private theorem pP13_128 :
    Dense.pack ((P.drop 128).take 8) 4419 26 1 3 vP13_136 = vP13_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_128 : Dense.pack (P.drop 128) 4419 26 1 3 0 = vP13_128 :=
  Dense.suffix (start := 128) (count := 8) qP13_136 pP13_128

private noncomputable def vP13_120 : Nat :=
  sevenBlock! P 4419 26 1 3 120 8 vP13_128

private theorem pP13_120 :
    Dense.pack ((P.drop 120).take 8) 4419 26 1 3 vP13_128 = vP13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_120 : Dense.pack (P.drop 120) 4419 26 1 3 0 = vP13_120 :=
  Dense.suffix (start := 120) (count := 8) qP13_128 pP13_120

private noncomputable def vP13_112 : Nat :=
  sevenBlock! P 4419 26 1 3 112 8 vP13_120

private theorem pP13_112 :
    Dense.pack ((P.drop 112).take 8) 4419 26 1 3 vP13_120 = vP13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_112 : Dense.pack (P.drop 112) 4419 26 1 3 0 = vP13_112 :=
  Dense.suffix (start := 112) (count := 8) qP13_120 pP13_112

private noncomputable def vP13_104 : Nat :=
  sevenBlock! P 4419 26 1 3 104 8 vP13_112

private theorem pP13_104 :
    Dense.pack ((P.drop 104).take 8) 4419 26 1 3 vP13_112 = vP13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_104 : Dense.pack (P.drop 104) 4419 26 1 3 0 = vP13_104 :=
  Dense.suffix (start := 104) (count := 8) qP13_112 pP13_104

private noncomputable def vP13_96 : Nat :=
  sevenBlock! P 4419 26 1 3 96 8 vP13_104

private theorem pP13_96 :
    Dense.pack ((P.drop 96).take 8) 4419 26 1 3 vP13_104 = vP13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_96 : Dense.pack (P.drop 96) 4419 26 1 3 0 = vP13_96 :=
  Dense.suffix (start := 96) (count := 8) qP13_104 pP13_96

private noncomputable def vP13_88 : Nat :=
  sevenBlock! P 4419 26 1 3 88 8 vP13_96

private theorem pP13_88 :
    Dense.pack ((P.drop 88).take 8) 4419 26 1 3 vP13_96 = vP13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_88 : Dense.pack (P.drop 88) 4419 26 1 3 0 = vP13_88 :=
  Dense.suffix (start := 88) (count := 8) qP13_96 pP13_88

private noncomputable def vP13_80 : Nat :=
  sevenBlock! P 4419 26 1 3 80 8 vP13_88

private theorem pP13_80 :
    Dense.pack ((P.drop 80).take 8) 4419 26 1 3 vP13_88 = vP13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_80 : Dense.pack (P.drop 80) 4419 26 1 3 0 = vP13_80 :=
  Dense.suffix (start := 80) (count := 8) qP13_88 pP13_80

private noncomputable def vP13_72 : Nat :=
  sevenBlock! P 4419 26 1 3 72 8 vP13_80

private theorem pP13_72 :
    Dense.pack ((P.drop 72).take 8) 4419 26 1 3 vP13_80 = vP13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_72 : Dense.pack (P.drop 72) 4419 26 1 3 0 = vP13_72 :=
  Dense.suffix (start := 72) (count := 8) qP13_80 pP13_72

private noncomputable def vP13_64 : Nat :=
  sevenBlock! P 4419 26 1 3 64 8 vP13_72

private theorem pP13_64 :
    Dense.pack ((P.drop 64).take 8) 4419 26 1 3 vP13_72 = vP13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_64 : Dense.pack (P.drop 64) 4419 26 1 3 0 = vP13_64 :=
  Dense.suffix (start := 64) (count := 8) qP13_72 pP13_64

private noncomputable def vP13_56 : Nat :=
  sevenBlock! P 4419 26 1 3 56 8 vP13_64

private theorem pP13_56 :
    Dense.pack ((P.drop 56).take 8) 4419 26 1 3 vP13_64 = vP13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_56 : Dense.pack (P.drop 56) 4419 26 1 3 0 = vP13_56 :=
  Dense.suffix (start := 56) (count := 8) qP13_64 pP13_56

private noncomputable def vP13_48 : Nat :=
  sevenBlock! P 4419 26 1 3 48 8 vP13_56

private theorem pP13_48 :
    Dense.pack ((P.drop 48).take 8) 4419 26 1 3 vP13_56 = vP13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_48 : Dense.pack (P.drop 48) 4419 26 1 3 0 = vP13_48 :=
  Dense.suffix (start := 48) (count := 8) qP13_56 pP13_48

private noncomputable def vP13_40 : Nat :=
  sevenBlock! P 4419 26 1 3 40 8 vP13_48

private theorem pP13_40 :
    Dense.pack ((P.drop 40).take 8) 4419 26 1 3 vP13_48 = vP13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_40 : Dense.pack (P.drop 40) 4419 26 1 3 0 = vP13_40 :=
  Dense.suffix (start := 40) (count := 8) qP13_48 pP13_40

private noncomputable def vP13_32 : Nat :=
  sevenBlock! P 4419 26 1 3 32 8 vP13_40

private theorem pP13_32 :
    Dense.pack ((P.drop 32).take 8) 4419 26 1 3 vP13_40 = vP13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_32 : Dense.pack (P.drop 32) 4419 26 1 3 0 = vP13_32 :=
  Dense.suffix (start := 32) (count := 8) qP13_40 pP13_32

private noncomputable def vP13_24 : Nat :=
  sevenBlock! P 4419 26 1 3 24 8 vP13_32

private theorem pP13_24 :
    Dense.pack ((P.drop 24).take 8) 4419 26 1 3 vP13_32 = vP13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_24 : Dense.pack (P.drop 24) 4419 26 1 3 0 = vP13_24 :=
  Dense.suffix (start := 24) (count := 8) qP13_32 pP13_24

private noncomputable def vP13_16 : Nat :=
  sevenBlock! P 4419 26 1 3 16 8 vP13_24

private theorem pP13_16 :
    Dense.pack ((P.drop 16).take 8) 4419 26 1 3 vP13_24 = vP13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_16 : Dense.pack (P.drop 16) 4419 26 1 3 0 = vP13_16 :=
  Dense.suffix (start := 16) (count := 8) qP13_24 pP13_16

private noncomputable def vP13_8 : Nat :=
  sevenBlock! P 4419 26 1 3 8 8 vP13_16

private theorem pP13_8 :
    Dense.pack ((P.drop 8).take 8) 4419 26 1 3 vP13_16 = vP13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_8 : Dense.pack (P.drop 8) 4419 26 1 3 0 = vP13_8 :=
  Dense.suffix (start := 8) (count := 8) qP13_16 pP13_8

private noncomputable def result13 : Nat :=
  sevenBlock! P 4419 26 1 3 0 8 vP13_8

private theorem pP13_0 :
    Dense.pack (P.take 8) 4419 26 1 3 vP13_8 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_0 : Dense.pack P 4419 26 1 3 0 = result13 :=
  Dense.first (count := 8) qP13_8 pP13_0

private noncomputable def vQ13_136 : Nat :=
  sevenBlock! Q 4419 26 1 3 136 7 0

private theorem qQ13_136 : Dense.pack (Q.drop 136) 4419 26 1 3 0 = vQ13_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ13_128 : Nat :=
  sevenBlock! Q 4419 26 1 3 128 8 vQ13_136

private theorem pQ13_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 26 1 3 vQ13_136 = vQ13_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_128 : Dense.pack (Q.drop 128) 4419 26 1 3 0 = vQ13_128 :=
  Dense.suffix (start := 128) (count := 8) qQ13_136 pQ13_128

private noncomputable def vQ13_120 : Nat :=
  sevenBlock! Q 4419 26 1 3 120 8 vQ13_128

private theorem pQ13_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 26 1 3 vQ13_128 = vQ13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_120 : Dense.pack (Q.drop 120) 4419 26 1 3 0 = vQ13_120 :=
  Dense.suffix (start := 120) (count := 8) qQ13_128 pQ13_120

private noncomputable def vQ13_112 : Nat :=
  sevenBlock! Q 4419 26 1 3 112 8 vQ13_120

private theorem pQ13_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 26 1 3 vQ13_120 = vQ13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_112 : Dense.pack (Q.drop 112) 4419 26 1 3 0 = vQ13_112 :=
  Dense.suffix (start := 112) (count := 8) qQ13_120 pQ13_112

private noncomputable def vQ13_104 : Nat :=
  sevenBlock! Q 4419 26 1 3 104 8 vQ13_112

private theorem pQ13_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 26 1 3 vQ13_112 = vQ13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_104 : Dense.pack (Q.drop 104) 4419 26 1 3 0 = vQ13_104 :=
  Dense.suffix (start := 104) (count := 8) qQ13_112 pQ13_104

private noncomputable def vQ13_96 : Nat :=
  sevenBlock! Q 4419 26 1 3 96 8 vQ13_104

private theorem pQ13_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 26 1 3 vQ13_104 = vQ13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_96 : Dense.pack (Q.drop 96) 4419 26 1 3 0 = vQ13_96 :=
  Dense.suffix (start := 96) (count := 8) qQ13_104 pQ13_96

private noncomputable def vQ13_88 : Nat :=
  sevenBlock! Q 4419 26 1 3 88 8 vQ13_96

private theorem pQ13_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 26 1 3 vQ13_96 = vQ13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_88 : Dense.pack (Q.drop 88) 4419 26 1 3 0 = vQ13_88 :=
  Dense.suffix (start := 88) (count := 8) qQ13_96 pQ13_88

private noncomputable def vQ13_80 : Nat :=
  sevenBlock! Q 4419 26 1 3 80 8 vQ13_88

private theorem pQ13_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 26 1 3 vQ13_88 = vQ13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_80 : Dense.pack (Q.drop 80) 4419 26 1 3 0 = vQ13_80 :=
  Dense.suffix (start := 80) (count := 8) qQ13_88 pQ13_80

private noncomputable def vQ13_72 : Nat :=
  sevenBlock! Q 4419 26 1 3 72 8 vQ13_80

private theorem pQ13_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 26 1 3 vQ13_80 = vQ13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_72 : Dense.pack (Q.drop 72) 4419 26 1 3 0 = vQ13_72 :=
  Dense.suffix (start := 72) (count := 8) qQ13_80 pQ13_72

private noncomputable def vQ13_64 : Nat :=
  sevenBlock! Q 4419 26 1 3 64 8 vQ13_72

private theorem pQ13_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 26 1 3 vQ13_72 = vQ13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_64 : Dense.pack (Q.drop 64) 4419 26 1 3 0 = vQ13_64 :=
  Dense.suffix (start := 64) (count := 8) qQ13_72 pQ13_64

private noncomputable def vQ13_56 : Nat :=
  sevenBlock! Q 4419 26 1 3 56 8 vQ13_64

private theorem pQ13_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 26 1 3 vQ13_64 = vQ13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_56 : Dense.pack (Q.drop 56) 4419 26 1 3 0 = vQ13_56 :=
  Dense.suffix (start := 56) (count := 8) qQ13_64 pQ13_56

private noncomputable def vQ13_48 : Nat :=
  sevenBlock! Q 4419 26 1 3 48 8 vQ13_56

private theorem pQ13_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 26 1 3 vQ13_56 = vQ13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_48 : Dense.pack (Q.drop 48) 4419 26 1 3 0 = vQ13_48 :=
  Dense.suffix (start := 48) (count := 8) qQ13_56 pQ13_48

private noncomputable def vQ13_40 : Nat :=
  sevenBlock! Q 4419 26 1 3 40 8 vQ13_48

private theorem pQ13_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 26 1 3 vQ13_48 = vQ13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_40 : Dense.pack (Q.drop 40) 4419 26 1 3 0 = vQ13_40 :=
  Dense.suffix (start := 40) (count := 8) qQ13_48 pQ13_40

private noncomputable def vQ13_32 : Nat :=
  sevenBlock! Q 4419 26 1 3 32 8 vQ13_40

private theorem pQ13_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 26 1 3 vQ13_40 = vQ13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_32 : Dense.pack (Q.drop 32) 4419 26 1 3 0 = vQ13_32 :=
  Dense.suffix (start := 32) (count := 8) qQ13_40 pQ13_32

private noncomputable def vQ13_24 : Nat :=
  sevenBlock! Q 4419 26 1 3 24 8 vQ13_32

private theorem pQ13_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 26 1 3 vQ13_32 = vQ13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_24 : Dense.pack (Q.drop 24) 4419 26 1 3 0 = vQ13_24 :=
  Dense.suffix (start := 24) (count := 8) qQ13_32 pQ13_24

private noncomputable def vQ13_16 : Nat :=
  sevenBlock! Q 4419 26 1 3 16 8 vQ13_24

private theorem pQ13_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 26 1 3 vQ13_24 = vQ13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_16 : Dense.pack (Q.drop 16) 4419 26 1 3 0 = vQ13_16 :=
  Dense.suffix (start := 16) (count := 8) qQ13_24 pQ13_16

private noncomputable def vQ13_8 : Nat :=
  sevenBlock! Q 4419 26 1 3 8 8 vQ13_16

private theorem pQ13_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 26 1 3 vQ13_16 = vQ13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_8 : Dense.pack (Q.drop 8) 4419 26 1 3 0 = vQ13_8 :=
  Dense.suffix (start := 8) (count := 8) qQ13_16 pQ13_8

private theorem pQ13_0 :
    Dense.pack (Q.take 8) 4419 26 1 3 vQ13_8 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_0 : Dense.pack Q 4419 26 1 3 0 = result13 :=
  Dense.first (count := 8) qQ13_8 pQ13_0

private theorem check13 : Dense.widePack P 4419 26 1 3 0 = Dense.widePack Q 4419 26 1 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP13_0,qQ13_0]

private noncomputable def vP14_136 : Nat :=
  sevenBlock! P 4419 28 1 4 136 7 0

private theorem qP14_136 : Dense.pack (P.drop 136) 4419 28 1 4 0 = vP14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP14_128 : Nat :=
  sevenBlock! P 4419 28 1 4 128 8 vP14_136

private theorem pP14_128 :
    Dense.pack ((P.drop 128).take 8) 4419 28 1 4 vP14_136 = vP14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_128 : Dense.pack (P.drop 128) 4419 28 1 4 0 = vP14_128 :=
  Dense.suffix (start := 128) (count := 8) qP14_136 pP14_128

private noncomputable def vP14_120 : Nat :=
  sevenBlock! P 4419 28 1 4 120 8 vP14_128

private theorem pP14_120 :
    Dense.pack ((P.drop 120).take 8) 4419 28 1 4 vP14_128 = vP14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_120 : Dense.pack (P.drop 120) 4419 28 1 4 0 = vP14_120 :=
  Dense.suffix (start := 120) (count := 8) qP14_128 pP14_120

private noncomputable def vP14_112 : Nat :=
  sevenBlock! P 4419 28 1 4 112 8 vP14_120

private theorem pP14_112 :
    Dense.pack ((P.drop 112).take 8) 4419 28 1 4 vP14_120 = vP14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_112 : Dense.pack (P.drop 112) 4419 28 1 4 0 = vP14_112 :=
  Dense.suffix (start := 112) (count := 8) qP14_120 pP14_112

private noncomputable def vP14_104 : Nat :=
  sevenBlock! P 4419 28 1 4 104 8 vP14_112

private theorem pP14_104 :
    Dense.pack ((P.drop 104).take 8) 4419 28 1 4 vP14_112 = vP14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_104 : Dense.pack (P.drop 104) 4419 28 1 4 0 = vP14_104 :=
  Dense.suffix (start := 104) (count := 8) qP14_112 pP14_104

private noncomputable def vP14_96 : Nat :=
  sevenBlock! P 4419 28 1 4 96 8 vP14_104

private theorem pP14_96 :
    Dense.pack ((P.drop 96).take 8) 4419 28 1 4 vP14_104 = vP14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_96 : Dense.pack (P.drop 96) 4419 28 1 4 0 = vP14_96 :=
  Dense.suffix (start := 96) (count := 8) qP14_104 pP14_96

private noncomputable def vP14_88 : Nat :=
  sevenBlock! P 4419 28 1 4 88 8 vP14_96

private theorem pP14_88 :
    Dense.pack ((P.drop 88).take 8) 4419 28 1 4 vP14_96 = vP14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_88 : Dense.pack (P.drop 88) 4419 28 1 4 0 = vP14_88 :=
  Dense.suffix (start := 88) (count := 8) qP14_96 pP14_88

private noncomputable def vP14_80 : Nat :=
  sevenBlock! P 4419 28 1 4 80 8 vP14_88

private theorem pP14_80 :
    Dense.pack ((P.drop 80).take 8) 4419 28 1 4 vP14_88 = vP14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_80 : Dense.pack (P.drop 80) 4419 28 1 4 0 = vP14_80 :=
  Dense.suffix (start := 80) (count := 8) qP14_88 pP14_80

private noncomputable def vP14_72 : Nat :=
  sevenBlock! P 4419 28 1 4 72 8 vP14_80

private theorem pP14_72 :
    Dense.pack ((P.drop 72).take 8) 4419 28 1 4 vP14_80 = vP14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_72 : Dense.pack (P.drop 72) 4419 28 1 4 0 = vP14_72 :=
  Dense.suffix (start := 72) (count := 8) qP14_80 pP14_72

private noncomputable def vP14_64 : Nat :=
  sevenBlock! P 4419 28 1 4 64 8 vP14_72

private theorem pP14_64 :
    Dense.pack ((P.drop 64).take 8) 4419 28 1 4 vP14_72 = vP14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_64 : Dense.pack (P.drop 64) 4419 28 1 4 0 = vP14_64 :=
  Dense.suffix (start := 64) (count := 8) qP14_72 pP14_64

private noncomputable def vP14_56 : Nat :=
  sevenBlock! P 4419 28 1 4 56 8 vP14_64

private theorem pP14_56 :
    Dense.pack ((P.drop 56).take 8) 4419 28 1 4 vP14_64 = vP14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_56 : Dense.pack (P.drop 56) 4419 28 1 4 0 = vP14_56 :=
  Dense.suffix (start := 56) (count := 8) qP14_64 pP14_56

private noncomputable def vP14_48 : Nat :=
  sevenBlock! P 4419 28 1 4 48 8 vP14_56

private theorem pP14_48 :
    Dense.pack ((P.drop 48).take 8) 4419 28 1 4 vP14_56 = vP14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_48 : Dense.pack (P.drop 48) 4419 28 1 4 0 = vP14_48 :=
  Dense.suffix (start := 48) (count := 8) qP14_56 pP14_48

private noncomputable def vP14_40 : Nat :=
  sevenBlock! P 4419 28 1 4 40 8 vP14_48

private theorem pP14_40 :
    Dense.pack ((P.drop 40).take 8) 4419 28 1 4 vP14_48 = vP14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_40 : Dense.pack (P.drop 40) 4419 28 1 4 0 = vP14_40 :=
  Dense.suffix (start := 40) (count := 8) qP14_48 pP14_40

private noncomputable def vP14_32 : Nat :=
  sevenBlock! P 4419 28 1 4 32 8 vP14_40

private theorem pP14_32 :
    Dense.pack ((P.drop 32).take 8) 4419 28 1 4 vP14_40 = vP14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_32 : Dense.pack (P.drop 32) 4419 28 1 4 0 = vP14_32 :=
  Dense.suffix (start := 32) (count := 8) qP14_40 pP14_32

private noncomputable def vP14_24 : Nat :=
  sevenBlock! P 4419 28 1 4 24 8 vP14_32

private theorem pP14_24 :
    Dense.pack ((P.drop 24).take 8) 4419 28 1 4 vP14_32 = vP14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_24 : Dense.pack (P.drop 24) 4419 28 1 4 0 = vP14_24 :=
  Dense.suffix (start := 24) (count := 8) qP14_32 pP14_24

private noncomputable def vP14_16 : Nat :=
  sevenBlock! P 4419 28 1 4 16 8 vP14_24

private theorem pP14_16 :
    Dense.pack ((P.drop 16).take 8) 4419 28 1 4 vP14_24 = vP14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_16 : Dense.pack (P.drop 16) 4419 28 1 4 0 = vP14_16 :=
  Dense.suffix (start := 16) (count := 8) qP14_24 pP14_16

private noncomputable def vP14_8 : Nat :=
  sevenBlock! P 4419 28 1 4 8 8 vP14_16

private theorem pP14_8 :
    Dense.pack ((P.drop 8).take 8) 4419 28 1 4 vP14_16 = vP14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_8 : Dense.pack (P.drop 8) 4419 28 1 4 0 = vP14_8 :=
  Dense.suffix (start := 8) (count := 8) qP14_16 pP14_8

private noncomputable def result14 : Nat :=
  sevenBlock! P 4419 28 1 4 0 8 vP14_8

private theorem pP14_0 :
    Dense.pack (P.take 8) 4419 28 1 4 vP14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_0 : Dense.pack P 4419 28 1 4 0 = result14 :=
  Dense.first (count := 8) qP14_8 pP14_0

private noncomputable def vQ14_136 : Nat :=
  sevenBlock! Q 4419 28 1 4 136 7 0

private theorem qQ14_136 : Dense.pack (Q.drop 136) 4419 28 1 4 0 = vQ14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ14_128 : Nat :=
  sevenBlock! Q 4419 28 1 4 128 8 vQ14_136

private theorem pQ14_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 28 1 4 vQ14_136 = vQ14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_128 : Dense.pack (Q.drop 128) 4419 28 1 4 0 = vQ14_128 :=
  Dense.suffix (start := 128) (count := 8) qQ14_136 pQ14_128

private noncomputable def vQ14_120 : Nat :=
  sevenBlock! Q 4419 28 1 4 120 8 vQ14_128

private theorem pQ14_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 28 1 4 vQ14_128 = vQ14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_120 : Dense.pack (Q.drop 120) 4419 28 1 4 0 = vQ14_120 :=
  Dense.suffix (start := 120) (count := 8) qQ14_128 pQ14_120

private noncomputable def vQ14_112 : Nat :=
  sevenBlock! Q 4419 28 1 4 112 8 vQ14_120

private theorem pQ14_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 28 1 4 vQ14_120 = vQ14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_112 : Dense.pack (Q.drop 112) 4419 28 1 4 0 = vQ14_112 :=
  Dense.suffix (start := 112) (count := 8) qQ14_120 pQ14_112

private noncomputable def vQ14_104 : Nat :=
  sevenBlock! Q 4419 28 1 4 104 8 vQ14_112

private theorem pQ14_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 28 1 4 vQ14_112 = vQ14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_104 : Dense.pack (Q.drop 104) 4419 28 1 4 0 = vQ14_104 :=
  Dense.suffix (start := 104) (count := 8) qQ14_112 pQ14_104

private noncomputable def vQ14_96 : Nat :=
  sevenBlock! Q 4419 28 1 4 96 8 vQ14_104

private theorem pQ14_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 28 1 4 vQ14_104 = vQ14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_96 : Dense.pack (Q.drop 96) 4419 28 1 4 0 = vQ14_96 :=
  Dense.suffix (start := 96) (count := 8) qQ14_104 pQ14_96

private noncomputable def vQ14_88 : Nat :=
  sevenBlock! Q 4419 28 1 4 88 8 vQ14_96

private theorem pQ14_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 28 1 4 vQ14_96 = vQ14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_88 : Dense.pack (Q.drop 88) 4419 28 1 4 0 = vQ14_88 :=
  Dense.suffix (start := 88) (count := 8) qQ14_96 pQ14_88

private noncomputable def vQ14_80 : Nat :=
  sevenBlock! Q 4419 28 1 4 80 8 vQ14_88

private theorem pQ14_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 28 1 4 vQ14_88 = vQ14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_80 : Dense.pack (Q.drop 80) 4419 28 1 4 0 = vQ14_80 :=
  Dense.suffix (start := 80) (count := 8) qQ14_88 pQ14_80

private noncomputable def vQ14_72 : Nat :=
  sevenBlock! Q 4419 28 1 4 72 8 vQ14_80

private theorem pQ14_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 28 1 4 vQ14_80 = vQ14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_72 : Dense.pack (Q.drop 72) 4419 28 1 4 0 = vQ14_72 :=
  Dense.suffix (start := 72) (count := 8) qQ14_80 pQ14_72

private noncomputable def vQ14_64 : Nat :=
  sevenBlock! Q 4419 28 1 4 64 8 vQ14_72

private theorem pQ14_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 28 1 4 vQ14_72 = vQ14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_64 : Dense.pack (Q.drop 64) 4419 28 1 4 0 = vQ14_64 :=
  Dense.suffix (start := 64) (count := 8) qQ14_72 pQ14_64

private noncomputable def vQ14_56 : Nat :=
  sevenBlock! Q 4419 28 1 4 56 8 vQ14_64

private theorem pQ14_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 28 1 4 vQ14_64 = vQ14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_56 : Dense.pack (Q.drop 56) 4419 28 1 4 0 = vQ14_56 :=
  Dense.suffix (start := 56) (count := 8) qQ14_64 pQ14_56

private noncomputable def vQ14_48 : Nat :=
  sevenBlock! Q 4419 28 1 4 48 8 vQ14_56

private theorem pQ14_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 28 1 4 vQ14_56 = vQ14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_48 : Dense.pack (Q.drop 48) 4419 28 1 4 0 = vQ14_48 :=
  Dense.suffix (start := 48) (count := 8) qQ14_56 pQ14_48

private noncomputable def vQ14_40 : Nat :=
  sevenBlock! Q 4419 28 1 4 40 8 vQ14_48

private theorem pQ14_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 28 1 4 vQ14_48 = vQ14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_40 : Dense.pack (Q.drop 40) 4419 28 1 4 0 = vQ14_40 :=
  Dense.suffix (start := 40) (count := 8) qQ14_48 pQ14_40

private noncomputable def vQ14_32 : Nat :=
  sevenBlock! Q 4419 28 1 4 32 8 vQ14_40

private theorem pQ14_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 28 1 4 vQ14_40 = vQ14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_32 : Dense.pack (Q.drop 32) 4419 28 1 4 0 = vQ14_32 :=
  Dense.suffix (start := 32) (count := 8) qQ14_40 pQ14_32

private noncomputable def vQ14_24 : Nat :=
  sevenBlock! Q 4419 28 1 4 24 8 vQ14_32

private theorem pQ14_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 28 1 4 vQ14_32 = vQ14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_24 : Dense.pack (Q.drop 24) 4419 28 1 4 0 = vQ14_24 :=
  Dense.suffix (start := 24) (count := 8) qQ14_32 pQ14_24

private noncomputable def vQ14_16 : Nat :=
  sevenBlock! Q 4419 28 1 4 16 8 vQ14_24

private theorem pQ14_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 28 1 4 vQ14_24 = vQ14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_16 : Dense.pack (Q.drop 16) 4419 28 1 4 0 = vQ14_16 :=
  Dense.suffix (start := 16) (count := 8) qQ14_24 pQ14_16

private noncomputable def vQ14_8 : Nat :=
  sevenBlock! Q 4419 28 1 4 8 8 vQ14_16

private theorem pQ14_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 28 1 4 vQ14_16 = vQ14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_8 : Dense.pack (Q.drop 8) 4419 28 1 4 0 = vQ14_8 :=
  Dense.suffix (start := 8) (count := 8) qQ14_16 pQ14_8

private theorem pQ14_0 :
    Dense.pack (Q.take 8) 4419 28 1 4 vQ14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_0 : Dense.pack Q 4419 28 1 4 0 = result14 :=
  Dense.first (count := 8) qQ14_8 pQ14_0

private theorem check14 : Dense.widePack P 4419 28 1 4 0 = Dense.widePack Q 4419 28 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP14_0,qQ14_0]

private theorem check15 : Dense.widePack P 4419 3 1 5 0 = Dense.widePack Q 4419 3 1 5 0 := by
  decide +kernel

private theorem check16 : Dense.widePack P 4419 9 1 6 0 = Dense.widePack Q 4419 9 1 6 0 := by
  decide +kernel

theorem rowB1 : Signed.testRow P Q 4419 m axis 1 = true := by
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
  · exact Or.inr check16

end Erdos699.Peaks.Eight.Ord6210.P142
