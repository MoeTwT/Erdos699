module

public import Erdos699.EightOrd6210Poly142BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinates 5 through 7 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.P142
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP50_132 : Nat :=
  sevenBlock! P 4419 16 5 0 132 11 0

private theorem qP50_132 : Dense.pack (P.drop 132) 4419 16 5 0 0 = vP50_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP50_120 : Nat :=
  sevenBlock! P 4419 16 5 0 120 12 vP50_132

private theorem pP50_120 :
    Dense.pack ((P.drop 120).take 12) 4419 16 5 0 vP50_132 = vP50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_120 : Dense.pack (P.drop 120) 4419 16 5 0 0 = vP50_120 :=
  Dense.suffix (start := 120) (count := 12) qP50_132 pP50_120

private noncomputable def vP50_108 : Nat :=
  sevenBlock! P 4419 16 5 0 108 12 vP50_120

private theorem pP50_108 :
    Dense.pack ((P.drop 108).take 12) 4419 16 5 0 vP50_120 = vP50_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_108 : Dense.pack (P.drop 108) 4419 16 5 0 0 = vP50_108 :=
  Dense.suffix (start := 108) (count := 12) qP50_120 pP50_108

private noncomputable def vP50_96 : Nat :=
  sevenBlock! P 4419 16 5 0 96 12 vP50_108

private theorem pP50_96 :
    Dense.pack ((P.drop 96).take 12) 4419 16 5 0 vP50_108 = vP50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_96 : Dense.pack (P.drop 96) 4419 16 5 0 0 = vP50_96 :=
  Dense.suffix (start := 96) (count := 12) qP50_108 pP50_96

private noncomputable def vP50_84 : Nat :=
  sevenBlock! P 4419 16 5 0 84 12 vP50_96

private theorem pP50_84 :
    Dense.pack ((P.drop 84).take 12) 4419 16 5 0 vP50_96 = vP50_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_84 : Dense.pack (P.drop 84) 4419 16 5 0 0 = vP50_84 :=
  Dense.suffix (start := 84) (count := 12) qP50_96 pP50_84

private noncomputable def vP50_72 : Nat :=
  sevenBlock! P 4419 16 5 0 72 12 vP50_84

private theorem pP50_72 :
    Dense.pack ((P.drop 72).take 12) 4419 16 5 0 vP50_84 = vP50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_72 : Dense.pack (P.drop 72) 4419 16 5 0 0 = vP50_72 :=
  Dense.suffix (start := 72) (count := 12) qP50_84 pP50_72

private noncomputable def vP50_60 : Nat :=
  sevenBlock! P 4419 16 5 0 60 12 vP50_72

private theorem pP50_60 :
    Dense.pack ((P.drop 60).take 12) 4419 16 5 0 vP50_72 = vP50_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_60 : Dense.pack (P.drop 60) 4419 16 5 0 0 = vP50_60 :=
  Dense.suffix (start := 60) (count := 12) qP50_72 pP50_60

private noncomputable def vP50_48 : Nat :=
  sevenBlock! P 4419 16 5 0 48 12 vP50_60

private theorem pP50_48 :
    Dense.pack ((P.drop 48).take 12) 4419 16 5 0 vP50_60 = vP50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_48 : Dense.pack (P.drop 48) 4419 16 5 0 0 = vP50_48 :=
  Dense.suffix (start := 48) (count := 12) qP50_60 pP50_48

private noncomputable def vP50_36 : Nat :=
  sevenBlock! P 4419 16 5 0 36 12 vP50_48

private theorem pP50_36 :
    Dense.pack ((P.drop 36).take 12) 4419 16 5 0 vP50_48 = vP50_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_36 : Dense.pack (P.drop 36) 4419 16 5 0 0 = vP50_36 :=
  Dense.suffix (start := 36) (count := 12) qP50_48 pP50_36

private noncomputable def vP50_24 : Nat :=
  sevenBlock! P 4419 16 5 0 24 12 vP50_36

private theorem pP50_24 :
    Dense.pack ((P.drop 24).take 12) 4419 16 5 0 vP50_36 = vP50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_24 : Dense.pack (P.drop 24) 4419 16 5 0 0 = vP50_24 :=
  Dense.suffix (start := 24) (count := 12) qP50_36 pP50_24

private noncomputable def vP50_12 : Nat :=
  sevenBlock! P 4419 16 5 0 12 12 vP50_24

private theorem pP50_12 :
    Dense.pack ((P.drop 12).take 12) 4419 16 5 0 vP50_24 = vP50_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_12 : Dense.pack (P.drop 12) 4419 16 5 0 0 = vP50_12 :=
  Dense.suffix (start := 12) (count := 12) qP50_24 pP50_12

private noncomputable def result50 : Nat :=
  sevenBlock! P 4419 16 5 0 0 12 vP50_12

private theorem pP50_0 :
    Dense.pack (P.take 12) 4419 16 5 0 vP50_12 = result50 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_0 : Dense.pack P 4419 16 5 0 0 = result50 :=
  Dense.first (count := 12) qP50_12 pP50_0

private noncomputable def vQ50_132 : Nat :=
  sevenBlock! Q 4419 16 5 0 132 11 0

private theorem qQ50_132 : Dense.pack (Q.drop 132) 4419 16 5 0 0 = vQ50_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ50_120 : Nat :=
  sevenBlock! Q 4419 16 5 0 120 12 vQ50_132

private theorem pQ50_120 :
    Dense.pack ((Q.drop 120).take 12) 4419 16 5 0 vQ50_132 = vQ50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_120 : Dense.pack (Q.drop 120) 4419 16 5 0 0 = vQ50_120 :=
  Dense.suffix (start := 120) (count := 12) qQ50_132 pQ50_120

private noncomputable def vQ50_108 : Nat :=
  sevenBlock! Q 4419 16 5 0 108 12 vQ50_120

private theorem pQ50_108 :
    Dense.pack ((Q.drop 108).take 12) 4419 16 5 0 vQ50_120 = vQ50_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_108 : Dense.pack (Q.drop 108) 4419 16 5 0 0 = vQ50_108 :=
  Dense.suffix (start := 108) (count := 12) qQ50_120 pQ50_108

private noncomputable def vQ50_96 : Nat :=
  sevenBlock! Q 4419 16 5 0 96 12 vQ50_108

private theorem pQ50_96 :
    Dense.pack ((Q.drop 96).take 12) 4419 16 5 0 vQ50_108 = vQ50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_96 : Dense.pack (Q.drop 96) 4419 16 5 0 0 = vQ50_96 :=
  Dense.suffix (start := 96) (count := 12) qQ50_108 pQ50_96

private noncomputable def vQ50_84 : Nat :=
  sevenBlock! Q 4419 16 5 0 84 12 vQ50_96

private theorem pQ50_84 :
    Dense.pack ((Q.drop 84).take 12) 4419 16 5 0 vQ50_96 = vQ50_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_84 : Dense.pack (Q.drop 84) 4419 16 5 0 0 = vQ50_84 :=
  Dense.suffix (start := 84) (count := 12) qQ50_96 pQ50_84

private noncomputable def vQ50_72 : Nat :=
  sevenBlock! Q 4419 16 5 0 72 12 vQ50_84

private theorem pQ50_72 :
    Dense.pack ((Q.drop 72).take 12) 4419 16 5 0 vQ50_84 = vQ50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_72 : Dense.pack (Q.drop 72) 4419 16 5 0 0 = vQ50_72 :=
  Dense.suffix (start := 72) (count := 12) qQ50_84 pQ50_72

private noncomputable def vQ50_60 : Nat :=
  sevenBlock! Q 4419 16 5 0 60 12 vQ50_72

private theorem pQ50_60 :
    Dense.pack ((Q.drop 60).take 12) 4419 16 5 0 vQ50_72 = vQ50_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_60 : Dense.pack (Q.drop 60) 4419 16 5 0 0 = vQ50_60 :=
  Dense.suffix (start := 60) (count := 12) qQ50_72 pQ50_60

private noncomputable def vQ50_48 : Nat :=
  sevenBlock! Q 4419 16 5 0 48 12 vQ50_60

private theorem pQ50_48 :
    Dense.pack ((Q.drop 48).take 12) 4419 16 5 0 vQ50_60 = vQ50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_48 : Dense.pack (Q.drop 48) 4419 16 5 0 0 = vQ50_48 :=
  Dense.suffix (start := 48) (count := 12) qQ50_60 pQ50_48

private noncomputable def vQ50_36 : Nat :=
  sevenBlock! Q 4419 16 5 0 36 12 vQ50_48

private theorem pQ50_36 :
    Dense.pack ((Q.drop 36).take 12) 4419 16 5 0 vQ50_48 = vQ50_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_36 : Dense.pack (Q.drop 36) 4419 16 5 0 0 = vQ50_36 :=
  Dense.suffix (start := 36) (count := 12) qQ50_48 pQ50_36

private noncomputable def vQ50_24 : Nat :=
  sevenBlock! Q 4419 16 5 0 24 12 vQ50_36

private theorem pQ50_24 :
    Dense.pack ((Q.drop 24).take 12) 4419 16 5 0 vQ50_36 = vQ50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_24 : Dense.pack (Q.drop 24) 4419 16 5 0 0 = vQ50_24 :=
  Dense.suffix (start := 24) (count := 12) qQ50_36 pQ50_24

private noncomputable def vQ50_12 : Nat :=
  sevenBlock! Q 4419 16 5 0 12 12 vQ50_24

private theorem pQ50_12 :
    Dense.pack ((Q.drop 12).take 12) 4419 16 5 0 vQ50_24 = vQ50_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_12 : Dense.pack (Q.drop 12) 4419 16 5 0 0 = vQ50_12 :=
  Dense.suffix (start := 12) (count := 12) qQ50_24 pQ50_12

private theorem pQ50_0 :
    Dense.pack (Q.take 12) 4419 16 5 0 vQ50_12 = result50 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_0 : Dense.pack Q 4419 16 5 0 0 = result50 :=
  Dense.first (count := 12) qQ50_12 pQ50_0

private theorem check50 : Dense.widePack P 4419 16 5 0 0 = Dense.widePack Q 4419 16 5 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP50_0,qQ50_0]

private theorem check51 : Dense.widePack P 4419 3 5 1 0 = Dense.widePack Q 4419 3 5 1 0 := by
  decide +kernel

private noncomputable def vP52_136 : Nat :=
  sevenBlock! P 4419 24 5 2 136 7 0

private theorem qP52_136 : Dense.pack (P.drop 136) 4419 24 5 2 0 = vP52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP52_128 : Nat :=
  sevenBlock! P 4419 24 5 2 128 8 vP52_136

private theorem pP52_128 :
    Dense.pack ((P.drop 128).take 8) 4419 24 5 2 vP52_136 = vP52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_128 : Dense.pack (P.drop 128) 4419 24 5 2 0 = vP52_128 :=
  Dense.suffix (start := 128) (count := 8) qP52_136 pP52_128

private noncomputable def vP52_120 : Nat :=
  sevenBlock! P 4419 24 5 2 120 8 vP52_128

private theorem pP52_120 :
    Dense.pack ((P.drop 120).take 8) 4419 24 5 2 vP52_128 = vP52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_120 : Dense.pack (P.drop 120) 4419 24 5 2 0 = vP52_120 :=
  Dense.suffix (start := 120) (count := 8) qP52_128 pP52_120

private noncomputable def vP52_112 : Nat :=
  sevenBlock! P 4419 24 5 2 112 8 vP52_120

private theorem pP52_112 :
    Dense.pack ((P.drop 112).take 8) 4419 24 5 2 vP52_120 = vP52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_112 : Dense.pack (P.drop 112) 4419 24 5 2 0 = vP52_112 :=
  Dense.suffix (start := 112) (count := 8) qP52_120 pP52_112

private noncomputable def vP52_104 : Nat :=
  sevenBlock! P 4419 24 5 2 104 8 vP52_112

private theorem pP52_104 :
    Dense.pack ((P.drop 104).take 8) 4419 24 5 2 vP52_112 = vP52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_104 : Dense.pack (P.drop 104) 4419 24 5 2 0 = vP52_104 :=
  Dense.suffix (start := 104) (count := 8) qP52_112 pP52_104

private noncomputable def vP52_96 : Nat :=
  sevenBlock! P 4419 24 5 2 96 8 vP52_104

private theorem pP52_96 :
    Dense.pack ((P.drop 96).take 8) 4419 24 5 2 vP52_104 = vP52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_96 : Dense.pack (P.drop 96) 4419 24 5 2 0 = vP52_96 :=
  Dense.suffix (start := 96) (count := 8) qP52_104 pP52_96

private noncomputable def vP52_88 : Nat :=
  sevenBlock! P 4419 24 5 2 88 8 vP52_96

private theorem pP52_88 :
    Dense.pack ((P.drop 88).take 8) 4419 24 5 2 vP52_96 = vP52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_88 : Dense.pack (P.drop 88) 4419 24 5 2 0 = vP52_88 :=
  Dense.suffix (start := 88) (count := 8) qP52_96 pP52_88

private noncomputable def vP52_80 : Nat :=
  sevenBlock! P 4419 24 5 2 80 8 vP52_88

private theorem pP52_80 :
    Dense.pack ((P.drop 80).take 8) 4419 24 5 2 vP52_88 = vP52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_80 : Dense.pack (P.drop 80) 4419 24 5 2 0 = vP52_80 :=
  Dense.suffix (start := 80) (count := 8) qP52_88 pP52_80

private noncomputable def vP52_72 : Nat :=
  sevenBlock! P 4419 24 5 2 72 8 vP52_80

private theorem pP52_72 :
    Dense.pack ((P.drop 72).take 8) 4419 24 5 2 vP52_80 = vP52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_72 : Dense.pack (P.drop 72) 4419 24 5 2 0 = vP52_72 :=
  Dense.suffix (start := 72) (count := 8) qP52_80 pP52_72

private noncomputable def vP52_64 : Nat :=
  sevenBlock! P 4419 24 5 2 64 8 vP52_72

private theorem pP52_64 :
    Dense.pack ((P.drop 64).take 8) 4419 24 5 2 vP52_72 = vP52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_64 : Dense.pack (P.drop 64) 4419 24 5 2 0 = vP52_64 :=
  Dense.suffix (start := 64) (count := 8) qP52_72 pP52_64

private noncomputable def vP52_56 : Nat :=
  sevenBlock! P 4419 24 5 2 56 8 vP52_64

private theorem pP52_56 :
    Dense.pack ((P.drop 56).take 8) 4419 24 5 2 vP52_64 = vP52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_56 : Dense.pack (P.drop 56) 4419 24 5 2 0 = vP52_56 :=
  Dense.suffix (start := 56) (count := 8) qP52_64 pP52_56

private noncomputable def vP52_48 : Nat :=
  sevenBlock! P 4419 24 5 2 48 8 vP52_56

private theorem pP52_48 :
    Dense.pack ((P.drop 48).take 8) 4419 24 5 2 vP52_56 = vP52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_48 : Dense.pack (P.drop 48) 4419 24 5 2 0 = vP52_48 :=
  Dense.suffix (start := 48) (count := 8) qP52_56 pP52_48

private noncomputable def vP52_40 : Nat :=
  sevenBlock! P 4419 24 5 2 40 8 vP52_48

private theorem pP52_40 :
    Dense.pack ((P.drop 40).take 8) 4419 24 5 2 vP52_48 = vP52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_40 : Dense.pack (P.drop 40) 4419 24 5 2 0 = vP52_40 :=
  Dense.suffix (start := 40) (count := 8) qP52_48 pP52_40

private noncomputable def vP52_32 : Nat :=
  sevenBlock! P 4419 24 5 2 32 8 vP52_40

private theorem pP52_32 :
    Dense.pack ((P.drop 32).take 8) 4419 24 5 2 vP52_40 = vP52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_32 : Dense.pack (P.drop 32) 4419 24 5 2 0 = vP52_32 :=
  Dense.suffix (start := 32) (count := 8) qP52_40 pP52_32

private noncomputable def vP52_24 : Nat :=
  sevenBlock! P 4419 24 5 2 24 8 vP52_32

private theorem pP52_24 :
    Dense.pack ((P.drop 24).take 8) 4419 24 5 2 vP52_32 = vP52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_24 : Dense.pack (P.drop 24) 4419 24 5 2 0 = vP52_24 :=
  Dense.suffix (start := 24) (count := 8) qP52_32 pP52_24

private noncomputable def vP52_16 : Nat :=
  sevenBlock! P 4419 24 5 2 16 8 vP52_24

private theorem pP52_16 :
    Dense.pack ((P.drop 16).take 8) 4419 24 5 2 vP52_24 = vP52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_16 : Dense.pack (P.drop 16) 4419 24 5 2 0 = vP52_16 :=
  Dense.suffix (start := 16) (count := 8) qP52_24 pP52_16

private noncomputable def vP52_8 : Nat :=
  sevenBlock! P 4419 24 5 2 8 8 vP52_16

private theorem pP52_8 :
    Dense.pack ((P.drop 8).take 8) 4419 24 5 2 vP52_16 = vP52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_8 : Dense.pack (P.drop 8) 4419 24 5 2 0 = vP52_8 :=
  Dense.suffix (start := 8) (count := 8) qP52_16 pP52_8

private noncomputable def result52 : Nat :=
  sevenBlock! P 4419 24 5 2 0 8 vP52_8

private theorem pP52_0 :
    Dense.pack (P.take 8) 4419 24 5 2 vP52_8 = result52 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_0 : Dense.pack P 4419 24 5 2 0 = result52 :=
  Dense.first (count := 8) qP52_8 pP52_0

private noncomputable def vQ52_136 : Nat :=
  sevenBlock! Q 4419 24 5 2 136 7 0

private theorem qQ52_136 : Dense.pack (Q.drop 136) 4419 24 5 2 0 = vQ52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ52_128 : Nat :=
  sevenBlock! Q 4419 24 5 2 128 8 vQ52_136

private theorem pQ52_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 24 5 2 vQ52_136 = vQ52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_128 : Dense.pack (Q.drop 128) 4419 24 5 2 0 = vQ52_128 :=
  Dense.suffix (start := 128) (count := 8) qQ52_136 pQ52_128

private noncomputable def vQ52_120 : Nat :=
  sevenBlock! Q 4419 24 5 2 120 8 vQ52_128

private theorem pQ52_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 24 5 2 vQ52_128 = vQ52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_120 : Dense.pack (Q.drop 120) 4419 24 5 2 0 = vQ52_120 :=
  Dense.suffix (start := 120) (count := 8) qQ52_128 pQ52_120

private noncomputable def vQ52_112 : Nat :=
  sevenBlock! Q 4419 24 5 2 112 8 vQ52_120

private theorem pQ52_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 24 5 2 vQ52_120 = vQ52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_112 : Dense.pack (Q.drop 112) 4419 24 5 2 0 = vQ52_112 :=
  Dense.suffix (start := 112) (count := 8) qQ52_120 pQ52_112

private noncomputable def vQ52_104 : Nat :=
  sevenBlock! Q 4419 24 5 2 104 8 vQ52_112

private theorem pQ52_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 24 5 2 vQ52_112 = vQ52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_104 : Dense.pack (Q.drop 104) 4419 24 5 2 0 = vQ52_104 :=
  Dense.suffix (start := 104) (count := 8) qQ52_112 pQ52_104

private noncomputable def vQ52_96 : Nat :=
  sevenBlock! Q 4419 24 5 2 96 8 vQ52_104

private theorem pQ52_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 24 5 2 vQ52_104 = vQ52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_96 : Dense.pack (Q.drop 96) 4419 24 5 2 0 = vQ52_96 :=
  Dense.suffix (start := 96) (count := 8) qQ52_104 pQ52_96

private noncomputable def vQ52_88 : Nat :=
  sevenBlock! Q 4419 24 5 2 88 8 vQ52_96

private theorem pQ52_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 24 5 2 vQ52_96 = vQ52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_88 : Dense.pack (Q.drop 88) 4419 24 5 2 0 = vQ52_88 :=
  Dense.suffix (start := 88) (count := 8) qQ52_96 pQ52_88

private noncomputable def vQ52_80 : Nat :=
  sevenBlock! Q 4419 24 5 2 80 8 vQ52_88

private theorem pQ52_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 24 5 2 vQ52_88 = vQ52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_80 : Dense.pack (Q.drop 80) 4419 24 5 2 0 = vQ52_80 :=
  Dense.suffix (start := 80) (count := 8) qQ52_88 pQ52_80

private noncomputable def vQ52_72 : Nat :=
  sevenBlock! Q 4419 24 5 2 72 8 vQ52_80

private theorem pQ52_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 24 5 2 vQ52_80 = vQ52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_72 : Dense.pack (Q.drop 72) 4419 24 5 2 0 = vQ52_72 :=
  Dense.suffix (start := 72) (count := 8) qQ52_80 pQ52_72

private noncomputable def vQ52_64 : Nat :=
  sevenBlock! Q 4419 24 5 2 64 8 vQ52_72

private theorem pQ52_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 24 5 2 vQ52_72 = vQ52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_64 : Dense.pack (Q.drop 64) 4419 24 5 2 0 = vQ52_64 :=
  Dense.suffix (start := 64) (count := 8) qQ52_72 pQ52_64

private noncomputable def vQ52_56 : Nat :=
  sevenBlock! Q 4419 24 5 2 56 8 vQ52_64

private theorem pQ52_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 24 5 2 vQ52_64 = vQ52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_56 : Dense.pack (Q.drop 56) 4419 24 5 2 0 = vQ52_56 :=
  Dense.suffix (start := 56) (count := 8) qQ52_64 pQ52_56

private noncomputable def vQ52_48 : Nat :=
  sevenBlock! Q 4419 24 5 2 48 8 vQ52_56

private theorem pQ52_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 24 5 2 vQ52_56 = vQ52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_48 : Dense.pack (Q.drop 48) 4419 24 5 2 0 = vQ52_48 :=
  Dense.suffix (start := 48) (count := 8) qQ52_56 pQ52_48

private noncomputable def vQ52_40 : Nat :=
  sevenBlock! Q 4419 24 5 2 40 8 vQ52_48

private theorem pQ52_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 24 5 2 vQ52_48 = vQ52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_40 : Dense.pack (Q.drop 40) 4419 24 5 2 0 = vQ52_40 :=
  Dense.suffix (start := 40) (count := 8) qQ52_48 pQ52_40

private noncomputable def vQ52_32 : Nat :=
  sevenBlock! Q 4419 24 5 2 32 8 vQ52_40

private theorem pQ52_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 24 5 2 vQ52_40 = vQ52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_32 : Dense.pack (Q.drop 32) 4419 24 5 2 0 = vQ52_32 :=
  Dense.suffix (start := 32) (count := 8) qQ52_40 pQ52_32

private noncomputable def vQ52_24 : Nat :=
  sevenBlock! Q 4419 24 5 2 24 8 vQ52_32

private theorem pQ52_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 24 5 2 vQ52_32 = vQ52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_24 : Dense.pack (Q.drop 24) 4419 24 5 2 0 = vQ52_24 :=
  Dense.suffix (start := 24) (count := 8) qQ52_32 pQ52_24

private noncomputable def vQ52_16 : Nat :=
  sevenBlock! Q 4419 24 5 2 16 8 vQ52_24

private theorem pQ52_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 24 5 2 vQ52_24 = vQ52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_16 : Dense.pack (Q.drop 16) 4419 24 5 2 0 = vQ52_16 :=
  Dense.suffix (start := 16) (count := 8) qQ52_24 pQ52_16

private noncomputable def vQ52_8 : Nat :=
  sevenBlock! Q 4419 24 5 2 8 8 vQ52_16

private theorem pQ52_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 24 5 2 vQ52_16 = vQ52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_8 : Dense.pack (Q.drop 8) 4419 24 5 2 0 = vQ52_8 :=
  Dense.suffix (start := 8) (count := 8) qQ52_16 pQ52_8

private theorem pQ52_0 :
    Dense.pack (Q.take 8) 4419 24 5 2 vQ52_8 = result52 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_0 : Dense.pack Q 4419 24 5 2 0 = result52 :=
  Dense.first (count := 8) qQ52_8 pQ52_0

private theorem check52 : Dense.widePack P 4419 24 5 2 0 = Dense.widePack Q 4419 24 5 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP52_0,qQ52_0]

theorem rowB5 : Signed.testRow P Q 4419 m axis 5 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 3 := ht
  interval_cases t
  · exact Or.inr check50
  · exact Or.inr check51
  · exact Or.inr check52

private theorem check61 : Dense.widePack P 4419 9 6 1 0 = Dense.widePack Q 4419 9 6 1 0 := by
  decide +kernel

theorem rowB6 : Signed.testRow P Q 4419 m axis 6 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 2 := ht
  interval_cases t
  · exact Or.inl (by decide)
  · exact Or.inr check61

theorem rowB7 : Signed.testRow P Q 4419 m axis 7 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 1 := ht
  interval_cases t
  · exact Or.inl (by decide)

end Erdos699.Peaks.Eight.Ord6210.P142
