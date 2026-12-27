module

public import Erdos699.EightEarlySides1602Poly136BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1602.P136
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP20_132 : Nat :=
  sevenBlock! P 6395 13 2 0 132 5 0

private theorem qP20_132 : Dense.pack (P.drop 132) 6395 13 2 0 0 = vP20_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP20_120 : Nat :=
  sevenBlock! P 6395 13 2 0 120 12 vP20_132

private theorem pP20_120 :
    Dense.pack ((P.drop 120).take 12) 6395 13 2 0 vP20_132 = vP20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_120 : Dense.pack (P.drop 120) 6395 13 2 0 0 = vP20_120 :=
  Dense.suffix (start := 120) (count := 12) qP20_132 pP20_120

private noncomputable def vP20_108 : Nat :=
  sevenBlock! P 6395 13 2 0 108 12 vP20_120

private theorem pP20_108 :
    Dense.pack ((P.drop 108).take 12) 6395 13 2 0 vP20_120 = vP20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_108 : Dense.pack (P.drop 108) 6395 13 2 0 0 = vP20_108 :=
  Dense.suffix (start := 108) (count := 12) qP20_120 pP20_108

private noncomputable def vP20_96 : Nat :=
  sevenBlock! P 6395 13 2 0 96 12 vP20_108

private theorem pP20_96 :
    Dense.pack ((P.drop 96).take 12) 6395 13 2 0 vP20_108 = vP20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_96 : Dense.pack (P.drop 96) 6395 13 2 0 0 = vP20_96 :=
  Dense.suffix (start := 96) (count := 12) qP20_108 pP20_96

private noncomputable def vP20_84 : Nat :=
  sevenBlock! P 6395 13 2 0 84 12 vP20_96

private theorem pP20_84 :
    Dense.pack ((P.drop 84).take 12) 6395 13 2 0 vP20_96 = vP20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_84 : Dense.pack (P.drop 84) 6395 13 2 0 0 = vP20_84 :=
  Dense.suffix (start := 84) (count := 12) qP20_96 pP20_84

private noncomputable def vP20_72 : Nat :=
  sevenBlock! P 6395 13 2 0 72 12 vP20_84

private theorem pP20_72 :
    Dense.pack ((P.drop 72).take 12) 6395 13 2 0 vP20_84 = vP20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_72 : Dense.pack (P.drop 72) 6395 13 2 0 0 = vP20_72 :=
  Dense.suffix (start := 72) (count := 12) qP20_84 pP20_72

private noncomputable def vP20_60 : Nat :=
  sevenBlock! P 6395 13 2 0 60 12 vP20_72

private theorem pP20_60 :
    Dense.pack ((P.drop 60).take 12) 6395 13 2 0 vP20_72 = vP20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_60 : Dense.pack (P.drop 60) 6395 13 2 0 0 = vP20_60 :=
  Dense.suffix (start := 60) (count := 12) qP20_72 pP20_60

private noncomputable def vP20_48 : Nat :=
  sevenBlock! P 6395 13 2 0 48 12 vP20_60

private theorem pP20_48 :
    Dense.pack ((P.drop 48).take 12) 6395 13 2 0 vP20_60 = vP20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_48 : Dense.pack (P.drop 48) 6395 13 2 0 0 = vP20_48 :=
  Dense.suffix (start := 48) (count := 12) qP20_60 pP20_48

private noncomputable def vP20_36 : Nat :=
  sevenBlock! P 6395 13 2 0 36 12 vP20_48

private theorem pP20_36 :
    Dense.pack ((P.drop 36).take 12) 6395 13 2 0 vP20_48 = vP20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_36 : Dense.pack (P.drop 36) 6395 13 2 0 0 = vP20_36 :=
  Dense.suffix (start := 36) (count := 12) qP20_48 pP20_36

private noncomputable def vP20_24 : Nat :=
  sevenBlock! P 6395 13 2 0 24 12 vP20_36

private theorem pP20_24 :
    Dense.pack ((P.drop 24).take 12) 6395 13 2 0 vP20_36 = vP20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_24 : Dense.pack (P.drop 24) 6395 13 2 0 0 = vP20_24 :=
  Dense.suffix (start := 24) (count := 12) qP20_36 pP20_24

private noncomputable def vP20_12 : Nat :=
  sevenBlock! P 6395 13 2 0 12 12 vP20_24

private theorem pP20_12 :
    Dense.pack ((P.drop 12).take 12) 6395 13 2 0 vP20_24 = vP20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_12 : Dense.pack (P.drop 12) 6395 13 2 0 0 = vP20_12 :=
  Dense.suffix (start := 12) (count := 12) qP20_24 pP20_12

private noncomputable def result20 : Nat :=
  sevenBlock! P 6395 13 2 0 0 12 vP20_12

private theorem pP20_0 :
    Dense.pack (P.take 12) 6395 13 2 0 vP20_12 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_0 : Dense.pack P 6395 13 2 0 0 = result20 :=
  Dense.first (count := 12) qP20_12 pP20_0

private noncomputable def vQ20_132 : Nat :=
  sevenBlock! Q 6395 13 2 0 132 5 0

private theorem qQ20_132 : Dense.pack (Q.drop 132) 6395 13 2 0 0 = vQ20_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ20_120 : Nat :=
  sevenBlock! Q 6395 13 2 0 120 12 vQ20_132

private theorem pQ20_120 :
    Dense.pack ((Q.drop 120).take 12) 6395 13 2 0 vQ20_132 = vQ20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_120 : Dense.pack (Q.drop 120) 6395 13 2 0 0 = vQ20_120 :=
  Dense.suffix (start := 120) (count := 12) qQ20_132 pQ20_120

private noncomputable def vQ20_108 : Nat :=
  sevenBlock! Q 6395 13 2 0 108 12 vQ20_120

private theorem pQ20_108 :
    Dense.pack ((Q.drop 108).take 12) 6395 13 2 0 vQ20_120 = vQ20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_108 : Dense.pack (Q.drop 108) 6395 13 2 0 0 = vQ20_108 :=
  Dense.suffix (start := 108) (count := 12) qQ20_120 pQ20_108

private noncomputable def vQ20_96 : Nat :=
  sevenBlock! Q 6395 13 2 0 96 12 vQ20_108

private theorem pQ20_96 :
    Dense.pack ((Q.drop 96).take 12) 6395 13 2 0 vQ20_108 = vQ20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_96 : Dense.pack (Q.drop 96) 6395 13 2 0 0 = vQ20_96 :=
  Dense.suffix (start := 96) (count := 12) qQ20_108 pQ20_96

private noncomputable def vQ20_84 : Nat :=
  sevenBlock! Q 6395 13 2 0 84 12 vQ20_96

private theorem pQ20_84 :
    Dense.pack ((Q.drop 84).take 12) 6395 13 2 0 vQ20_96 = vQ20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_84 : Dense.pack (Q.drop 84) 6395 13 2 0 0 = vQ20_84 :=
  Dense.suffix (start := 84) (count := 12) qQ20_96 pQ20_84

private noncomputable def vQ20_72 : Nat :=
  sevenBlock! Q 6395 13 2 0 72 12 vQ20_84

private theorem pQ20_72 :
    Dense.pack ((Q.drop 72).take 12) 6395 13 2 0 vQ20_84 = vQ20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_72 : Dense.pack (Q.drop 72) 6395 13 2 0 0 = vQ20_72 :=
  Dense.suffix (start := 72) (count := 12) qQ20_84 pQ20_72

private noncomputable def vQ20_60 : Nat :=
  sevenBlock! Q 6395 13 2 0 60 12 vQ20_72

private theorem pQ20_60 :
    Dense.pack ((Q.drop 60).take 12) 6395 13 2 0 vQ20_72 = vQ20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_60 : Dense.pack (Q.drop 60) 6395 13 2 0 0 = vQ20_60 :=
  Dense.suffix (start := 60) (count := 12) qQ20_72 pQ20_60

private noncomputable def vQ20_48 : Nat :=
  sevenBlock! Q 6395 13 2 0 48 12 vQ20_60

private theorem pQ20_48 :
    Dense.pack ((Q.drop 48).take 12) 6395 13 2 0 vQ20_60 = vQ20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_48 : Dense.pack (Q.drop 48) 6395 13 2 0 0 = vQ20_48 :=
  Dense.suffix (start := 48) (count := 12) qQ20_60 pQ20_48

private noncomputable def vQ20_36 : Nat :=
  sevenBlock! Q 6395 13 2 0 36 12 vQ20_48

private theorem pQ20_36 :
    Dense.pack ((Q.drop 36).take 12) 6395 13 2 0 vQ20_48 = vQ20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_36 : Dense.pack (Q.drop 36) 6395 13 2 0 0 = vQ20_36 :=
  Dense.suffix (start := 36) (count := 12) qQ20_48 pQ20_36

private noncomputable def vQ20_24 : Nat :=
  sevenBlock! Q 6395 13 2 0 24 12 vQ20_36

private theorem pQ20_24 :
    Dense.pack ((Q.drop 24).take 12) 6395 13 2 0 vQ20_36 = vQ20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_24 : Dense.pack (Q.drop 24) 6395 13 2 0 0 = vQ20_24 :=
  Dense.suffix (start := 24) (count := 12) qQ20_36 pQ20_24

private noncomputable def vQ20_12 : Nat :=
  sevenBlock! Q 6395 13 2 0 12 12 vQ20_24

private theorem pQ20_12 :
    Dense.pack ((Q.drop 12).take 12) 6395 13 2 0 vQ20_24 = vQ20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_12 : Dense.pack (Q.drop 12) 6395 13 2 0 0 = vQ20_12 :=
  Dense.suffix (start := 12) (count := 12) qQ20_24 pQ20_12

private theorem pQ20_0 :
    Dense.pack (Q.take 12) 6395 13 2 0 vQ20_12 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_0 : Dense.pack Q 6395 13 2 0 0 = result20 :=
  Dense.first (count := 12) qQ20_12 pQ20_0

private theorem check20 : Dense.widePack P 6395 13 2 0 0 = Dense.widePack Q 6395 13 2 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP20_0,qQ20_0]

private noncomputable def vP21_136 : Nat :=
  sevenBlock! P 6395 35 2 1 136 1 0

private theorem qP21_136 : Dense.pack (P.drop 136) 6395 35 2 1 0 = vP21_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP21_128 : Nat :=
  sevenBlock! P 6395 35 2 1 128 8 vP21_136

private theorem pP21_128 :
    Dense.pack ((P.drop 128).take 8) 6395 35 2 1 vP21_136 = vP21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_128 : Dense.pack (P.drop 128) 6395 35 2 1 0 = vP21_128 :=
  Dense.suffix (start := 128) (count := 8) qP21_136 pP21_128

private noncomputable def vP21_120 : Nat :=
  sevenBlock! P 6395 35 2 1 120 8 vP21_128

private theorem pP21_120 :
    Dense.pack ((P.drop 120).take 8) 6395 35 2 1 vP21_128 = vP21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_120 : Dense.pack (P.drop 120) 6395 35 2 1 0 = vP21_120 :=
  Dense.suffix (start := 120) (count := 8) qP21_128 pP21_120

private noncomputable def vP21_112 : Nat :=
  sevenBlock! P 6395 35 2 1 112 8 vP21_120

private theorem pP21_112 :
    Dense.pack ((P.drop 112).take 8) 6395 35 2 1 vP21_120 = vP21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_112 : Dense.pack (P.drop 112) 6395 35 2 1 0 = vP21_112 :=
  Dense.suffix (start := 112) (count := 8) qP21_120 pP21_112

private noncomputable def vP21_104 : Nat :=
  sevenBlock! P 6395 35 2 1 104 8 vP21_112

private theorem pP21_104 :
    Dense.pack ((P.drop 104).take 8) 6395 35 2 1 vP21_112 = vP21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_104 : Dense.pack (P.drop 104) 6395 35 2 1 0 = vP21_104 :=
  Dense.suffix (start := 104) (count := 8) qP21_112 pP21_104

private noncomputable def vP21_96 : Nat :=
  sevenBlock! P 6395 35 2 1 96 8 vP21_104

private theorem pP21_96 :
    Dense.pack ((P.drop 96).take 8) 6395 35 2 1 vP21_104 = vP21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_96 : Dense.pack (P.drop 96) 6395 35 2 1 0 = vP21_96 :=
  Dense.suffix (start := 96) (count := 8) qP21_104 pP21_96

private noncomputable def vP21_88 : Nat :=
  sevenBlock! P 6395 35 2 1 88 8 vP21_96

private theorem pP21_88 :
    Dense.pack ((P.drop 88).take 8) 6395 35 2 1 vP21_96 = vP21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_88 : Dense.pack (P.drop 88) 6395 35 2 1 0 = vP21_88 :=
  Dense.suffix (start := 88) (count := 8) qP21_96 pP21_88

private noncomputable def vP21_80 : Nat :=
  sevenBlock! P 6395 35 2 1 80 8 vP21_88

private theorem pP21_80 :
    Dense.pack ((P.drop 80).take 8) 6395 35 2 1 vP21_88 = vP21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_80 : Dense.pack (P.drop 80) 6395 35 2 1 0 = vP21_80 :=
  Dense.suffix (start := 80) (count := 8) qP21_88 pP21_80

private noncomputable def vP21_72 : Nat :=
  sevenBlock! P 6395 35 2 1 72 8 vP21_80

private theorem pP21_72 :
    Dense.pack ((P.drop 72).take 8) 6395 35 2 1 vP21_80 = vP21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_72 : Dense.pack (P.drop 72) 6395 35 2 1 0 = vP21_72 :=
  Dense.suffix (start := 72) (count := 8) qP21_80 pP21_72

private noncomputable def vP21_64 : Nat :=
  sevenBlock! P 6395 35 2 1 64 8 vP21_72

private theorem pP21_64 :
    Dense.pack ((P.drop 64).take 8) 6395 35 2 1 vP21_72 = vP21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_64 : Dense.pack (P.drop 64) 6395 35 2 1 0 = vP21_64 :=
  Dense.suffix (start := 64) (count := 8) qP21_72 pP21_64

private noncomputable def vP21_56 : Nat :=
  sevenBlock! P 6395 35 2 1 56 8 vP21_64

private theorem pP21_56 :
    Dense.pack ((P.drop 56).take 8) 6395 35 2 1 vP21_64 = vP21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_56 : Dense.pack (P.drop 56) 6395 35 2 1 0 = vP21_56 :=
  Dense.suffix (start := 56) (count := 8) qP21_64 pP21_56

private noncomputable def vP21_48 : Nat :=
  sevenBlock! P 6395 35 2 1 48 8 vP21_56

private theorem pP21_48 :
    Dense.pack ((P.drop 48).take 8) 6395 35 2 1 vP21_56 = vP21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_48 : Dense.pack (P.drop 48) 6395 35 2 1 0 = vP21_48 :=
  Dense.suffix (start := 48) (count := 8) qP21_56 pP21_48

private noncomputable def vP21_40 : Nat :=
  sevenBlock! P 6395 35 2 1 40 8 vP21_48

private theorem pP21_40 :
    Dense.pack ((P.drop 40).take 8) 6395 35 2 1 vP21_48 = vP21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_40 : Dense.pack (P.drop 40) 6395 35 2 1 0 = vP21_40 :=
  Dense.suffix (start := 40) (count := 8) qP21_48 pP21_40

private noncomputable def vP21_32 : Nat :=
  sevenBlock! P 6395 35 2 1 32 8 vP21_40

private theorem pP21_32 :
    Dense.pack ((P.drop 32).take 8) 6395 35 2 1 vP21_40 = vP21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_32 : Dense.pack (P.drop 32) 6395 35 2 1 0 = vP21_32 :=
  Dense.suffix (start := 32) (count := 8) qP21_40 pP21_32

private noncomputable def vP21_24 : Nat :=
  sevenBlock! P 6395 35 2 1 24 8 vP21_32

private theorem pP21_24 :
    Dense.pack ((P.drop 24).take 8) 6395 35 2 1 vP21_32 = vP21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_24 : Dense.pack (P.drop 24) 6395 35 2 1 0 = vP21_24 :=
  Dense.suffix (start := 24) (count := 8) qP21_32 pP21_24

private noncomputable def vP21_16 : Nat :=
  sevenBlock! P 6395 35 2 1 16 8 vP21_24

private theorem pP21_16 :
    Dense.pack ((P.drop 16).take 8) 6395 35 2 1 vP21_24 = vP21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_16 : Dense.pack (P.drop 16) 6395 35 2 1 0 = vP21_16 :=
  Dense.suffix (start := 16) (count := 8) qP21_24 pP21_16

private noncomputable def vP21_8 : Nat :=
  sevenBlock! P 6395 35 2 1 8 8 vP21_16

private theorem pP21_8 :
    Dense.pack ((P.drop 8).take 8) 6395 35 2 1 vP21_16 = vP21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_8 : Dense.pack (P.drop 8) 6395 35 2 1 0 = vP21_8 :=
  Dense.suffix (start := 8) (count := 8) qP21_16 pP21_8

private noncomputable def result21 : Nat :=
  sevenBlock! P 6395 35 2 1 0 8 vP21_8

private theorem pP21_0 :
    Dense.pack (P.take 8) 6395 35 2 1 vP21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_0 : Dense.pack P 6395 35 2 1 0 = result21 :=
  Dense.first (count := 8) qP21_8 pP21_0

private noncomputable def vQ21_136 : Nat :=
  sevenBlock! Q 6395 35 2 1 136 1 0

private theorem qQ21_136 : Dense.pack (Q.drop 136) 6395 35 2 1 0 = vQ21_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ21_128 : Nat :=
  sevenBlock! Q 6395 35 2 1 128 8 vQ21_136

private theorem pQ21_128 :
    Dense.pack ((Q.drop 128).take 8) 6395 35 2 1 vQ21_136 = vQ21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_128 : Dense.pack (Q.drop 128) 6395 35 2 1 0 = vQ21_128 :=
  Dense.suffix (start := 128) (count := 8) qQ21_136 pQ21_128

private noncomputable def vQ21_120 : Nat :=
  sevenBlock! Q 6395 35 2 1 120 8 vQ21_128

private theorem pQ21_120 :
    Dense.pack ((Q.drop 120).take 8) 6395 35 2 1 vQ21_128 = vQ21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_120 : Dense.pack (Q.drop 120) 6395 35 2 1 0 = vQ21_120 :=
  Dense.suffix (start := 120) (count := 8) qQ21_128 pQ21_120

private noncomputable def vQ21_112 : Nat :=
  sevenBlock! Q 6395 35 2 1 112 8 vQ21_120

private theorem pQ21_112 :
    Dense.pack ((Q.drop 112).take 8) 6395 35 2 1 vQ21_120 = vQ21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_112 : Dense.pack (Q.drop 112) 6395 35 2 1 0 = vQ21_112 :=
  Dense.suffix (start := 112) (count := 8) qQ21_120 pQ21_112

private noncomputable def vQ21_104 : Nat :=
  sevenBlock! Q 6395 35 2 1 104 8 vQ21_112

private theorem pQ21_104 :
    Dense.pack ((Q.drop 104).take 8) 6395 35 2 1 vQ21_112 = vQ21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_104 : Dense.pack (Q.drop 104) 6395 35 2 1 0 = vQ21_104 :=
  Dense.suffix (start := 104) (count := 8) qQ21_112 pQ21_104

private noncomputable def vQ21_96 : Nat :=
  sevenBlock! Q 6395 35 2 1 96 8 vQ21_104

private theorem pQ21_96 :
    Dense.pack ((Q.drop 96).take 8) 6395 35 2 1 vQ21_104 = vQ21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_96 : Dense.pack (Q.drop 96) 6395 35 2 1 0 = vQ21_96 :=
  Dense.suffix (start := 96) (count := 8) qQ21_104 pQ21_96

private noncomputable def vQ21_88 : Nat :=
  sevenBlock! Q 6395 35 2 1 88 8 vQ21_96

private theorem pQ21_88 :
    Dense.pack ((Q.drop 88).take 8) 6395 35 2 1 vQ21_96 = vQ21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_88 : Dense.pack (Q.drop 88) 6395 35 2 1 0 = vQ21_88 :=
  Dense.suffix (start := 88) (count := 8) qQ21_96 pQ21_88

private noncomputable def vQ21_80 : Nat :=
  sevenBlock! Q 6395 35 2 1 80 8 vQ21_88

private theorem pQ21_80 :
    Dense.pack ((Q.drop 80).take 8) 6395 35 2 1 vQ21_88 = vQ21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_80 : Dense.pack (Q.drop 80) 6395 35 2 1 0 = vQ21_80 :=
  Dense.suffix (start := 80) (count := 8) qQ21_88 pQ21_80

private noncomputable def vQ21_72 : Nat :=
  sevenBlock! Q 6395 35 2 1 72 8 vQ21_80

private theorem pQ21_72 :
    Dense.pack ((Q.drop 72).take 8) 6395 35 2 1 vQ21_80 = vQ21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_72 : Dense.pack (Q.drop 72) 6395 35 2 1 0 = vQ21_72 :=
  Dense.suffix (start := 72) (count := 8) qQ21_80 pQ21_72

private noncomputable def vQ21_64 : Nat :=
  sevenBlock! Q 6395 35 2 1 64 8 vQ21_72

private theorem pQ21_64 :
    Dense.pack ((Q.drop 64).take 8) 6395 35 2 1 vQ21_72 = vQ21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_64 : Dense.pack (Q.drop 64) 6395 35 2 1 0 = vQ21_64 :=
  Dense.suffix (start := 64) (count := 8) qQ21_72 pQ21_64

private noncomputable def vQ21_56 : Nat :=
  sevenBlock! Q 6395 35 2 1 56 8 vQ21_64

private theorem pQ21_56 :
    Dense.pack ((Q.drop 56).take 8) 6395 35 2 1 vQ21_64 = vQ21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_56 : Dense.pack (Q.drop 56) 6395 35 2 1 0 = vQ21_56 :=
  Dense.suffix (start := 56) (count := 8) qQ21_64 pQ21_56

private noncomputable def vQ21_48 : Nat :=
  sevenBlock! Q 6395 35 2 1 48 8 vQ21_56

private theorem pQ21_48 :
    Dense.pack ((Q.drop 48).take 8) 6395 35 2 1 vQ21_56 = vQ21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_48 : Dense.pack (Q.drop 48) 6395 35 2 1 0 = vQ21_48 :=
  Dense.suffix (start := 48) (count := 8) qQ21_56 pQ21_48

private noncomputable def vQ21_40 : Nat :=
  sevenBlock! Q 6395 35 2 1 40 8 vQ21_48

private theorem pQ21_40 :
    Dense.pack ((Q.drop 40).take 8) 6395 35 2 1 vQ21_48 = vQ21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_40 : Dense.pack (Q.drop 40) 6395 35 2 1 0 = vQ21_40 :=
  Dense.suffix (start := 40) (count := 8) qQ21_48 pQ21_40

private noncomputable def vQ21_32 : Nat :=
  sevenBlock! Q 6395 35 2 1 32 8 vQ21_40

private theorem pQ21_32 :
    Dense.pack ((Q.drop 32).take 8) 6395 35 2 1 vQ21_40 = vQ21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_32 : Dense.pack (Q.drop 32) 6395 35 2 1 0 = vQ21_32 :=
  Dense.suffix (start := 32) (count := 8) qQ21_40 pQ21_32

private noncomputable def vQ21_24 : Nat :=
  sevenBlock! Q 6395 35 2 1 24 8 vQ21_32

private theorem pQ21_24 :
    Dense.pack ((Q.drop 24).take 8) 6395 35 2 1 vQ21_32 = vQ21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_24 : Dense.pack (Q.drop 24) 6395 35 2 1 0 = vQ21_24 :=
  Dense.suffix (start := 24) (count := 8) qQ21_32 pQ21_24

private noncomputable def vQ21_16 : Nat :=
  sevenBlock! Q 6395 35 2 1 16 8 vQ21_24

private theorem pQ21_16 :
    Dense.pack ((Q.drop 16).take 8) 6395 35 2 1 vQ21_24 = vQ21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_16 : Dense.pack (Q.drop 16) 6395 35 2 1 0 = vQ21_16 :=
  Dense.suffix (start := 16) (count := 8) qQ21_24 pQ21_16

private noncomputable def vQ21_8 : Nat :=
  sevenBlock! Q 6395 35 2 1 8 8 vQ21_16

private theorem pQ21_8 :
    Dense.pack ((Q.drop 8).take 8) 6395 35 2 1 vQ21_16 = vQ21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_8 : Dense.pack (Q.drop 8) 6395 35 2 1 0 = vQ21_8 :=
  Dense.suffix (start := 8) (count := 8) qQ21_16 pQ21_8

private theorem pQ21_0 :
    Dense.pack (Q.take 8) 6395 35 2 1 vQ21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_0 : Dense.pack Q 6395 35 2 1 0 = result21 :=
  Dense.first (count := 8) qQ21_8 pQ21_0

private theorem check21 : Dense.widePack P 6395 35 2 1 0 = Dense.widePack Q 6395 35 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP21_0,qQ21_0]

private noncomputable def vP22_136 : Nat :=
  sevenBlock! P 6395 26 2 2 136 1 0

private theorem qP22_136 : Dense.pack (P.drop 136) 6395 26 2 2 0 = vP22_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP22_128 : Nat :=
  sevenBlock! P 6395 26 2 2 128 8 vP22_136

private theorem pP22_128 :
    Dense.pack ((P.drop 128).take 8) 6395 26 2 2 vP22_136 = vP22_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_128 : Dense.pack (P.drop 128) 6395 26 2 2 0 = vP22_128 :=
  Dense.suffix (start := 128) (count := 8) qP22_136 pP22_128

private noncomputable def vP22_120 : Nat :=
  sevenBlock! P 6395 26 2 2 120 8 vP22_128

private theorem pP22_120 :
    Dense.pack ((P.drop 120).take 8) 6395 26 2 2 vP22_128 = vP22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_120 : Dense.pack (P.drop 120) 6395 26 2 2 0 = vP22_120 :=
  Dense.suffix (start := 120) (count := 8) qP22_128 pP22_120

private noncomputable def vP22_112 : Nat :=
  sevenBlock! P 6395 26 2 2 112 8 vP22_120

private theorem pP22_112 :
    Dense.pack ((P.drop 112).take 8) 6395 26 2 2 vP22_120 = vP22_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_112 : Dense.pack (P.drop 112) 6395 26 2 2 0 = vP22_112 :=
  Dense.suffix (start := 112) (count := 8) qP22_120 pP22_112

private noncomputable def vP22_104 : Nat :=
  sevenBlock! P 6395 26 2 2 104 8 vP22_112

private theorem pP22_104 :
    Dense.pack ((P.drop 104).take 8) 6395 26 2 2 vP22_112 = vP22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_104 : Dense.pack (P.drop 104) 6395 26 2 2 0 = vP22_104 :=
  Dense.suffix (start := 104) (count := 8) qP22_112 pP22_104

private noncomputable def vP22_96 : Nat :=
  sevenBlock! P 6395 26 2 2 96 8 vP22_104

private theorem pP22_96 :
    Dense.pack ((P.drop 96).take 8) 6395 26 2 2 vP22_104 = vP22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_96 : Dense.pack (P.drop 96) 6395 26 2 2 0 = vP22_96 :=
  Dense.suffix (start := 96) (count := 8) qP22_104 pP22_96

private noncomputable def vP22_88 : Nat :=
  sevenBlock! P 6395 26 2 2 88 8 vP22_96

private theorem pP22_88 :
    Dense.pack ((P.drop 88).take 8) 6395 26 2 2 vP22_96 = vP22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_88 : Dense.pack (P.drop 88) 6395 26 2 2 0 = vP22_88 :=
  Dense.suffix (start := 88) (count := 8) qP22_96 pP22_88

private noncomputable def vP22_80 : Nat :=
  sevenBlock! P 6395 26 2 2 80 8 vP22_88

private theorem pP22_80 :
    Dense.pack ((P.drop 80).take 8) 6395 26 2 2 vP22_88 = vP22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_80 : Dense.pack (P.drop 80) 6395 26 2 2 0 = vP22_80 :=
  Dense.suffix (start := 80) (count := 8) qP22_88 pP22_80

private noncomputable def vP22_72 : Nat :=
  sevenBlock! P 6395 26 2 2 72 8 vP22_80

private theorem pP22_72 :
    Dense.pack ((P.drop 72).take 8) 6395 26 2 2 vP22_80 = vP22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_72 : Dense.pack (P.drop 72) 6395 26 2 2 0 = vP22_72 :=
  Dense.suffix (start := 72) (count := 8) qP22_80 pP22_72

private noncomputable def vP22_64 : Nat :=
  sevenBlock! P 6395 26 2 2 64 8 vP22_72

private theorem pP22_64 :
    Dense.pack ((P.drop 64).take 8) 6395 26 2 2 vP22_72 = vP22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_64 : Dense.pack (P.drop 64) 6395 26 2 2 0 = vP22_64 :=
  Dense.suffix (start := 64) (count := 8) qP22_72 pP22_64

private noncomputable def vP22_56 : Nat :=
  sevenBlock! P 6395 26 2 2 56 8 vP22_64

private theorem pP22_56 :
    Dense.pack ((P.drop 56).take 8) 6395 26 2 2 vP22_64 = vP22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_56 : Dense.pack (P.drop 56) 6395 26 2 2 0 = vP22_56 :=
  Dense.suffix (start := 56) (count := 8) qP22_64 pP22_56

private noncomputable def vP22_48 : Nat :=
  sevenBlock! P 6395 26 2 2 48 8 vP22_56

private theorem pP22_48 :
    Dense.pack ((P.drop 48).take 8) 6395 26 2 2 vP22_56 = vP22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_48 : Dense.pack (P.drop 48) 6395 26 2 2 0 = vP22_48 :=
  Dense.suffix (start := 48) (count := 8) qP22_56 pP22_48

private noncomputable def vP22_40 : Nat :=
  sevenBlock! P 6395 26 2 2 40 8 vP22_48

private theorem pP22_40 :
    Dense.pack ((P.drop 40).take 8) 6395 26 2 2 vP22_48 = vP22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_40 : Dense.pack (P.drop 40) 6395 26 2 2 0 = vP22_40 :=
  Dense.suffix (start := 40) (count := 8) qP22_48 pP22_40

private noncomputable def vP22_32 : Nat :=
  sevenBlock! P 6395 26 2 2 32 8 vP22_40

private theorem pP22_32 :
    Dense.pack ((P.drop 32).take 8) 6395 26 2 2 vP22_40 = vP22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_32 : Dense.pack (P.drop 32) 6395 26 2 2 0 = vP22_32 :=
  Dense.suffix (start := 32) (count := 8) qP22_40 pP22_32

private noncomputable def vP22_24 : Nat :=
  sevenBlock! P 6395 26 2 2 24 8 vP22_32

private theorem pP22_24 :
    Dense.pack ((P.drop 24).take 8) 6395 26 2 2 vP22_32 = vP22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_24 : Dense.pack (P.drop 24) 6395 26 2 2 0 = vP22_24 :=
  Dense.suffix (start := 24) (count := 8) qP22_32 pP22_24

private noncomputable def vP22_16 : Nat :=
  sevenBlock! P 6395 26 2 2 16 8 vP22_24

private theorem pP22_16 :
    Dense.pack ((P.drop 16).take 8) 6395 26 2 2 vP22_24 = vP22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_16 : Dense.pack (P.drop 16) 6395 26 2 2 0 = vP22_16 :=
  Dense.suffix (start := 16) (count := 8) qP22_24 pP22_16

private noncomputable def vP22_8 : Nat :=
  sevenBlock! P 6395 26 2 2 8 8 vP22_16

private theorem pP22_8 :
    Dense.pack ((P.drop 8).take 8) 6395 26 2 2 vP22_16 = vP22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_8 : Dense.pack (P.drop 8) 6395 26 2 2 0 = vP22_8 :=
  Dense.suffix (start := 8) (count := 8) qP22_16 pP22_8

private noncomputable def result22 : Nat :=
  sevenBlock! P 6395 26 2 2 0 8 vP22_8

private theorem pP22_0 :
    Dense.pack (P.take 8) 6395 26 2 2 vP22_8 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_0 : Dense.pack P 6395 26 2 2 0 = result22 :=
  Dense.first (count := 8) qP22_8 pP22_0

private noncomputable def vQ22_136 : Nat :=
  sevenBlock! Q 6395 26 2 2 136 1 0

private theorem qQ22_136 : Dense.pack (Q.drop 136) 6395 26 2 2 0 = vQ22_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ22_128 : Nat :=
  sevenBlock! Q 6395 26 2 2 128 8 vQ22_136

private theorem pQ22_128 :
    Dense.pack ((Q.drop 128).take 8) 6395 26 2 2 vQ22_136 = vQ22_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_128 : Dense.pack (Q.drop 128) 6395 26 2 2 0 = vQ22_128 :=
  Dense.suffix (start := 128) (count := 8) qQ22_136 pQ22_128

private noncomputable def vQ22_120 : Nat :=
  sevenBlock! Q 6395 26 2 2 120 8 vQ22_128

private theorem pQ22_120 :
    Dense.pack ((Q.drop 120).take 8) 6395 26 2 2 vQ22_128 = vQ22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_120 : Dense.pack (Q.drop 120) 6395 26 2 2 0 = vQ22_120 :=
  Dense.suffix (start := 120) (count := 8) qQ22_128 pQ22_120

private noncomputable def vQ22_112 : Nat :=
  sevenBlock! Q 6395 26 2 2 112 8 vQ22_120

private theorem pQ22_112 :
    Dense.pack ((Q.drop 112).take 8) 6395 26 2 2 vQ22_120 = vQ22_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_112 : Dense.pack (Q.drop 112) 6395 26 2 2 0 = vQ22_112 :=
  Dense.suffix (start := 112) (count := 8) qQ22_120 pQ22_112

private noncomputable def vQ22_104 : Nat :=
  sevenBlock! Q 6395 26 2 2 104 8 vQ22_112

private theorem pQ22_104 :
    Dense.pack ((Q.drop 104).take 8) 6395 26 2 2 vQ22_112 = vQ22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_104 : Dense.pack (Q.drop 104) 6395 26 2 2 0 = vQ22_104 :=
  Dense.suffix (start := 104) (count := 8) qQ22_112 pQ22_104

private noncomputable def vQ22_96 : Nat :=
  sevenBlock! Q 6395 26 2 2 96 8 vQ22_104

private theorem pQ22_96 :
    Dense.pack ((Q.drop 96).take 8) 6395 26 2 2 vQ22_104 = vQ22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_96 : Dense.pack (Q.drop 96) 6395 26 2 2 0 = vQ22_96 :=
  Dense.suffix (start := 96) (count := 8) qQ22_104 pQ22_96

private noncomputable def vQ22_88 : Nat :=
  sevenBlock! Q 6395 26 2 2 88 8 vQ22_96

private theorem pQ22_88 :
    Dense.pack ((Q.drop 88).take 8) 6395 26 2 2 vQ22_96 = vQ22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_88 : Dense.pack (Q.drop 88) 6395 26 2 2 0 = vQ22_88 :=
  Dense.suffix (start := 88) (count := 8) qQ22_96 pQ22_88

private noncomputable def vQ22_80 : Nat :=
  sevenBlock! Q 6395 26 2 2 80 8 vQ22_88

private theorem pQ22_80 :
    Dense.pack ((Q.drop 80).take 8) 6395 26 2 2 vQ22_88 = vQ22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_80 : Dense.pack (Q.drop 80) 6395 26 2 2 0 = vQ22_80 :=
  Dense.suffix (start := 80) (count := 8) qQ22_88 pQ22_80

private noncomputable def vQ22_72 : Nat :=
  sevenBlock! Q 6395 26 2 2 72 8 vQ22_80

private theorem pQ22_72 :
    Dense.pack ((Q.drop 72).take 8) 6395 26 2 2 vQ22_80 = vQ22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_72 : Dense.pack (Q.drop 72) 6395 26 2 2 0 = vQ22_72 :=
  Dense.suffix (start := 72) (count := 8) qQ22_80 pQ22_72

private noncomputable def vQ22_64 : Nat :=
  sevenBlock! Q 6395 26 2 2 64 8 vQ22_72

private theorem pQ22_64 :
    Dense.pack ((Q.drop 64).take 8) 6395 26 2 2 vQ22_72 = vQ22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_64 : Dense.pack (Q.drop 64) 6395 26 2 2 0 = vQ22_64 :=
  Dense.suffix (start := 64) (count := 8) qQ22_72 pQ22_64

private noncomputable def vQ22_56 : Nat :=
  sevenBlock! Q 6395 26 2 2 56 8 vQ22_64

private theorem pQ22_56 :
    Dense.pack ((Q.drop 56).take 8) 6395 26 2 2 vQ22_64 = vQ22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_56 : Dense.pack (Q.drop 56) 6395 26 2 2 0 = vQ22_56 :=
  Dense.suffix (start := 56) (count := 8) qQ22_64 pQ22_56

private noncomputable def vQ22_48 : Nat :=
  sevenBlock! Q 6395 26 2 2 48 8 vQ22_56

private theorem pQ22_48 :
    Dense.pack ((Q.drop 48).take 8) 6395 26 2 2 vQ22_56 = vQ22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_48 : Dense.pack (Q.drop 48) 6395 26 2 2 0 = vQ22_48 :=
  Dense.suffix (start := 48) (count := 8) qQ22_56 pQ22_48

private noncomputable def vQ22_40 : Nat :=
  sevenBlock! Q 6395 26 2 2 40 8 vQ22_48

private theorem pQ22_40 :
    Dense.pack ((Q.drop 40).take 8) 6395 26 2 2 vQ22_48 = vQ22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_40 : Dense.pack (Q.drop 40) 6395 26 2 2 0 = vQ22_40 :=
  Dense.suffix (start := 40) (count := 8) qQ22_48 pQ22_40

private noncomputable def vQ22_32 : Nat :=
  sevenBlock! Q 6395 26 2 2 32 8 vQ22_40

private theorem pQ22_32 :
    Dense.pack ((Q.drop 32).take 8) 6395 26 2 2 vQ22_40 = vQ22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_32 : Dense.pack (Q.drop 32) 6395 26 2 2 0 = vQ22_32 :=
  Dense.suffix (start := 32) (count := 8) qQ22_40 pQ22_32

private noncomputable def vQ22_24 : Nat :=
  sevenBlock! Q 6395 26 2 2 24 8 vQ22_32

private theorem pQ22_24 :
    Dense.pack ((Q.drop 24).take 8) 6395 26 2 2 vQ22_32 = vQ22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_24 : Dense.pack (Q.drop 24) 6395 26 2 2 0 = vQ22_24 :=
  Dense.suffix (start := 24) (count := 8) qQ22_32 pQ22_24

private noncomputable def vQ22_16 : Nat :=
  sevenBlock! Q 6395 26 2 2 16 8 vQ22_24

private theorem pQ22_16 :
    Dense.pack ((Q.drop 16).take 8) 6395 26 2 2 vQ22_24 = vQ22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_16 : Dense.pack (Q.drop 16) 6395 26 2 2 0 = vQ22_16 :=
  Dense.suffix (start := 16) (count := 8) qQ22_24 pQ22_16

private noncomputable def vQ22_8 : Nat :=
  sevenBlock! Q 6395 26 2 2 8 8 vQ22_16

private theorem pQ22_8 :
    Dense.pack ((Q.drop 8).take 8) 6395 26 2 2 vQ22_16 = vQ22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_8 : Dense.pack (Q.drop 8) 6395 26 2 2 0 = vQ22_8 :=
  Dense.suffix (start := 8) (count := 8) qQ22_16 pQ22_8

private theorem pQ22_0 :
    Dense.pack (Q.take 8) 6395 26 2 2 vQ22_8 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_0 : Dense.pack Q 6395 26 2 2 0 = result22 :=
  Dense.first (count := 8) qQ22_8 pQ22_0

private theorem check22 : Dense.widePack P 6395 26 2 2 0 = Dense.widePack Q 6395 26 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP22_0,qQ22_0]

private noncomputable def vP23_136 : Nat :=
  sevenBlock! P 6395 26 2 3 136 1 0

private theorem qP23_136 : Dense.pack (P.drop 136) 6395 26 2 3 0 = vP23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP23_128 : Nat :=
  sevenBlock! P 6395 26 2 3 128 8 vP23_136

private theorem pP23_128 :
    Dense.pack ((P.drop 128).take 8) 6395 26 2 3 vP23_136 = vP23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_128 : Dense.pack (P.drop 128) 6395 26 2 3 0 = vP23_128 :=
  Dense.suffix (start := 128) (count := 8) qP23_136 pP23_128

private noncomputable def vP23_120 : Nat :=
  sevenBlock! P 6395 26 2 3 120 8 vP23_128

private theorem pP23_120 :
    Dense.pack ((P.drop 120).take 8) 6395 26 2 3 vP23_128 = vP23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_120 : Dense.pack (P.drop 120) 6395 26 2 3 0 = vP23_120 :=
  Dense.suffix (start := 120) (count := 8) qP23_128 pP23_120

private noncomputable def vP23_112 : Nat :=
  sevenBlock! P 6395 26 2 3 112 8 vP23_120

private theorem pP23_112 :
    Dense.pack ((P.drop 112).take 8) 6395 26 2 3 vP23_120 = vP23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_112 : Dense.pack (P.drop 112) 6395 26 2 3 0 = vP23_112 :=
  Dense.suffix (start := 112) (count := 8) qP23_120 pP23_112

private noncomputable def vP23_104 : Nat :=
  sevenBlock! P 6395 26 2 3 104 8 vP23_112

private theorem pP23_104 :
    Dense.pack ((P.drop 104).take 8) 6395 26 2 3 vP23_112 = vP23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_104 : Dense.pack (P.drop 104) 6395 26 2 3 0 = vP23_104 :=
  Dense.suffix (start := 104) (count := 8) qP23_112 pP23_104

private noncomputable def vP23_96 : Nat :=
  sevenBlock! P 6395 26 2 3 96 8 vP23_104

private theorem pP23_96 :
    Dense.pack ((P.drop 96).take 8) 6395 26 2 3 vP23_104 = vP23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_96 : Dense.pack (P.drop 96) 6395 26 2 3 0 = vP23_96 :=
  Dense.suffix (start := 96) (count := 8) qP23_104 pP23_96

private noncomputable def vP23_88 : Nat :=
  sevenBlock! P 6395 26 2 3 88 8 vP23_96

private theorem pP23_88 :
    Dense.pack ((P.drop 88).take 8) 6395 26 2 3 vP23_96 = vP23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_88 : Dense.pack (P.drop 88) 6395 26 2 3 0 = vP23_88 :=
  Dense.suffix (start := 88) (count := 8) qP23_96 pP23_88

private noncomputable def vP23_80 : Nat :=
  sevenBlock! P 6395 26 2 3 80 8 vP23_88

private theorem pP23_80 :
    Dense.pack ((P.drop 80).take 8) 6395 26 2 3 vP23_88 = vP23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_80 : Dense.pack (P.drop 80) 6395 26 2 3 0 = vP23_80 :=
  Dense.suffix (start := 80) (count := 8) qP23_88 pP23_80

private noncomputable def vP23_72 : Nat :=
  sevenBlock! P 6395 26 2 3 72 8 vP23_80

private theorem pP23_72 :
    Dense.pack ((P.drop 72).take 8) 6395 26 2 3 vP23_80 = vP23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_72 : Dense.pack (P.drop 72) 6395 26 2 3 0 = vP23_72 :=
  Dense.suffix (start := 72) (count := 8) qP23_80 pP23_72

private noncomputable def vP23_64 : Nat :=
  sevenBlock! P 6395 26 2 3 64 8 vP23_72

private theorem pP23_64 :
    Dense.pack ((P.drop 64).take 8) 6395 26 2 3 vP23_72 = vP23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_64 : Dense.pack (P.drop 64) 6395 26 2 3 0 = vP23_64 :=
  Dense.suffix (start := 64) (count := 8) qP23_72 pP23_64

private noncomputable def vP23_56 : Nat :=
  sevenBlock! P 6395 26 2 3 56 8 vP23_64

private theorem pP23_56 :
    Dense.pack ((P.drop 56).take 8) 6395 26 2 3 vP23_64 = vP23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_56 : Dense.pack (P.drop 56) 6395 26 2 3 0 = vP23_56 :=
  Dense.suffix (start := 56) (count := 8) qP23_64 pP23_56

private noncomputable def vP23_48 : Nat :=
  sevenBlock! P 6395 26 2 3 48 8 vP23_56

private theorem pP23_48 :
    Dense.pack ((P.drop 48).take 8) 6395 26 2 3 vP23_56 = vP23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_48 : Dense.pack (P.drop 48) 6395 26 2 3 0 = vP23_48 :=
  Dense.suffix (start := 48) (count := 8) qP23_56 pP23_48

private noncomputable def vP23_40 : Nat :=
  sevenBlock! P 6395 26 2 3 40 8 vP23_48

private theorem pP23_40 :
    Dense.pack ((P.drop 40).take 8) 6395 26 2 3 vP23_48 = vP23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_40 : Dense.pack (P.drop 40) 6395 26 2 3 0 = vP23_40 :=
  Dense.suffix (start := 40) (count := 8) qP23_48 pP23_40

private noncomputable def vP23_32 : Nat :=
  sevenBlock! P 6395 26 2 3 32 8 vP23_40

private theorem pP23_32 :
    Dense.pack ((P.drop 32).take 8) 6395 26 2 3 vP23_40 = vP23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_32 : Dense.pack (P.drop 32) 6395 26 2 3 0 = vP23_32 :=
  Dense.suffix (start := 32) (count := 8) qP23_40 pP23_32

private noncomputable def vP23_24 : Nat :=
  sevenBlock! P 6395 26 2 3 24 8 vP23_32

private theorem pP23_24 :
    Dense.pack ((P.drop 24).take 8) 6395 26 2 3 vP23_32 = vP23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_24 : Dense.pack (P.drop 24) 6395 26 2 3 0 = vP23_24 :=
  Dense.suffix (start := 24) (count := 8) qP23_32 pP23_24

private noncomputable def vP23_16 : Nat :=
  sevenBlock! P 6395 26 2 3 16 8 vP23_24

private theorem pP23_16 :
    Dense.pack ((P.drop 16).take 8) 6395 26 2 3 vP23_24 = vP23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_16 : Dense.pack (P.drop 16) 6395 26 2 3 0 = vP23_16 :=
  Dense.suffix (start := 16) (count := 8) qP23_24 pP23_16

private noncomputable def vP23_8 : Nat :=
  sevenBlock! P 6395 26 2 3 8 8 vP23_16

private theorem pP23_8 :
    Dense.pack ((P.drop 8).take 8) 6395 26 2 3 vP23_16 = vP23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_8 : Dense.pack (P.drop 8) 6395 26 2 3 0 = vP23_8 :=
  Dense.suffix (start := 8) (count := 8) qP23_16 pP23_8

private noncomputable def result23 : Nat :=
  sevenBlock! P 6395 26 2 3 0 8 vP23_8

private theorem pP23_0 :
    Dense.pack (P.take 8) 6395 26 2 3 vP23_8 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_0 : Dense.pack P 6395 26 2 3 0 = result23 :=
  Dense.first (count := 8) qP23_8 pP23_0

private noncomputable def vQ23_136 : Nat :=
  sevenBlock! Q 6395 26 2 3 136 1 0

private theorem qQ23_136 : Dense.pack (Q.drop 136) 6395 26 2 3 0 = vQ23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ23_128 : Nat :=
  sevenBlock! Q 6395 26 2 3 128 8 vQ23_136

private theorem pQ23_128 :
    Dense.pack ((Q.drop 128).take 8) 6395 26 2 3 vQ23_136 = vQ23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_128 : Dense.pack (Q.drop 128) 6395 26 2 3 0 = vQ23_128 :=
  Dense.suffix (start := 128) (count := 8) qQ23_136 pQ23_128

private noncomputable def vQ23_120 : Nat :=
  sevenBlock! Q 6395 26 2 3 120 8 vQ23_128

private theorem pQ23_120 :
    Dense.pack ((Q.drop 120).take 8) 6395 26 2 3 vQ23_128 = vQ23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_120 : Dense.pack (Q.drop 120) 6395 26 2 3 0 = vQ23_120 :=
  Dense.suffix (start := 120) (count := 8) qQ23_128 pQ23_120

private noncomputable def vQ23_112 : Nat :=
  sevenBlock! Q 6395 26 2 3 112 8 vQ23_120

private theorem pQ23_112 :
    Dense.pack ((Q.drop 112).take 8) 6395 26 2 3 vQ23_120 = vQ23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_112 : Dense.pack (Q.drop 112) 6395 26 2 3 0 = vQ23_112 :=
  Dense.suffix (start := 112) (count := 8) qQ23_120 pQ23_112

private noncomputable def vQ23_104 : Nat :=
  sevenBlock! Q 6395 26 2 3 104 8 vQ23_112

private theorem pQ23_104 :
    Dense.pack ((Q.drop 104).take 8) 6395 26 2 3 vQ23_112 = vQ23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_104 : Dense.pack (Q.drop 104) 6395 26 2 3 0 = vQ23_104 :=
  Dense.suffix (start := 104) (count := 8) qQ23_112 pQ23_104

private noncomputable def vQ23_96 : Nat :=
  sevenBlock! Q 6395 26 2 3 96 8 vQ23_104

private theorem pQ23_96 :
    Dense.pack ((Q.drop 96).take 8) 6395 26 2 3 vQ23_104 = vQ23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_96 : Dense.pack (Q.drop 96) 6395 26 2 3 0 = vQ23_96 :=
  Dense.suffix (start := 96) (count := 8) qQ23_104 pQ23_96

private noncomputable def vQ23_88 : Nat :=
  sevenBlock! Q 6395 26 2 3 88 8 vQ23_96

private theorem pQ23_88 :
    Dense.pack ((Q.drop 88).take 8) 6395 26 2 3 vQ23_96 = vQ23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_88 : Dense.pack (Q.drop 88) 6395 26 2 3 0 = vQ23_88 :=
  Dense.suffix (start := 88) (count := 8) qQ23_96 pQ23_88

private noncomputable def vQ23_80 : Nat :=
  sevenBlock! Q 6395 26 2 3 80 8 vQ23_88

private theorem pQ23_80 :
    Dense.pack ((Q.drop 80).take 8) 6395 26 2 3 vQ23_88 = vQ23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_80 : Dense.pack (Q.drop 80) 6395 26 2 3 0 = vQ23_80 :=
  Dense.suffix (start := 80) (count := 8) qQ23_88 pQ23_80

private noncomputable def vQ23_72 : Nat :=
  sevenBlock! Q 6395 26 2 3 72 8 vQ23_80

private theorem pQ23_72 :
    Dense.pack ((Q.drop 72).take 8) 6395 26 2 3 vQ23_80 = vQ23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_72 : Dense.pack (Q.drop 72) 6395 26 2 3 0 = vQ23_72 :=
  Dense.suffix (start := 72) (count := 8) qQ23_80 pQ23_72

private noncomputable def vQ23_64 : Nat :=
  sevenBlock! Q 6395 26 2 3 64 8 vQ23_72

private theorem pQ23_64 :
    Dense.pack ((Q.drop 64).take 8) 6395 26 2 3 vQ23_72 = vQ23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_64 : Dense.pack (Q.drop 64) 6395 26 2 3 0 = vQ23_64 :=
  Dense.suffix (start := 64) (count := 8) qQ23_72 pQ23_64

private noncomputable def vQ23_56 : Nat :=
  sevenBlock! Q 6395 26 2 3 56 8 vQ23_64

private theorem pQ23_56 :
    Dense.pack ((Q.drop 56).take 8) 6395 26 2 3 vQ23_64 = vQ23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_56 : Dense.pack (Q.drop 56) 6395 26 2 3 0 = vQ23_56 :=
  Dense.suffix (start := 56) (count := 8) qQ23_64 pQ23_56

private noncomputable def vQ23_48 : Nat :=
  sevenBlock! Q 6395 26 2 3 48 8 vQ23_56

private theorem pQ23_48 :
    Dense.pack ((Q.drop 48).take 8) 6395 26 2 3 vQ23_56 = vQ23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_48 : Dense.pack (Q.drop 48) 6395 26 2 3 0 = vQ23_48 :=
  Dense.suffix (start := 48) (count := 8) qQ23_56 pQ23_48

private noncomputable def vQ23_40 : Nat :=
  sevenBlock! Q 6395 26 2 3 40 8 vQ23_48

private theorem pQ23_40 :
    Dense.pack ((Q.drop 40).take 8) 6395 26 2 3 vQ23_48 = vQ23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_40 : Dense.pack (Q.drop 40) 6395 26 2 3 0 = vQ23_40 :=
  Dense.suffix (start := 40) (count := 8) qQ23_48 pQ23_40

private noncomputable def vQ23_32 : Nat :=
  sevenBlock! Q 6395 26 2 3 32 8 vQ23_40

private theorem pQ23_32 :
    Dense.pack ((Q.drop 32).take 8) 6395 26 2 3 vQ23_40 = vQ23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_32 : Dense.pack (Q.drop 32) 6395 26 2 3 0 = vQ23_32 :=
  Dense.suffix (start := 32) (count := 8) qQ23_40 pQ23_32

private noncomputable def vQ23_24 : Nat :=
  sevenBlock! Q 6395 26 2 3 24 8 vQ23_32

private theorem pQ23_24 :
    Dense.pack ((Q.drop 24).take 8) 6395 26 2 3 vQ23_32 = vQ23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_24 : Dense.pack (Q.drop 24) 6395 26 2 3 0 = vQ23_24 :=
  Dense.suffix (start := 24) (count := 8) qQ23_32 pQ23_24

private noncomputable def vQ23_16 : Nat :=
  sevenBlock! Q 6395 26 2 3 16 8 vQ23_24

private theorem pQ23_16 :
    Dense.pack ((Q.drop 16).take 8) 6395 26 2 3 vQ23_24 = vQ23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_16 : Dense.pack (Q.drop 16) 6395 26 2 3 0 = vQ23_16 :=
  Dense.suffix (start := 16) (count := 8) qQ23_24 pQ23_16

private noncomputable def vQ23_8 : Nat :=
  sevenBlock! Q 6395 26 2 3 8 8 vQ23_16

private theorem pQ23_8 :
    Dense.pack ((Q.drop 8).take 8) 6395 26 2 3 vQ23_16 = vQ23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_8 : Dense.pack (Q.drop 8) 6395 26 2 3 0 = vQ23_8 :=
  Dense.suffix (start := 8) (count := 8) qQ23_16 pQ23_8

private theorem pQ23_0 :
    Dense.pack (Q.take 8) 6395 26 2 3 vQ23_8 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_0 : Dense.pack Q 6395 26 2 3 0 = result23 :=
  Dense.first (count := 8) qQ23_8 pQ23_0

private theorem check23 : Dense.widePack P 6395 26 2 3 0 = Dense.widePack Q 6395 26 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP23_0,qQ23_0]

private noncomputable def vP24_132 : Nat :=
  sevenBlock! P 6395 13 2 4 132 5 0

private theorem qP24_132 : Dense.pack (P.drop 132) 6395 13 2 4 0 = vP24_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP24_120 : Nat :=
  sevenBlock! P 6395 13 2 4 120 12 vP24_132

private theorem pP24_120 :
    Dense.pack ((P.drop 120).take 12) 6395 13 2 4 vP24_132 = vP24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_120 : Dense.pack (P.drop 120) 6395 13 2 4 0 = vP24_120 :=
  Dense.suffix (start := 120) (count := 12) qP24_132 pP24_120

private noncomputable def vP24_108 : Nat :=
  sevenBlock! P 6395 13 2 4 108 12 vP24_120

private theorem pP24_108 :
    Dense.pack ((P.drop 108).take 12) 6395 13 2 4 vP24_120 = vP24_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_108 : Dense.pack (P.drop 108) 6395 13 2 4 0 = vP24_108 :=
  Dense.suffix (start := 108) (count := 12) qP24_120 pP24_108

private noncomputable def vP24_96 : Nat :=
  sevenBlock! P 6395 13 2 4 96 12 vP24_108

private theorem pP24_96 :
    Dense.pack ((P.drop 96).take 12) 6395 13 2 4 vP24_108 = vP24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_96 : Dense.pack (P.drop 96) 6395 13 2 4 0 = vP24_96 :=
  Dense.suffix (start := 96) (count := 12) qP24_108 pP24_96

private noncomputable def vP24_84 : Nat :=
  sevenBlock! P 6395 13 2 4 84 12 vP24_96

private theorem pP24_84 :
    Dense.pack ((P.drop 84).take 12) 6395 13 2 4 vP24_96 = vP24_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_84 : Dense.pack (P.drop 84) 6395 13 2 4 0 = vP24_84 :=
  Dense.suffix (start := 84) (count := 12) qP24_96 pP24_84

private noncomputable def vP24_72 : Nat :=
  sevenBlock! P 6395 13 2 4 72 12 vP24_84

private theorem pP24_72 :
    Dense.pack ((P.drop 72).take 12) 6395 13 2 4 vP24_84 = vP24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_72 : Dense.pack (P.drop 72) 6395 13 2 4 0 = vP24_72 :=
  Dense.suffix (start := 72) (count := 12) qP24_84 pP24_72

private noncomputable def vP24_60 : Nat :=
  sevenBlock! P 6395 13 2 4 60 12 vP24_72

private theorem pP24_60 :
    Dense.pack ((P.drop 60).take 12) 6395 13 2 4 vP24_72 = vP24_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_60 : Dense.pack (P.drop 60) 6395 13 2 4 0 = vP24_60 :=
  Dense.suffix (start := 60) (count := 12) qP24_72 pP24_60

private noncomputable def vP24_48 : Nat :=
  sevenBlock! P 6395 13 2 4 48 12 vP24_60

private theorem pP24_48 :
    Dense.pack ((P.drop 48).take 12) 6395 13 2 4 vP24_60 = vP24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_48 : Dense.pack (P.drop 48) 6395 13 2 4 0 = vP24_48 :=
  Dense.suffix (start := 48) (count := 12) qP24_60 pP24_48

private noncomputable def vP24_36 : Nat :=
  sevenBlock! P 6395 13 2 4 36 12 vP24_48

private theorem pP24_36 :
    Dense.pack ((P.drop 36).take 12) 6395 13 2 4 vP24_48 = vP24_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_36 : Dense.pack (P.drop 36) 6395 13 2 4 0 = vP24_36 :=
  Dense.suffix (start := 36) (count := 12) qP24_48 pP24_36

private noncomputable def vP24_24 : Nat :=
  sevenBlock! P 6395 13 2 4 24 12 vP24_36

private theorem pP24_24 :
    Dense.pack ((P.drop 24).take 12) 6395 13 2 4 vP24_36 = vP24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_24 : Dense.pack (P.drop 24) 6395 13 2 4 0 = vP24_24 :=
  Dense.suffix (start := 24) (count := 12) qP24_36 pP24_24

private noncomputable def vP24_12 : Nat :=
  sevenBlock! P 6395 13 2 4 12 12 vP24_24

private theorem pP24_12 :
    Dense.pack ((P.drop 12).take 12) 6395 13 2 4 vP24_24 = vP24_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_12 : Dense.pack (P.drop 12) 6395 13 2 4 0 = vP24_12 :=
  Dense.suffix (start := 12) (count := 12) qP24_24 pP24_12

private noncomputable def result24 : Nat :=
  sevenBlock! P 6395 13 2 4 0 12 vP24_12

private theorem pP24_0 :
    Dense.pack (P.take 12) 6395 13 2 4 vP24_12 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_0 : Dense.pack P 6395 13 2 4 0 = result24 :=
  Dense.first (count := 12) qP24_12 pP24_0

private noncomputable def vQ24_132 : Nat :=
  sevenBlock! Q 6395 13 2 4 132 5 0

private theorem qQ24_132 : Dense.pack (Q.drop 132) 6395 13 2 4 0 = vQ24_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ24_120 : Nat :=
  sevenBlock! Q 6395 13 2 4 120 12 vQ24_132

private theorem pQ24_120 :
    Dense.pack ((Q.drop 120).take 12) 6395 13 2 4 vQ24_132 = vQ24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_120 : Dense.pack (Q.drop 120) 6395 13 2 4 0 = vQ24_120 :=
  Dense.suffix (start := 120) (count := 12) qQ24_132 pQ24_120

private noncomputable def vQ24_108 : Nat :=
  sevenBlock! Q 6395 13 2 4 108 12 vQ24_120

private theorem pQ24_108 :
    Dense.pack ((Q.drop 108).take 12) 6395 13 2 4 vQ24_120 = vQ24_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_108 : Dense.pack (Q.drop 108) 6395 13 2 4 0 = vQ24_108 :=
  Dense.suffix (start := 108) (count := 12) qQ24_120 pQ24_108

private noncomputable def vQ24_96 : Nat :=
  sevenBlock! Q 6395 13 2 4 96 12 vQ24_108

private theorem pQ24_96 :
    Dense.pack ((Q.drop 96).take 12) 6395 13 2 4 vQ24_108 = vQ24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_96 : Dense.pack (Q.drop 96) 6395 13 2 4 0 = vQ24_96 :=
  Dense.suffix (start := 96) (count := 12) qQ24_108 pQ24_96

private noncomputable def vQ24_84 : Nat :=
  sevenBlock! Q 6395 13 2 4 84 12 vQ24_96

private theorem pQ24_84 :
    Dense.pack ((Q.drop 84).take 12) 6395 13 2 4 vQ24_96 = vQ24_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_84 : Dense.pack (Q.drop 84) 6395 13 2 4 0 = vQ24_84 :=
  Dense.suffix (start := 84) (count := 12) qQ24_96 pQ24_84

private noncomputable def vQ24_72 : Nat :=
  sevenBlock! Q 6395 13 2 4 72 12 vQ24_84

private theorem pQ24_72 :
    Dense.pack ((Q.drop 72).take 12) 6395 13 2 4 vQ24_84 = vQ24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_72 : Dense.pack (Q.drop 72) 6395 13 2 4 0 = vQ24_72 :=
  Dense.suffix (start := 72) (count := 12) qQ24_84 pQ24_72

private noncomputable def vQ24_60 : Nat :=
  sevenBlock! Q 6395 13 2 4 60 12 vQ24_72

private theorem pQ24_60 :
    Dense.pack ((Q.drop 60).take 12) 6395 13 2 4 vQ24_72 = vQ24_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_60 : Dense.pack (Q.drop 60) 6395 13 2 4 0 = vQ24_60 :=
  Dense.suffix (start := 60) (count := 12) qQ24_72 pQ24_60

private noncomputable def vQ24_48 : Nat :=
  sevenBlock! Q 6395 13 2 4 48 12 vQ24_60

private theorem pQ24_48 :
    Dense.pack ((Q.drop 48).take 12) 6395 13 2 4 vQ24_60 = vQ24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_48 : Dense.pack (Q.drop 48) 6395 13 2 4 0 = vQ24_48 :=
  Dense.suffix (start := 48) (count := 12) qQ24_60 pQ24_48

private noncomputable def vQ24_36 : Nat :=
  sevenBlock! Q 6395 13 2 4 36 12 vQ24_48

private theorem pQ24_36 :
    Dense.pack ((Q.drop 36).take 12) 6395 13 2 4 vQ24_48 = vQ24_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_36 : Dense.pack (Q.drop 36) 6395 13 2 4 0 = vQ24_36 :=
  Dense.suffix (start := 36) (count := 12) qQ24_48 pQ24_36

private noncomputable def vQ24_24 : Nat :=
  sevenBlock! Q 6395 13 2 4 24 12 vQ24_36

private theorem pQ24_24 :
    Dense.pack ((Q.drop 24).take 12) 6395 13 2 4 vQ24_36 = vQ24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_24 : Dense.pack (Q.drop 24) 6395 13 2 4 0 = vQ24_24 :=
  Dense.suffix (start := 24) (count := 12) qQ24_36 pQ24_24

private noncomputable def vQ24_12 : Nat :=
  sevenBlock! Q 6395 13 2 4 12 12 vQ24_24

private theorem pQ24_12 :
    Dense.pack ((Q.drop 12).take 12) 6395 13 2 4 vQ24_24 = vQ24_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_12 : Dense.pack (Q.drop 12) 6395 13 2 4 0 = vQ24_12 :=
  Dense.suffix (start := 12) (count := 12) qQ24_24 pQ24_12

private theorem pQ24_0 :
    Dense.pack (Q.take 12) 6395 13 2 4 vQ24_12 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_0 : Dense.pack Q 6395 13 2 4 0 = result24 :=
  Dense.first (count := 12) qQ24_12 pQ24_0

private theorem check24 : Dense.widePack P 6395 13 2 4 0 = Dense.widePack Q 6395 13 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP24_0,qQ24_0]

private noncomputable def vP25_132 : Nat :=
  sevenBlock! P 6395 21 2 5 132 5 0

private theorem qP25_132 : Dense.pack (P.drop 132) 6395 21 2 5 0 = vP25_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP25_120 : Nat :=
  sevenBlock! P 6395 21 2 5 120 12 vP25_132

private theorem pP25_120 :
    Dense.pack ((P.drop 120).take 12) 6395 21 2 5 vP25_132 = vP25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_120 : Dense.pack (P.drop 120) 6395 21 2 5 0 = vP25_120 :=
  Dense.suffix (start := 120) (count := 12) qP25_132 pP25_120

private noncomputable def vP25_108 : Nat :=
  sevenBlock! P 6395 21 2 5 108 12 vP25_120

private theorem pP25_108 :
    Dense.pack ((P.drop 108).take 12) 6395 21 2 5 vP25_120 = vP25_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_108 : Dense.pack (P.drop 108) 6395 21 2 5 0 = vP25_108 :=
  Dense.suffix (start := 108) (count := 12) qP25_120 pP25_108

private noncomputable def vP25_96 : Nat :=
  sevenBlock! P 6395 21 2 5 96 12 vP25_108

private theorem pP25_96 :
    Dense.pack ((P.drop 96).take 12) 6395 21 2 5 vP25_108 = vP25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_96 : Dense.pack (P.drop 96) 6395 21 2 5 0 = vP25_96 :=
  Dense.suffix (start := 96) (count := 12) qP25_108 pP25_96

private noncomputable def vP25_84 : Nat :=
  sevenBlock! P 6395 21 2 5 84 12 vP25_96

private theorem pP25_84 :
    Dense.pack ((P.drop 84).take 12) 6395 21 2 5 vP25_96 = vP25_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_84 : Dense.pack (P.drop 84) 6395 21 2 5 0 = vP25_84 :=
  Dense.suffix (start := 84) (count := 12) qP25_96 pP25_84

private noncomputable def vP25_72 : Nat :=
  sevenBlock! P 6395 21 2 5 72 12 vP25_84

private theorem pP25_72 :
    Dense.pack ((P.drop 72).take 12) 6395 21 2 5 vP25_84 = vP25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_72 : Dense.pack (P.drop 72) 6395 21 2 5 0 = vP25_72 :=
  Dense.suffix (start := 72) (count := 12) qP25_84 pP25_72

private noncomputable def vP25_60 : Nat :=
  sevenBlock! P 6395 21 2 5 60 12 vP25_72

private theorem pP25_60 :
    Dense.pack ((P.drop 60).take 12) 6395 21 2 5 vP25_72 = vP25_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_60 : Dense.pack (P.drop 60) 6395 21 2 5 0 = vP25_60 :=
  Dense.suffix (start := 60) (count := 12) qP25_72 pP25_60

private noncomputable def vP25_48 : Nat :=
  sevenBlock! P 6395 21 2 5 48 12 vP25_60

private theorem pP25_48 :
    Dense.pack ((P.drop 48).take 12) 6395 21 2 5 vP25_60 = vP25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_48 : Dense.pack (P.drop 48) 6395 21 2 5 0 = vP25_48 :=
  Dense.suffix (start := 48) (count := 12) qP25_60 pP25_48

private noncomputable def vP25_36 : Nat :=
  sevenBlock! P 6395 21 2 5 36 12 vP25_48

private theorem pP25_36 :
    Dense.pack ((P.drop 36).take 12) 6395 21 2 5 vP25_48 = vP25_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_36 : Dense.pack (P.drop 36) 6395 21 2 5 0 = vP25_36 :=
  Dense.suffix (start := 36) (count := 12) qP25_48 pP25_36

private noncomputable def vP25_24 : Nat :=
  sevenBlock! P 6395 21 2 5 24 12 vP25_36

private theorem pP25_24 :
    Dense.pack ((P.drop 24).take 12) 6395 21 2 5 vP25_36 = vP25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_24 : Dense.pack (P.drop 24) 6395 21 2 5 0 = vP25_24 :=
  Dense.suffix (start := 24) (count := 12) qP25_36 pP25_24

private noncomputable def vP25_12 : Nat :=
  sevenBlock! P 6395 21 2 5 12 12 vP25_24

private theorem pP25_12 :
    Dense.pack ((P.drop 12).take 12) 6395 21 2 5 vP25_24 = vP25_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_12 : Dense.pack (P.drop 12) 6395 21 2 5 0 = vP25_12 :=
  Dense.suffix (start := 12) (count := 12) qP25_24 pP25_12

private noncomputable def result25 : Nat :=
  sevenBlock! P 6395 21 2 5 0 12 vP25_12

private theorem pP25_0 :
    Dense.pack (P.take 12) 6395 21 2 5 vP25_12 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_0 : Dense.pack P 6395 21 2 5 0 = result25 :=
  Dense.first (count := 12) qP25_12 pP25_0

private noncomputable def vQ25_132 : Nat :=
  sevenBlock! Q 6395 21 2 5 132 5 0

private theorem qQ25_132 : Dense.pack (Q.drop 132) 6395 21 2 5 0 = vQ25_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ25_120 : Nat :=
  sevenBlock! Q 6395 21 2 5 120 12 vQ25_132

private theorem pQ25_120 :
    Dense.pack ((Q.drop 120).take 12) 6395 21 2 5 vQ25_132 = vQ25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_120 : Dense.pack (Q.drop 120) 6395 21 2 5 0 = vQ25_120 :=
  Dense.suffix (start := 120) (count := 12) qQ25_132 pQ25_120

private noncomputable def vQ25_108 : Nat :=
  sevenBlock! Q 6395 21 2 5 108 12 vQ25_120

private theorem pQ25_108 :
    Dense.pack ((Q.drop 108).take 12) 6395 21 2 5 vQ25_120 = vQ25_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_108 : Dense.pack (Q.drop 108) 6395 21 2 5 0 = vQ25_108 :=
  Dense.suffix (start := 108) (count := 12) qQ25_120 pQ25_108

private noncomputable def vQ25_96 : Nat :=
  sevenBlock! Q 6395 21 2 5 96 12 vQ25_108

private theorem pQ25_96 :
    Dense.pack ((Q.drop 96).take 12) 6395 21 2 5 vQ25_108 = vQ25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_96 : Dense.pack (Q.drop 96) 6395 21 2 5 0 = vQ25_96 :=
  Dense.suffix (start := 96) (count := 12) qQ25_108 pQ25_96

private noncomputable def vQ25_84 : Nat :=
  sevenBlock! Q 6395 21 2 5 84 12 vQ25_96

private theorem pQ25_84 :
    Dense.pack ((Q.drop 84).take 12) 6395 21 2 5 vQ25_96 = vQ25_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_84 : Dense.pack (Q.drop 84) 6395 21 2 5 0 = vQ25_84 :=
  Dense.suffix (start := 84) (count := 12) qQ25_96 pQ25_84

private noncomputable def vQ25_72 : Nat :=
  sevenBlock! Q 6395 21 2 5 72 12 vQ25_84

private theorem pQ25_72 :
    Dense.pack ((Q.drop 72).take 12) 6395 21 2 5 vQ25_84 = vQ25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_72 : Dense.pack (Q.drop 72) 6395 21 2 5 0 = vQ25_72 :=
  Dense.suffix (start := 72) (count := 12) qQ25_84 pQ25_72

private noncomputable def vQ25_60 : Nat :=
  sevenBlock! Q 6395 21 2 5 60 12 vQ25_72

private theorem pQ25_60 :
    Dense.pack ((Q.drop 60).take 12) 6395 21 2 5 vQ25_72 = vQ25_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_60 : Dense.pack (Q.drop 60) 6395 21 2 5 0 = vQ25_60 :=
  Dense.suffix (start := 60) (count := 12) qQ25_72 pQ25_60

private noncomputable def vQ25_48 : Nat :=
  sevenBlock! Q 6395 21 2 5 48 12 vQ25_60

private theorem pQ25_48 :
    Dense.pack ((Q.drop 48).take 12) 6395 21 2 5 vQ25_60 = vQ25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_48 : Dense.pack (Q.drop 48) 6395 21 2 5 0 = vQ25_48 :=
  Dense.suffix (start := 48) (count := 12) qQ25_60 pQ25_48

private noncomputable def vQ25_36 : Nat :=
  sevenBlock! Q 6395 21 2 5 36 12 vQ25_48

private theorem pQ25_36 :
    Dense.pack ((Q.drop 36).take 12) 6395 21 2 5 vQ25_48 = vQ25_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_36 : Dense.pack (Q.drop 36) 6395 21 2 5 0 = vQ25_36 :=
  Dense.suffix (start := 36) (count := 12) qQ25_48 pQ25_36

private noncomputable def vQ25_24 : Nat :=
  sevenBlock! Q 6395 21 2 5 24 12 vQ25_36

private theorem pQ25_24 :
    Dense.pack ((Q.drop 24).take 12) 6395 21 2 5 vQ25_36 = vQ25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_24 : Dense.pack (Q.drop 24) 6395 21 2 5 0 = vQ25_24 :=
  Dense.suffix (start := 24) (count := 12) qQ25_36 pQ25_24

private noncomputable def vQ25_12 : Nat :=
  sevenBlock! Q 6395 21 2 5 12 12 vQ25_24

private theorem pQ25_12 :
    Dense.pack ((Q.drop 12).take 12) 6395 21 2 5 vQ25_24 = vQ25_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_12 : Dense.pack (Q.drop 12) 6395 21 2 5 0 = vQ25_12 :=
  Dense.suffix (start := 12) (count := 12) qQ25_24 pQ25_12

private theorem pQ25_0 :
    Dense.pack (Q.take 12) 6395 21 2 5 vQ25_12 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_0 : Dense.pack Q 6395 21 2 5 0 = result25 :=
  Dense.first (count := 12) qQ25_12 pQ25_0

private theorem check25 : Dense.widePack P 6395 21 2 5 0 = Dense.widePack Q 6395 21 2 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP25_0,qQ25_0]

theorem rowB2 : Signed.testRow P Q 6395 m axis 2 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 6 := ht
  interval_cases t
  · exact Or.inr check20
  · exact Or.inr check21
  · exact Or.inr check22
  · exact Or.inr check23
  · exact Or.inr check24
  · exact Or.inr check25

end Erdos699.Peaks.Eight.Sides1602.P136
