module

public import Erdos699.EightOrd1340Poly181BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for the smaller multiplicities of form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.P181
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem lightB40 : Dense.widePack P 11443 12 4 0 0 = Dense.widePack Q 11443 12 4 0 0 := by
  decide +kernel

private noncomputable def vP41_176 : Nat :=
  sevenBlock! P 11443 29 4 1 176 6 0

private theorem qP41_176 : Dense.pack (P.drop 176) 11443 29 4 1 0 = vP41_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP41_168 : Nat :=
  sevenBlock! P 11443 29 4 1 168 8 vP41_176

private theorem pP41_168 :
    Dense.pack ((P.drop 168).take 8) 11443 29 4 1 vP41_176 = vP41_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_168 : Dense.pack (P.drop 168) 11443 29 4 1 0 = vP41_168 :=
  Dense.suffix (start := 168) (count := 8) qP41_176 pP41_168

private noncomputable def vP41_160 : Nat :=
  sevenBlock! P 11443 29 4 1 160 8 vP41_168

private theorem pP41_160 :
    Dense.pack ((P.drop 160).take 8) 11443 29 4 1 vP41_168 = vP41_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_160 : Dense.pack (P.drop 160) 11443 29 4 1 0 = vP41_160 :=
  Dense.suffix (start := 160) (count := 8) qP41_168 pP41_160

private noncomputable def vP41_152 : Nat :=
  sevenBlock! P 11443 29 4 1 152 8 vP41_160

private theorem pP41_152 :
    Dense.pack ((P.drop 152).take 8) 11443 29 4 1 vP41_160 = vP41_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_152 : Dense.pack (P.drop 152) 11443 29 4 1 0 = vP41_152 :=
  Dense.suffix (start := 152) (count := 8) qP41_160 pP41_152

private noncomputable def vP41_144 : Nat :=
  sevenBlock! P 11443 29 4 1 144 8 vP41_152

private theorem pP41_144 :
    Dense.pack ((P.drop 144).take 8) 11443 29 4 1 vP41_152 = vP41_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_144 : Dense.pack (P.drop 144) 11443 29 4 1 0 = vP41_144 :=
  Dense.suffix (start := 144) (count := 8) qP41_152 pP41_144

private noncomputable def vP41_136 : Nat :=
  sevenBlock! P 11443 29 4 1 136 8 vP41_144

private theorem pP41_136 :
    Dense.pack ((P.drop 136).take 8) 11443 29 4 1 vP41_144 = vP41_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_136 : Dense.pack (P.drop 136) 11443 29 4 1 0 = vP41_136 :=
  Dense.suffix (start := 136) (count := 8) qP41_144 pP41_136

private noncomputable def vP41_128 : Nat :=
  sevenBlock! P 11443 29 4 1 128 8 vP41_136

private theorem pP41_128 :
    Dense.pack ((P.drop 128).take 8) 11443 29 4 1 vP41_136 = vP41_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_128 : Dense.pack (P.drop 128) 11443 29 4 1 0 = vP41_128 :=
  Dense.suffix (start := 128) (count := 8) qP41_136 pP41_128

private noncomputable def vP41_120 : Nat :=
  sevenBlock! P 11443 29 4 1 120 8 vP41_128

private theorem pP41_120 :
    Dense.pack ((P.drop 120).take 8) 11443 29 4 1 vP41_128 = vP41_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_120 : Dense.pack (P.drop 120) 11443 29 4 1 0 = vP41_120 :=
  Dense.suffix (start := 120) (count := 8) qP41_128 pP41_120

private noncomputable def vP41_112 : Nat :=
  sevenBlock! P 11443 29 4 1 112 8 vP41_120

private theorem pP41_112 :
    Dense.pack ((P.drop 112).take 8) 11443 29 4 1 vP41_120 = vP41_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_112 : Dense.pack (P.drop 112) 11443 29 4 1 0 = vP41_112 :=
  Dense.suffix (start := 112) (count := 8) qP41_120 pP41_112

private noncomputable def vP41_104 : Nat :=
  sevenBlock! P 11443 29 4 1 104 8 vP41_112

private theorem pP41_104 :
    Dense.pack ((P.drop 104).take 8) 11443 29 4 1 vP41_112 = vP41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_104 : Dense.pack (P.drop 104) 11443 29 4 1 0 = vP41_104 :=
  Dense.suffix (start := 104) (count := 8) qP41_112 pP41_104

private noncomputable def vP41_96 : Nat :=
  sevenBlock! P 11443 29 4 1 96 8 vP41_104

private theorem pP41_96 :
    Dense.pack ((P.drop 96).take 8) 11443 29 4 1 vP41_104 = vP41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_96 : Dense.pack (P.drop 96) 11443 29 4 1 0 = vP41_96 :=
  Dense.suffix (start := 96) (count := 8) qP41_104 pP41_96

private noncomputable def vP41_88 : Nat :=
  sevenBlock! P 11443 29 4 1 88 8 vP41_96

private theorem pP41_88 :
    Dense.pack ((P.drop 88).take 8) 11443 29 4 1 vP41_96 = vP41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_88 : Dense.pack (P.drop 88) 11443 29 4 1 0 = vP41_88 :=
  Dense.suffix (start := 88) (count := 8) qP41_96 pP41_88

private noncomputable def vP41_80 : Nat :=
  sevenBlock! P 11443 29 4 1 80 8 vP41_88

private theorem pP41_80 :
    Dense.pack ((P.drop 80).take 8) 11443 29 4 1 vP41_88 = vP41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_80 : Dense.pack (P.drop 80) 11443 29 4 1 0 = vP41_80 :=
  Dense.suffix (start := 80) (count := 8) qP41_88 pP41_80

private noncomputable def vP41_72 : Nat :=
  sevenBlock! P 11443 29 4 1 72 8 vP41_80

private theorem pP41_72 :
    Dense.pack ((P.drop 72).take 8) 11443 29 4 1 vP41_80 = vP41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_72 : Dense.pack (P.drop 72) 11443 29 4 1 0 = vP41_72 :=
  Dense.suffix (start := 72) (count := 8) qP41_80 pP41_72

private noncomputable def vP41_64 : Nat :=
  sevenBlock! P 11443 29 4 1 64 8 vP41_72

private theorem pP41_64 :
    Dense.pack ((P.drop 64).take 8) 11443 29 4 1 vP41_72 = vP41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_64 : Dense.pack (P.drop 64) 11443 29 4 1 0 = vP41_64 :=
  Dense.suffix (start := 64) (count := 8) qP41_72 pP41_64

private noncomputable def vP41_56 : Nat :=
  sevenBlock! P 11443 29 4 1 56 8 vP41_64

private theorem pP41_56 :
    Dense.pack ((P.drop 56).take 8) 11443 29 4 1 vP41_64 = vP41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_56 : Dense.pack (P.drop 56) 11443 29 4 1 0 = vP41_56 :=
  Dense.suffix (start := 56) (count := 8) qP41_64 pP41_56

private noncomputable def vP41_48 : Nat :=
  sevenBlock! P 11443 29 4 1 48 8 vP41_56

private theorem pP41_48 :
    Dense.pack ((P.drop 48).take 8) 11443 29 4 1 vP41_56 = vP41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_48 : Dense.pack (P.drop 48) 11443 29 4 1 0 = vP41_48 :=
  Dense.suffix (start := 48) (count := 8) qP41_56 pP41_48

private noncomputable def vP41_40 : Nat :=
  sevenBlock! P 11443 29 4 1 40 8 vP41_48

private theorem pP41_40 :
    Dense.pack ((P.drop 40).take 8) 11443 29 4 1 vP41_48 = vP41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_40 : Dense.pack (P.drop 40) 11443 29 4 1 0 = vP41_40 :=
  Dense.suffix (start := 40) (count := 8) qP41_48 pP41_40

private noncomputable def vP41_32 : Nat :=
  sevenBlock! P 11443 29 4 1 32 8 vP41_40

private theorem pP41_32 :
    Dense.pack ((P.drop 32).take 8) 11443 29 4 1 vP41_40 = vP41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_32 : Dense.pack (P.drop 32) 11443 29 4 1 0 = vP41_32 :=
  Dense.suffix (start := 32) (count := 8) qP41_40 pP41_32

private noncomputable def vP41_24 : Nat :=
  sevenBlock! P 11443 29 4 1 24 8 vP41_32

private theorem pP41_24 :
    Dense.pack ((P.drop 24).take 8) 11443 29 4 1 vP41_32 = vP41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_24 : Dense.pack (P.drop 24) 11443 29 4 1 0 = vP41_24 :=
  Dense.suffix (start := 24) (count := 8) qP41_32 pP41_24

private noncomputable def vP41_16 : Nat :=
  sevenBlock! P 11443 29 4 1 16 8 vP41_24

private theorem pP41_16 :
    Dense.pack ((P.drop 16).take 8) 11443 29 4 1 vP41_24 = vP41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_16 : Dense.pack (P.drop 16) 11443 29 4 1 0 = vP41_16 :=
  Dense.suffix (start := 16) (count := 8) qP41_24 pP41_16

private noncomputable def vP41_8 : Nat :=
  sevenBlock! P 11443 29 4 1 8 8 vP41_16

private theorem pP41_8 :
    Dense.pack ((P.drop 8).take 8) 11443 29 4 1 vP41_16 = vP41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_8 : Dense.pack (P.drop 8) 11443 29 4 1 0 = vP41_8 :=
  Dense.suffix (start := 8) (count := 8) qP41_16 pP41_8

private noncomputable def result41 : Nat :=
  sevenBlock! P 11443 29 4 1 0 8 vP41_8

private theorem pP41_0 :
    Dense.pack (P.take 8) 11443 29 4 1 vP41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_0 : Dense.pack P 11443 29 4 1 0 = result41 :=
  Dense.first (count := 8) qP41_8 pP41_0

private noncomputable def vQ41_176 : Nat :=
  sevenBlock! Q 11443 29 4 1 176 6 0

private theorem qQ41_176 : Dense.pack (Q.drop 176) 11443 29 4 1 0 = vQ41_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ41_168 : Nat :=
  sevenBlock! Q 11443 29 4 1 168 8 vQ41_176

private theorem pQ41_168 :
    Dense.pack ((Q.drop 168).take 8) 11443 29 4 1 vQ41_176 = vQ41_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_168 : Dense.pack (Q.drop 168) 11443 29 4 1 0 = vQ41_168 :=
  Dense.suffix (start := 168) (count := 8) qQ41_176 pQ41_168

private noncomputable def vQ41_160 : Nat :=
  sevenBlock! Q 11443 29 4 1 160 8 vQ41_168

private theorem pQ41_160 :
    Dense.pack ((Q.drop 160).take 8) 11443 29 4 1 vQ41_168 = vQ41_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_160 : Dense.pack (Q.drop 160) 11443 29 4 1 0 = vQ41_160 :=
  Dense.suffix (start := 160) (count := 8) qQ41_168 pQ41_160

private noncomputable def vQ41_152 : Nat :=
  sevenBlock! Q 11443 29 4 1 152 8 vQ41_160

private theorem pQ41_152 :
    Dense.pack ((Q.drop 152).take 8) 11443 29 4 1 vQ41_160 = vQ41_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_152 : Dense.pack (Q.drop 152) 11443 29 4 1 0 = vQ41_152 :=
  Dense.suffix (start := 152) (count := 8) qQ41_160 pQ41_152

private noncomputable def vQ41_144 : Nat :=
  sevenBlock! Q 11443 29 4 1 144 8 vQ41_152

private theorem pQ41_144 :
    Dense.pack ((Q.drop 144).take 8) 11443 29 4 1 vQ41_152 = vQ41_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_144 : Dense.pack (Q.drop 144) 11443 29 4 1 0 = vQ41_144 :=
  Dense.suffix (start := 144) (count := 8) qQ41_152 pQ41_144

private noncomputable def vQ41_136 : Nat :=
  sevenBlock! Q 11443 29 4 1 136 8 vQ41_144

private theorem pQ41_136 :
    Dense.pack ((Q.drop 136).take 8) 11443 29 4 1 vQ41_144 = vQ41_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_136 : Dense.pack (Q.drop 136) 11443 29 4 1 0 = vQ41_136 :=
  Dense.suffix (start := 136) (count := 8) qQ41_144 pQ41_136

private noncomputable def vQ41_128 : Nat :=
  sevenBlock! Q 11443 29 4 1 128 8 vQ41_136

private theorem pQ41_128 :
    Dense.pack ((Q.drop 128).take 8) 11443 29 4 1 vQ41_136 = vQ41_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_128 : Dense.pack (Q.drop 128) 11443 29 4 1 0 = vQ41_128 :=
  Dense.suffix (start := 128) (count := 8) qQ41_136 pQ41_128

private noncomputable def vQ41_120 : Nat :=
  sevenBlock! Q 11443 29 4 1 120 8 vQ41_128

private theorem pQ41_120 :
    Dense.pack ((Q.drop 120).take 8) 11443 29 4 1 vQ41_128 = vQ41_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_120 : Dense.pack (Q.drop 120) 11443 29 4 1 0 = vQ41_120 :=
  Dense.suffix (start := 120) (count := 8) qQ41_128 pQ41_120

private noncomputable def vQ41_112 : Nat :=
  sevenBlock! Q 11443 29 4 1 112 8 vQ41_120

private theorem pQ41_112 :
    Dense.pack ((Q.drop 112).take 8) 11443 29 4 1 vQ41_120 = vQ41_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_112 : Dense.pack (Q.drop 112) 11443 29 4 1 0 = vQ41_112 :=
  Dense.suffix (start := 112) (count := 8) qQ41_120 pQ41_112

private noncomputable def vQ41_104 : Nat :=
  sevenBlock! Q 11443 29 4 1 104 8 vQ41_112

private theorem pQ41_104 :
    Dense.pack ((Q.drop 104).take 8) 11443 29 4 1 vQ41_112 = vQ41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_104 : Dense.pack (Q.drop 104) 11443 29 4 1 0 = vQ41_104 :=
  Dense.suffix (start := 104) (count := 8) qQ41_112 pQ41_104

private noncomputable def vQ41_96 : Nat :=
  sevenBlock! Q 11443 29 4 1 96 8 vQ41_104

private theorem pQ41_96 :
    Dense.pack ((Q.drop 96).take 8) 11443 29 4 1 vQ41_104 = vQ41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_96 : Dense.pack (Q.drop 96) 11443 29 4 1 0 = vQ41_96 :=
  Dense.suffix (start := 96) (count := 8) qQ41_104 pQ41_96

private noncomputable def vQ41_88 : Nat :=
  sevenBlock! Q 11443 29 4 1 88 8 vQ41_96

private theorem pQ41_88 :
    Dense.pack ((Q.drop 88).take 8) 11443 29 4 1 vQ41_96 = vQ41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_88 : Dense.pack (Q.drop 88) 11443 29 4 1 0 = vQ41_88 :=
  Dense.suffix (start := 88) (count := 8) qQ41_96 pQ41_88

private noncomputable def vQ41_80 : Nat :=
  sevenBlock! Q 11443 29 4 1 80 8 vQ41_88

private theorem pQ41_80 :
    Dense.pack ((Q.drop 80).take 8) 11443 29 4 1 vQ41_88 = vQ41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_80 : Dense.pack (Q.drop 80) 11443 29 4 1 0 = vQ41_80 :=
  Dense.suffix (start := 80) (count := 8) qQ41_88 pQ41_80

private noncomputable def vQ41_72 : Nat :=
  sevenBlock! Q 11443 29 4 1 72 8 vQ41_80

private theorem pQ41_72 :
    Dense.pack ((Q.drop 72).take 8) 11443 29 4 1 vQ41_80 = vQ41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_72 : Dense.pack (Q.drop 72) 11443 29 4 1 0 = vQ41_72 :=
  Dense.suffix (start := 72) (count := 8) qQ41_80 pQ41_72

private noncomputable def vQ41_64 : Nat :=
  sevenBlock! Q 11443 29 4 1 64 8 vQ41_72

private theorem pQ41_64 :
    Dense.pack ((Q.drop 64).take 8) 11443 29 4 1 vQ41_72 = vQ41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_64 : Dense.pack (Q.drop 64) 11443 29 4 1 0 = vQ41_64 :=
  Dense.suffix (start := 64) (count := 8) qQ41_72 pQ41_64

private noncomputable def vQ41_56 : Nat :=
  sevenBlock! Q 11443 29 4 1 56 8 vQ41_64

private theorem pQ41_56 :
    Dense.pack ((Q.drop 56).take 8) 11443 29 4 1 vQ41_64 = vQ41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_56 : Dense.pack (Q.drop 56) 11443 29 4 1 0 = vQ41_56 :=
  Dense.suffix (start := 56) (count := 8) qQ41_64 pQ41_56

private noncomputable def vQ41_48 : Nat :=
  sevenBlock! Q 11443 29 4 1 48 8 vQ41_56

private theorem pQ41_48 :
    Dense.pack ((Q.drop 48).take 8) 11443 29 4 1 vQ41_56 = vQ41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_48 : Dense.pack (Q.drop 48) 11443 29 4 1 0 = vQ41_48 :=
  Dense.suffix (start := 48) (count := 8) qQ41_56 pQ41_48

private noncomputable def vQ41_40 : Nat :=
  sevenBlock! Q 11443 29 4 1 40 8 vQ41_48

private theorem pQ41_40 :
    Dense.pack ((Q.drop 40).take 8) 11443 29 4 1 vQ41_48 = vQ41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_40 : Dense.pack (Q.drop 40) 11443 29 4 1 0 = vQ41_40 :=
  Dense.suffix (start := 40) (count := 8) qQ41_48 pQ41_40

private noncomputable def vQ41_32 : Nat :=
  sevenBlock! Q 11443 29 4 1 32 8 vQ41_40

private theorem pQ41_32 :
    Dense.pack ((Q.drop 32).take 8) 11443 29 4 1 vQ41_40 = vQ41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_32 : Dense.pack (Q.drop 32) 11443 29 4 1 0 = vQ41_32 :=
  Dense.suffix (start := 32) (count := 8) qQ41_40 pQ41_32

private noncomputable def vQ41_24 : Nat :=
  sevenBlock! Q 11443 29 4 1 24 8 vQ41_32

private theorem pQ41_24 :
    Dense.pack ((Q.drop 24).take 8) 11443 29 4 1 vQ41_32 = vQ41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_24 : Dense.pack (Q.drop 24) 11443 29 4 1 0 = vQ41_24 :=
  Dense.suffix (start := 24) (count := 8) qQ41_32 pQ41_24

private noncomputable def vQ41_16 : Nat :=
  sevenBlock! Q 11443 29 4 1 16 8 vQ41_24

private theorem pQ41_16 :
    Dense.pack ((Q.drop 16).take 8) 11443 29 4 1 vQ41_24 = vQ41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_16 : Dense.pack (Q.drop 16) 11443 29 4 1 0 = vQ41_16 :=
  Dense.suffix (start := 16) (count := 8) qQ41_24 pQ41_16

private noncomputable def vQ41_8 : Nat :=
  sevenBlock! Q 11443 29 4 1 8 8 vQ41_16

private theorem pQ41_8 :
    Dense.pack ((Q.drop 8).take 8) 11443 29 4 1 vQ41_16 = vQ41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_8 : Dense.pack (Q.drop 8) 11443 29 4 1 0 = vQ41_8 :=
  Dense.suffix (start := 8) (count := 8) qQ41_16 pQ41_8

private theorem pQ41_0 :
    Dense.pack (Q.take 8) 11443 29 4 1 vQ41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_0 : Dense.pack Q 11443 29 4 1 0 = result41 :=
  Dense.first (count := 8) qQ41_8 pQ41_0

theorem lightB41 : Dense.widePack P 11443 29 4 1 0 = Dense.widePack Q 11443 29 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP41_0,qQ41_0]

private noncomputable def vP42_176 : Nat :=
  sevenBlock! P 11443 32 4 2 176 6 0

private theorem qP42_176 : Dense.pack (P.drop 176) 11443 32 4 2 0 = vP42_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP42_168 : Nat :=
  sevenBlock! P 11443 32 4 2 168 8 vP42_176

private theorem pP42_168 :
    Dense.pack ((P.drop 168).take 8) 11443 32 4 2 vP42_176 = vP42_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_168 : Dense.pack (P.drop 168) 11443 32 4 2 0 = vP42_168 :=
  Dense.suffix (start := 168) (count := 8) qP42_176 pP42_168

private noncomputable def vP42_160 : Nat :=
  sevenBlock! P 11443 32 4 2 160 8 vP42_168

private theorem pP42_160 :
    Dense.pack ((P.drop 160).take 8) 11443 32 4 2 vP42_168 = vP42_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_160 : Dense.pack (P.drop 160) 11443 32 4 2 0 = vP42_160 :=
  Dense.suffix (start := 160) (count := 8) qP42_168 pP42_160

private noncomputable def vP42_152 : Nat :=
  sevenBlock! P 11443 32 4 2 152 8 vP42_160

private theorem pP42_152 :
    Dense.pack ((P.drop 152).take 8) 11443 32 4 2 vP42_160 = vP42_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_152 : Dense.pack (P.drop 152) 11443 32 4 2 0 = vP42_152 :=
  Dense.suffix (start := 152) (count := 8) qP42_160 pP42_152

private noncomputable def vP42_144 : Nat :=
  sevenBlock! P 11443 32 4 2 144 8 vP42_152

private theorem pP42_144 :
    Dense.pack ((P.drop 144).take 8) 11443 32 4 2 vP42_152 = vP42_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_144 : Dense.pack (P.drop 144) 11443 32 4 2 0 = vP42_144 :=
  Dense.suffix (start := 144) (count := 8) qP42_152 pP42_144

private noncomputable def vP42_136 : Nat :=
  sevenBlock! P 11443 32 4 2 136 8 vP42_144

private theorem pP42_136 :
    Dense.pack ((P.drop 136).take 8) 11443 32 4 2 vP42_144 = vP42_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_136 : Dense.pack (P.drop 136) 11443 32 4 2 0 = vP42_136 :=
  Dense.suffix (start := 136) (count := 8) qP42_144 pP42_136

private noncomputable def vP42_128 : Nat :=
  sevenBlock! P 11443 32 4 2 128 8 vP42_136

private theorem pP42_128 :
    Dense.pack ((P.drop 128).take 8) 11443 32 4 2 vP42_136 = vP42_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_128 : Dense.pack (P.drop 128) 11443 32 4 2 0 = vP42_128 :=
  Dense.suffix (start := 128) (count := 8) qP42_136 pP42_128

private noncomputable def vP42_120 : Nat :=
  sevenBlock! P 11443 32 4 2 120 8 vP42_128

private theorem pP42_120 :
    Dense.pack ((P.drop 120).take 8) 11443 32 4 2 vP42_128 = vP42_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_120 : Dense.pack (P.drop 120) 11443 32 4 2 0 = vP42_120 :=
  Dense.suffix (start := 120) (count := 8) qP42_128 pP42_120

private noncomputable def vP42_112 : Nat :=
  sevenBlock! P 11443 32 4 2 112 8 vP42_120

private theorem pP42_112 :
    Dense.pack ((P.drop 112).take 8) 11443 32 4 2 vP42_120 = vP42_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_112 : Dense.pack (P.drop 112) 11443 32 4 2 0 = vP42_112 :=
  Dense.suffix (start := 112) (count := 8) qP42_120 pP42_112

private noncomputable def vP42_104 : Nat :=
  sevenBlock! P 11443 32 4 2 104 8 vP42_112

private theorem pP42_104 :
    Dense.pack ((P.drop 104).take 8) 11443 32 4 2 vP42_112 = vP42_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_104 : Dense.pack (P.drop 104) 11443 32 4 2 0 = vP42_104 :=
  Dense.suffix (start := 104) (count := 8) qP42_112 pP42_104

private noncomputable def vP42_96 : Nat :=
  sevenBlock! P 11443 32 4 2 96 8 vP42_104

private theorem pP42_96 :
    Dense.pack ((P.drop 96).take 8) 11443 32 4 2 vP42_104 = vP42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_96 : Dense.pack (P.drop 96) 11443 32 4 2 0 = vP42_96 :=
  Dense.suffix (start := 96) (count := 8) qP42_104 pP42_96

private noncomputable def vP42_88 : Nat :=
  sevenBlock! P 11443 32 4 2 88 8 vP42_96

private theorem pP42_88 :
    Dense.pack ((P.drop 88).take 8) 11443 32 4 2 vP42_96 = vP42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_88 : Dense.pack (P.drop 88) 11443 32 4 2 0 = vP42_88 :=
  Dense.suffix (start := 88) (count := 8) qP42_96 pP42_88

private noncomputable def vP42_80 : Nat :=
  sevenBlock! P 11443 32 4 2 80 8 vP42_88

private theorem pP42_80 :
    Dense.pack ((P.drop 80).take 8) 11443 32 4 2 vP42_88 = vP42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_80 : Dense.pack (P.drop 80) 11443 32 4 2 0 = vP42_80 :=
  Dense.suffix (start := 80) (count := 8) qP42_88 pP42_80

private noncomputable def vP42_72 : Nat :=
  sevenBlock! P 11443 32 4 2 72 8 vP42_80

private theorem pP42_72 :
    Dense.pack ((P.drop 72).take 8) 11443 32 4 2 vP42_80 = vP42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_72 : Dense.pack (P.drop 72) 11443 32 4 2 0 = vP42_72 :=
  Dense.suffix (start := 72) (count := 8) qP42_80 pP42_72

private noncomputable def vP42_64 : Nat :=
  sevenBlock! P 11443 32 4 2 64 8 vP42_72

private theorem pP42_64 :
    Dense.pack ((P.drop 64).take 8) 11443 32 4 2 vP42_72 = vP42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_64 : Dense.pack (P.drop 64) 11443 32 4 2 0 = vP42_64 :=
  Dense.suffix (start := 64) (count := 8) qP42_72 pP42_64

private noncomputable def vP42_56 : Nat :=
  sevenBlock! P 11443 32 4 2 56 8 vP42_64

private theorem pP42_56 :
    Dense.pack ((P.drop 56).take 8) 11443 32 4 2 vP42_64 = vP42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_56 : Dense.pack (P.drop 56) 11443 32 4 2 0 = vP42_56 :=
  Dense.suffix (start := 56) (count := 8) qP42_64 pP42_56

private noncomputable def vP42_48 : Nat :=
  sevenBlock! P 11443 32 4 2 48 8 vP42_56

private theorem pP42_48 :
    Dense.pack ((P.drop 48).take 8) 11443 32 4 2 vP42_56 = vP42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_48 : Dense.pack (P.drop 48) 11443 32 4 2 0 = vP42_48 :=
  Dense.suffix (start := 48) (count := 8) qP42_56 pP42_48

private noncomputable def vP42_40 : Nat :=
  sevenBlock! P 11443 32 4 2 40 8 vP42_48

private theorem pP42_40 :
    Dense.pack ((P.drop 40).take 8) 11443 32 4 2 vP42_48 = vP42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_40 : Dense.pack (P.drop 40) 11443 32 4 2 0 = vP42_40 :=
  Dense.suffix (start := 40) (count := 8) qP42_48 pP42_40

private noncomputable def vP42_32 : Nat :=
  sevenBlock! P 11443 32 4 2 32 8 vP42_40

private theorem pP42_32 :
    Dense.pack ((P.drop 32).take 8) 11443 32 4 2 vP42_40 = vP42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_32 : Dense.pack (P.drop 32) 11443 32 4 2 0 = vP42_32 :=
  Dense.suffix (start := 32) (count := 8) qP42_40 pP42_32

private noncomputable def vP42_24 : Nat :=
  sevenBlock! P 11443 32 4 2 24 8 vP42_32

private theorem pP42_24 :
    Dense.pack ((P.drop 24).take 8) 11443 32 4 2 vP42_32 = vP42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_24 : Dense.pack (P.drop 24) 11443 32 4 2 0 = vP42_24 :=
  Dense.suffix (start := 24) (count := 8) qP42_32 pP42_24

private noncomputable def vP42_16 : Nat :=
  sevenBlock! P 11443 32 4 2 16 8 vP42_24

private theorem pP42_16 :
    Dense.pack ((P.drop 16).take 8) 11443 32 4 2 vP42_24 = vP42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_16 : Dense.pack (P.drop 16) 11443 32 4 2 0 = vP42_16 :=
  Dense.suffix (start := 16) (count := 8) qP42_24 pP42_16

private noncomputable def vP42_8 : Nat :=
  sevenBlock! P 11443 32 4 2 8 8 vP42_16

private theorem pP42_8 :
    Dense.pack ((P.drop 8).take 8) 11443 32 4 2 vP42_16 = vP42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_8 : Dense.pack (P.drop 8) 11443 32 4 2 0 = vP42_8 :=
  Dense.suffix (start := 8) (count := 8) qP42_16 pP42_8

private noncomputable def result42 : Nat :=
  sevenBlock! P 11443 32 4 2 0 8 vP42_8

private theorem pP42_0 :
    Dense.pack (P.take 8) 11443 32 4 2 vP42_8 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_0 : Dense.pack P 11443 32 4 2 0 = result42 :=
  Dense.first (count := 8) qP42_8 pP42_0

private noncomputable def vQ42_176 : Nat :=
  sevenBlock! Q 11443 32 4 2 176 6 0

private theorem qQ42_176 : Dense.pack (Q.drop 176) 11443 32 4 2 0 = vQ42_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ42_168 : Nat :=
  sevenBlock! Q 11443 32 4 2 168 8 vQ42_176

private theorem pQ42_168 :
    Dense.pack ((Q.drop 168).take 8) 11443 32 4 2 vQ42_176 = vQ42_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_168 : Dense.pack (Q.drop 168) 11443 32 4 2 0 = vQ42_168 :=
  Dense.suffix (start := 168) (count := 8) qQ42_176 pQ42_168

private noncomputable def vQ42_160 : Nat :=
  sevenBlock! Q 11443 32 4 2 160 8 vQ42_168

private theorem pQ42_160 :
    Dense.pack ((Q.drop 160).take 8) 11443 32 4 2 vQ42_168 = vQ42_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_160 : Dense.pack (Q.drop 160) 11443 32 4 2 0 = vQ42_160 :=
  Dense.suffix (start := 160) (count := 8) qQ42_168 pQ42_160

private noncomputable def vQ42_152 : Nat :=
  sevenBlock! Q 11443 32 4 2 152 8 vQ42_160

private theorem pQ42_152 :
    Dense.pack ((Q.drop 152).take 8) 11443 32 4 2 vQ42_160 = vQ42_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_152 : Dense.pack (Q.drop 152) 11443 32 4 2 0 = vQ42_152 :=
  Dense.suffix (start := 152) (count := 8) qQ42_160 pQ42_152

private noncomputable def vQ42_144 : Nat :=
  sevenBlock! Q 11443 32 4 2 144 8 vQ42_152

private theorem pQ42_144 :
    Dense.pack ((Q.drop 144).take 8) 11443 32 4 2 vQ42_152 = vQ42_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_144 : Dense.pack (Q.drop 144) 11443 32 4 2 0 = vQ42_144 :=
  Dense.suffix (start := 144) (count := 8) qQ42_152 pQ42_144

private noncomputable def vQ42_136 : Nat :=
  sevenBlock! Q 11443 32 4 2 136 8 vQ42_144

private theorem pQ42_136 :
    Dense.pack ((Q.drop 136).take 8) 11443 32 4 2 vQ42_144 = vQ42_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_136 : Dense.pack (Q.drop 136) 11443 32 4 2 0 = vQ42_136 :=
  Dense.suffix (start := 136) (count := 8) qQ42_144 pQ42_136

private noncomputable def vQ42_128 : Nat :=
  sevenBlock! Q 11443 32 4 2 128 8 vQ42_136

private theorem pQ42_128 :
    Dense.pack ((Q.drop 128).take 8) 11443 32 4 2 vQ42_136 = vQ42_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_128 : Dense.pack (Q.drop 128) 11443 32 4 2 0 = vQ42_128 :=
  Dense.suffix (start := 128) (count := 8) qQ42_136 pQ42_128

private noncomputable def vQ42_120 : Nat :=
  sevenBlock! Q 11443 32 4 2 120 8 vQ42_128

private theorem pQ42_120 :
    Dense.pack ((Q.drop 120).take 8) 11443 32 4 2 vQ42_128 = vQ42_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_120 : Dense.pack (Q.drop 120) 11443 32 4 2 0 = vQ42_120 :=
  Dense.suffix (start := 120) (count := 8) qQ42_128 pQ42_120

private noncomputable def vQ42_112 : Nat :=
  sevenBlock! Q 11443 32 4 2 112 8 vQ42_120

private theorem pQ42_112 :
    Dense.pack ((Q.drop 112).take 8) 11443 32 4 2 vQ42_120 = vQ42_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_112 : Dense.pack (Q.drop 112) 11443 32 4 2 0 = vQ42_112 :=
  Dense.suffix (start := 112) (count := 8) qQ42_120 pQ42_112

private noncomputable def vQ42_104 : Nat :=
  sevenBlock! Q 11443 32 4 2 104 8 vQ42_112

private theorem pQ42_104 :
    Dense.pack ((Q.drop 104).take 8) 11443 32 4 2 vQ42_112 = vQ42_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_104 : Dense.pack (Q.drop 104) 11443 32 4 2 0 = vQ42_104 :=
  Dense.suffix (start := 104) (count := 8) qQ42_112 pQ42_104

private noncomputable def vQ42_96 : Nat :=
  sevenBlock! Q 11443 32 4 2 96 8 vQ42_104

private theorem pQ42_96 :
    Dense.pack ((Q.drop 96).take 8) 11443 32 4 2 vQ42_104 = vQ42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_96 : Dense.pack (Q.drop 96) 11443 32 4 2 0 = vQ42_96 :=
  Dense.suffix (start := 96) (count := 8) qQ42_104 pQ42_96

private noncomputable def vQ42_88 : Nat :=
  sevenBlock! Q 11443 32 4 2 88 8 vQ42_96

private theorem pQ42_88 :
    Dense.pack ((Q.drop 88).take 8) 11443 32 4 2 vQ42_96 = vQ42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_88 : Dense.pack (Q.drop 88) 11443 32 4 2 0 = vQ42_88 :=
  Dense.suffix (start := 88) (count := 8) qQ42_96 pQ42_88

private noncomputable def vQ42_80 : Nat :=
  sevenBlock! Q 11443 32 4 2 80 8 vQ42_88

private theorem pQ42_80 :
    Dense.pack ((Q.drop 80).take 8) 11443 32 4 2 vQ42_88 = vQ42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_80 : Dense.pack (Q.drop 80) 11443 32 4 2 0 = vQ42_80 :=
  Dense.suffix (start := 80) (count := 8) qQ42_88 pQ42_80

private noncomputable def vQ42_72 : Nat :=
  sevenBlock! Q 11443 32 4 2 72 8 vQ42_80

private theorem pQ42_72 :
    Dense.pack ((Q.drop 72).take 8) 11443 32 4 2 vQ42_80 = vQ42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_72 : Dense.pack (Q.drop 72) 11443 32 4 2 0 = vQ42_72 :=
  Dense.suffix (start := 72) (count := 8) qQ42_80 pQ42_72

private noncomputable def vQ42_64 : Nat :=
  sevenBlock! Q 11443 32 4 2 64 8 vQ42_72

private theorem pQ42_64 :
    Dense.pack ((Q.drop 64).take 8) 11443 32 4 2 vQ42_72 = vQ42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_64 : Dense.pack (Q.drop 64) 11443 32 4 2 0 = vQ42_64 :=
  Dense.suffix (start := 64) (count := 8) qQ42_72 pQ42_64

private noncomputable def vQ42_56 : Nat :=
  sevenBlock! Q 11443 32 4 2 56 8 vQ42_64

private theorem pQ42_56 :
    Dense.pack ((Q.drop 56).take 8) 11443 32 4 2 vQ42_64 = vQ42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_56 : Dense.pack (Q.drop 56) 11443 32 4 2 0 = vQ42_56 :=
  Dense.suffix (start := 56) (count := 8) qQ42_64 pQ42_56

private noncomputable def vQ42_48 : Nat :=
  sevenBlock! Q 11443 32 4 2 48 8 vQ42_56

private theorem pQ42_48 :
    Dense.pack ((Q.drop 48).take 8) 11443 32 4 2 vQ42_56 = vQ42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_48 : Dense.pack (Q.drop 48) 11443 32 4 2 0 = vQ42_48 :=
  Dense.suffix (start := 48) (count := 8) qQ42_56 pQ42_48

private noncomputable def vQ42_40 : Nat :=
  sevenBlock! Q 11443 32 4 2 40 8 vQ42_48

private theorem pQ42_40 :
    Dense.pack ((Q.drop 40).take 8) 11443 32 4 2 vQ42_48 = vQ42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_40 : Dense.pack (Q.drop 40) 11443 32 4 2 0 = vQ42_40 :=
  Dense.suffix (start := 40) (count := 8) qQ42_48 pQ42_40

private noncomputable def vQ42_32 : Nat :=
  sevenBlock! Q 11443 32 4 2 32 8 vQ42_40

private theorem pQ42_32 :
    Dense.pack ((Q.drop 32).take 8) 11443 32 4 2 vQ42_40 = vQ42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_32 : Dense.pack (Q.drop 32) 11443 32 4 2 0 = vQ42_32 :=
  Dense.suffix (start := 32) (count := 8) qQ42_40 pQ42_32

private noncomputable def vQ42_24 : Nat :=
  sevenBlock! Q 11443 32 4 2 24 8 vQ42_32

private theorem pQ42_24 :
    Dense.pack ((Q.drop 24).take 8) 11443 32 4 2 vQ42_32 = vQ42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_24 : Dense.pack (Q.drop 24) 11443 32 4 2 0 = vQ42_24 :=
  Dense.suffix (start := 24) (count := 8) qQ42_32 pQ42_24

private noncomputable def vQ42_16 : Nat :=
  sevenBlock! Q 11443 32 4 2 16 8 vQ42_24

private theorem pQ42_16 :
    Dense.pack ((Q.drop 16).take 8) 11443 32 4 2 vQ42_24 = vQ42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_16 : Dense.pack (Q.drop 16) 11443 32 4 2 0 = vQ42_16 :=
  Dense.suffix (start := 16) (count := 8) qQ42_24 pQ42_16

private noncomputable def vQ42_8 : Nat :=
  sevenBlock! Q 11443 32 4 2 8 8 vQ42_16

private theorem pQ42_8 :
    Dense.pack ((Q.drop 8).take 8) 11443 32 4 2 vQ42_16 = vQ42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_8 : Dense.pack (Q.drop 8) 11443 32 4 2 0 = vQ42_8 :=
  Dense.suffix (start := 8) (count := 8) qQ42_16 pQ42_8

private theorem pQ42_0 :
    Dense.pack (Q.take 8) 11443 32 4 2 vQ42_8 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_0 : Dense.pack Q 11443 32 4 2 0 = result42 :=
  Dense.first (count := 8) qQ42_8 pQ42_0

theorem lightB42 : Dense.widePack P 11443 32 4 2 0 = Dense.widePack Q 11443 32 4 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP42_0,qQ42_0]

end Erdos699.Peaks.Eight.Ord1340.P181
