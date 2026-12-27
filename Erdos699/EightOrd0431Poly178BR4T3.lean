module

public import Erdos699.EightOrd0431Poly178BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (4, 3) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.P178
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP43_176 : Nat :=
  sevenBlock! P 10031 44 4 3 176 3 0

private theorem qP43_176 : Dense.pack (P.drop 176) 10031 44 4 3 0 = vP43_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP43_168 : Nat :=
  sevenBlock! P 10031 44 4 3 168 8 vP43_176

private theorem pP43_168 :
    Dense.pack ((P.drop 168).take 8) 10031 44 4 3 vP43_176 = vP43_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_168 : Dense.pack (P.drop 168) 10031 44 4 3 0 = vP43_168 :=
  Dense.suffix (start := 168) (count := 8) qP43_176 pP43_168

private noncomputable def vP43_160 : Nat :=
  sevenBlock! P 10031 44 4 3 160 8 vP43_168

private theorem pP43_160 :
    Dense.pack ((P.drop 160).take 8) 10031 44 4 3 vP43_168 = vP43_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_160 : Dense.pack (P.drop 160) 10031 44 4 3 0 = vP43_160 :=
  Dense.suffix (start := 160) (count := 8) qP43_168 pP43_160

private noncomputable def vP43_152 : Nat :=
  sevenBlock! P 10031 44 4 3 152 8 vP43_160

private theorem pP43_152 :
    Dense.pack ((P.drop 152).take 8) 10031 44 4 3 vP43_160 = vP43_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_152 : Dense.pack (P.drop 152) 10031 44 4 3 0 = vP43_152 :=
  Dense.suffix (start := 152) (count := 8) qP43_160 pP43_152

private noncomputable def vP43_144 : Nat :=
  sevenBlock! P 10031 44 4 3 144 8 vP43_152

private theorem pP43_144 :
    Dense.pack ((P.drop 144).take 8) 10031 44 4 3 vP43_152 = vP43_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_144 : Dense.pack (P.drop 144) 10031 44 4 3 0 = vP43_144 :=
  Dense.suffix (start := 144) (count := 8) qP43_152 pP43_144

private noncomputable def vP43_136 : Nat :=
  sevenBlock! P 10031 44 4 3 136 8 vP43_144

private theorem pP43_136 :
    Dense.pack ((P.drop 136).take 8) 10031 44 4 3 vP43_144 = vP43_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_136 : Dense.pack (P.drop 136) 10031 44 4 3 0 = vP43_136 :=
  Dense.suffix (start := 136) (count := 8) qP43_144 pP43_136

private noncomputable def vP43_128 : Nat :=
  sevenBlock! P 10031 44 4 3 128 8 vP43_136

private theorem pP43_128 :
    Dense.pack ((P.drop 128).take 8) 10031 44 4 3 vP43_136 = vP43_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_128 : Dense.pack (P.drop 128) 10031 44 4 3 0 = vP43_128 :=
  Dense.suffix (start := 128) (count := 8) qP43_136 pP43_128

private noncomputable def vP43_120 : Nat :=
  sevenBlock! P 10031 44 4 3 120 8 vP43_128

private theorem pP43_120 :
    Dense.pack ((P.drop 120).take 8) 10031 44 4 3 vP43_128 = vP43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_120 : Dense.pack (P.drop 120) 10031 44 4 3 0 = vP43_120 :=
  Dense.suffix (start := 120) (count := 8) qP43_128 pP43_120

private noncomputable def vP43_112 : Nat :=
  sevenBlock! P 10031 44 4 3 112 8 vP43_120

private theorem pP43_112 :
    Dense.pack ((P.drop 112).take 8) 10031 44 4 3 vP43_120 = vP43_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_112 : Dense.pack (P.drop 112) 10031 44 4 3 0 = vP43_112 :=
  Dense.suffix (start := 112) (count := 8) qP43_120 pP43_112

private noncomputable def vP43_104 : Nat :=
  sevenBlock! P 10031 44 4 3 104 8 vP43_112

private theorem pP43_104 :
    Dense.pack ((P.drop 104).take 8) 10031 44 4 3 vP43_112 = vP43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_104 : Dense.pack (P.drop 104) 10031 44 4 3 0 = vP43_104 :=
  Dense.suffix (start := 104) (count := 8) qP43_112 pP43_104

private noncomputable def vP43_96 : Nat :=
  sevenBlock! P 10031 44 4 3 96 8 vP43_104

private theorem pP43_96 :
    Dense.pack ((P.drop 96).take 8) 10031 44 4 3 vP43_104 = vP43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_96 : Dense.pack (P.drop 96) 10031 44 4 3 0 = vP43_96 :=
  Dense.suffix (start := 96) (count := 8) qP43_104 pP43_96

private noncomputable def vP43_88 : Nat :=
  sevenBlock! P 10031 44 4 3 88 8 vP43_96

private theorem pP43_88 :
    Dense.pack ((P.drop 88).take 8) 10031 44 4 3 vP43_96 = vP43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_88 : Dense.pack (P.drop 88) 10031 44 4 3 0 = vP43_88 :=
  Dense.suffix (start := 88) (count := 8) qP43_96 pP43_88

private noncomputable def vP43_80 : Nat :=
  sevenBlock! P 10031 44 4 3 80 8 vP43_88

private theorem pP43_80 :
    Dense.pack ((P.drop 80).take 8) 10031 44 4 3 vP43_88 = vP43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_80 : Dense.pack (P.drop 80) 10031 44 4 3 0 = vP43_80 :=
  Dense.suffix (start := 80) (count := 8) qP43_88 pP43_80

private noncomputable def vP43_72 : Nat :=
  sevenBlock! P 10031 44 4 3 72 8 vP43_80

private theorem pP43_72 :
    Dense.pack ((P.drop 72).take 8) 10031 44 4 3 vP43_80 = vP43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_72 : Dense.pack (P.drop 72) 10031 44 4 3 0 = vP43_72 :=
  Dense.suffix (start := 72) (count := 8) qP43_80 pP43_72

private noncomputable def vP43_64 : Nat :=
  sevenBlock! P 10031 44 4 3 64 8 vP43_72

private theorem pP43_64 :
    Dense.pack ((P.drop 64).take 8) 10031 44 4 3 vP43_72 = vP43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_64 : Dense.pack (P.drop 64) 10031 44 4 3 0 = vP43_64 :=
  Dense.suffix (start := 64) (count := 8) qP43_72 pP43_64

private noncomputable def vP43_56 : Nat :=
  sevenBlock! P 10031 44 4 3 56 8 vP43_64

private theorem pP43_56 :
    Dense.pack ((P.drop 56).take 8) 10031 44 4 3 vP43_64 = vP43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_56 : Dense.pack (P.drop 56) 10031 44 4 3 0 = vP43_56 :=
  Dense.suffix (start := 56) (count := 8) qP43_64 pP43_56

private noncomputable def vP43_48 : Nat :=
  sevenBlock! P 10031 44 4 3 48 8 vP43_56

private theorem pP43_48 :
    Dense.pack ((P.drop 48).take 8) 10031 44 4 3 vP43_56 = vP43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_48 : Dense.pack (P.drop 48) 10031 44 4 3 0 = vP43_48 :=
  Dense.suffix (start := 48) (count := 8) qP43_56 pP43_48

private noncomputable def vP43_40 : Nat :=
  sevenBlock! P 10031 44 4 3 40 8 vP43_48

private theorem pP43_40 :
    Dense.pack ((P.drop 40).take 8) 10031 44 4 3 vP43_48 = vP43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_40 : Dense.pack (P.drop 40) 10031 44 4 3 0 = vP43_40 :=
  Dense.suffix (start := 40) (count := 8) qP43_48 pP43_40

private noncomputable def vP43_32 : Nat :=
  sevenBlock! P 10031 44 4 3 32 8 vP43_40

private theorem pP43_32 :
    Dense.pack ((P.drop 32).take 8) 10031 44 4 3 vP43_40 = vP43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_32 : Dense.pack (P.drop 32) 10031 44 4 3 0 = vP43_32 :=
  Dense.suffix (start := 32) (count := 8) qP43_40 pP43_32

private noncomputable def vP43_24 : Nat :=
  sevenBlock! P 10031 44 4 3 24 8 vP43_32

private theorem pP43_24 :
    Dense.pack ((P.drop 24).take 8) 10031 44 4 3 vP43_32 = vP43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_24 : Dense.pack (P.drop 24) 10031 44 4 3 0 = vP43_24 :=
  Dense.suffix (start := 24) (count := 8) qP43_32 pP43_24

private noncomputable def vP43_16 : Nat :=
  sevenBlock! P 10031 44 4 3 16 8 vP43_24

private theorem pP43_16 :
    Dense.pack ((P.drop 16).take 8) 10031 44 4 3 vP43_24 = vP43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_16 : Dense.pack (P.drop 16) 10031 44 4 3 0 = vP43_16 :=
  Dense.suffix (start := 16) (count := 8) qP43_24 pP43_16

private noncomputable def vP43_8 : Nat :=
  sevenBlock! P 10031 44 4 3 8 8 vP43_16

private theorem pP43_8 :
    Dense.pack ((P.drop 8).take 8) 10031 44 4 3 vP43_16 = vP43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_8 : Dense.pack (P.drop 8) 10031 44 4 3 0 = vP43_8 :=
  Dense.suffix (start := 8) (count := 8) qP43_16 pP43_8

private noncomputable def result43 : Nat :=
  sevenBlock! P 10031 44 4 3 0 8 vP43_8

private theorem pP43_0 :
    Dense.pack (P.take 8) 10031 44 4 3 vP43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_0 : Dense.pack P 10031 44 4 3 0 = result43 :=
  Dense.first (count := 8) qP43_8 pP43_0

private noncomputable def vQ43_176 : Nat :=
  sevenBlock! Q 10031 44 4 3 176 3 0

private theorem qQ43_176 : Dense.pack (Q.drop 176) 10031 44 4 3 0 = vQ43_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ43_168 : Nat :=
  sevenBlock! Q 10031 44 4 3 168 8 vQ43_176

private theorem pQ43_168 :
    Dense.pack ((Q.drop 168).take 8) 10031 44 4 3 vQ43_176 = vQ43_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_168 : Dense.pack (Q.drop 168) 10031 44 4 3 0 = vQ43_168 :=
  Dense.suffix (start := 168) (count := 8) qQ43_176 pQ43_168

private noncomputable def vQ43_160 : Nat :=
  sevenBlock! Q 10031 44 4 3 160 8 vQ43_168

private theorem pQ43_160 :
    Dense.pack ((Q.drop 160).take 8) 10031 44 4 3 vQ43_168 = vQ43_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_160 : Dense.pack (Q.drop 160) 10031 44 4 3 0 = vQ43_160 :=
  Dense.suffix (start := 160) (count := 8) qQ43_168 pQ43_160

private noncomputable def vQ43_152 : Nat :=
  sevenBlock! Q 10031 44 4 3 152 8 vQ43_160

private theorem pQ43_152 :
    Dense.pack ((Q.drop 152).take 8) 10031 44 4 3 vQ43_160 = vQ43_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_152 : Dense.pack (Q.drop 152) 10031 44 4 3 0 = vQ43_152 :=
  Dense.suffix (start := 152) (count := 8) qQ43_160 pQ43_152

private noncomputable def vQ43_144 : Nat :=
  sevenBlock! Q 10031 44 4 3 144 8 vQ43_152

private theorem pQ43_144 :
    Dense.pack ((Q.drop 144).take 8) 10031 44 4 3 vQ43_152 = vQ43_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_144 : Dense.pack (Q.drop 144) 10031 44 4 3 0 = vQ43_144 :=
  Dense.suffix (start := 144) (count := 8) qQ43_152 pQ43_144

private noncomputable def vQ43_136 : Nat :=
  sevenBlock! Q 10031 44 4 3 136 8 vQ43_144

private theorem pQ43_136 :
    Dense.pack ((Q.drop 136).take 8) 10031 44 4 3 vQ43_144 = vQ43_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_136 : Dense.pack (Q.drop 136) 10031 44 4 3 0 = vQ43_136 :=
  Dense.suffix (start := 136) (count := 8) qQ43_144 pQ43_136

private noncomputable def vQ43_128 : Nat :=
  sevenBlock! Q 10031 44 4 3 128 8 vQ43_136

private theorem pQ43_128 :
    Dense.pack ((Q.drop 128).take 8) 10031 44 4 3 vQ43_136 = vQ43_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_128 : Dense.pack (Q.drop 128) 10031 44 4 3 0 = vQ43_128 :=
  Dense.suffix (start := 128) (count := 8) qQ43_136 pQ43_128

private noncomputable def vQ43_120 : Nat :=
  sevenBlock! Q 10031 44 4 3 120 8 vQ43_128

private theorem pQ43_120 :
    Dense.pack ((Q.drop 120).take 8) 10031 44 4 3 vQ43_128 = vQ43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_120 : Dense.pack (Q.drop 120) 10031 44 4 3 0 = vQ43_120 :=
  Dense.suffix (start := 120) (count := 8) qQ43_128 pQ43_120

private noncomputable def vQ43_112 : Nat :=
  sevenBlock! Q 10031 44 4 3 112 8 vQ43_120

private theorem pQ43_112 :
    Dense.pack ((Q.drop 112).take 8) 10031 44 4 3 vQ43_120 = vQ43_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_112 : Dense.pack (Q.drop 112) 10031 44 4 3 0 = vQ43_112 :=
  Dense.suffix (start := 112) (count := 8) qQ43_120 pQ43_112

private noncomputable def vQ43_104 : Nat :=
  sevenBlock! Q 10031 44 4 3 104 8 vQ43_112

private theorem pQ43_104 :
    Dense.pack ((Q.drop 104).take 8) 10031 44 4 3 vQ43_112 = vQ43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_104 : Dense.pack (Q.drop 104) 10031 44 4 3 0 = vQ43_104 :=
  Dense.suffix (start := 104) (count := 8) qQ43_112 pQ43_104

private noncomputable def vQ43_96 : Nat :=
  sevenBlock! Q 10031 44 4 3 96 8 vQ43_104

private theorem pQ43_96 :
    Dense.pack ((Q.drop 96).take 8) 10031 44 4 3 vQ43_104 = vQ43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_96 : Dense.pack (Q.drop 96) 10031 44 4 3 0 = vQ43_96 :=
  Dense.suffix (start := 96) (count := 8) qQ43_104 pQ43_96

private noncomputable def vQ43_88 : Nat :=
  sevenBlock! Q 10031 44 4 3 88 8 vQ43_96

private theorem pQ43_88 :
    Dense.pack ((Q.drop 88).take 8) 10031 44 4 3 vQ43_96 = vQ43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_88 : Dense.pack (Q.drop 88) 10031 44 4 3 0 = vQ43_88 :=
  Dense.suffix (start := 88) (count := 8) qQ43_96 pQ43_88

private noncomputable def vQ43_80 : Nat :=
  sevenBlock! Q 10031 44 4 3 80 8 vQ43_88

private theorem pQ43_80 :
    Dense.pack ((Q.drop 80).take 8) 10031 44 4 3 vQ43_88 = vQ43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_80 : Dense.pack (Q.drop 80) 10031 44 4 3 0 = vQ43_80 :=
  Dense.suffix (start := 80) (count := 8) qQ43_88 pQ43_80

private noncomputable def vQ43_72 : Nat :=
  sevenBlock! Q 10031 44 4 3 72 8 vQ43_80

private theorem pQ43_72 :
    Dense.pack ((Q.drop 72).take 8) 10031 44 4 3 vQ43_80 = vQ43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_72 : Dense.pack (Q.drop 72) 10031 44 4 3 0 = vQ43_72 :=
  Dense.suffix (start := 72) (count := 8) qQ43_80 pQ43_72

private noncomputable def vQ43_64 : Nat :=
  sevenBlock! Q 10031 44 4 3 64 8 vQ43_72

private theorem pQ43_64 :
    Dense.pack ((Q.drop 64).take 8) 10031 44 4 3 vQ43_72 = vQ43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_64 : Dense.pack (Q.drop 64) 10031 44 4 3 0 = vQ43_64 :=
  Dense.suffix (start := 64) (count := 8) qQ43_72 pQ43_64

private noncomputable def vQ43_56 : Nat :=
  sevenBlock! Q 10031 44 4 3 56 8 vQ43_64

private theorem pQ43_56 :
    Dense.pack ((Q.drop 56).take 8) 10031 44 4 3 vQ43_64 = vQ43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_56 : Dense.pack (Q.drop 56) 10031 44 4 3 0 = vQ43_56 :=
  Dense.suffix (start := 56) (count := 8) qQ43_64 pQ43_56

private noncomputable def vQ43_48 : Nat :=
  sevenBlock! Q 10031 44 4 3 48 8 vQ43_56

private theorem pQ43_48 :
    Dense.pack ((Q.drop 48).take 8) 10031 44 4 3 vQ43_56 = vQ43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_48 : Dense.pack (Q.drop 48) 10031 44 4 3 0 = vQ43_48 :=
  Dense.suffix (start := 48) (count := 8) qQ43_56 pQ43_48

private noncomputable def vQ43_40 : Nat :=
  sevenBlock! Q 10031 44 4 3 40 8 vQ43_48

private theorem pQ43_40 :
    Dense.pack ((Q.drop 40).take 8) 10031 44 4 3 vQ43_48 = vQ43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_40 : Dense.pack (Q.drop 40) 10031 44 4 3 0 = vQ43_40 :=
  Dense.suffix (start := 40) (count := 8) qQ43_48 pQ43_40

private noncomputable def vQ43_32 : Nat :=
  sevenBlock! Q 10031 44 4 3 32 8 vQ43_40

private theorem pQ43_32 :
    Dense.pack ((Q.drop 32).take 8) 10031 44 4 3 vQ43_40 = vQ43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_32 : Dense.pack (Q.drop 32) 10031 44 4 3 0 = vQ43_32 :=
  Dense.suffix (start := 32) (count := 8) qQ43_40 pQ43_32

private noncomputable def vQ43_24 : Nat :=
  sevenBlock! Q 10031 44 4 3 24 8 vQ43_32

private theorem pQ43_24 :
    Dense.pack ((Q.drop 24).take 8) 10031 44 4 3 vQ43_32 = vQ43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_24 : Dense.pack (Q.drop 24) 10031 44 4 3 0 = vQ43_24 :=
  Dense.suffix (start := 24) (count := 8) qQ43_32 pQ43_24

private noncomputable def vQ43_16 : Nat :=
  sevenBlock! Q 10031 44 4 3 16 8 vQ43_24

private theorem pQ43_16 :
    Dense.pack ((Q.drop 16).take 8) 10031 44 4 3 vQ43_24 = vQ43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_16 : Dense.pack (Q.drop 16) 10031 44 4 3 0 = vQ43_16 :=
  Dense.suffix (start := 16) (count := 8) qQ43_24 pQ43_16

private noncomputable def vQ43_8 : Nat :=
  sevenBlock! Q 10031 44 4 3 8 8 vQ43_16

private theorem pQ43_8 :
    Dense.pack ((Q.drop 8).take 8) 10031 44 4 3 vQ43_16 = vQ43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_8 : Dense.pack (Q.drop 8) 10031 44 4 3 0 = vQ43_8 :=
  Dense.suffix (start := 8) (count := 8) qQ43_16 pQ43_8

private theorem pQ43_0 :
    Dense.pack (Q.take 8) 10031 44 4 3 vQ43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_0 : Dense.pack Q 10031 44 4 3 0 = result43 :=
  Dense.first (count := 8) qQ43_8 pQ43_0

theorem verifyB43 : Dense.widePack P 10031 44 4 3 0 = Dense.widePack Q 10031 44 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP43_0,qQ43_0]

end Erdos699.Peaks.Eight.Ord0431.P178
