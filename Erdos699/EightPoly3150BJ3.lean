module

public import Erdos699.EightPoly3150BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 3
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP30_168 : Nat :=
  sevenBlock! P 4312 25 3 0 168 5 0

private theorem qP30_168 : Dense.pack (P.drop 168) 4312 25 3 0 0 = vP30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP30_160 : Nat :=
  sevenBlock! P 4312 25 3 0 160 8 vP30_168

private theorem pP30_160 :
    Dense.pack ((P.drop 160).take 8) 4312 25 3 0 vP30_168 = vP30_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_160 : Dense.pack (P.drop 160) 4312 25 3 0 0 = vP30_160 :=
  Dense.suffix (start := 160) (count := 8) qP30_168 pP30_160

private noncomputable def vP30_152 : Nat :=
  sevenBlock! P 4312 25 3 0 152 8 vP30_160

private theorem pP30_152 :
    Dense.pack ((P.drop 152).take 8) 4312 25 3 0 vP30_160 = vP30_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_152 : Dense.pack (P.drop 152) 4312 25 3 0 0 = vP30_152 :=
  Dense.suffix (start := 152) (count := 8) qP30_160 pP30_152

private noncomputable def vP30_144 : Nat :=
  sevenBlock! P 4312 25 3 0 144 8 vP30_152

private theorem pP30_144 :
    Dense.pack ((P.drop 144).take 8) 4312 25 3 0 vP30_152 = vP30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_144 : Dense.pack (P.drop 144) 4312 25 3 0 0 = vP30_144 :=
  Dense.suffix (start := 144) (count := 8) qP30_152 pP30_144

private noncomputable def vP30_136 : Nat :=
  sevenBlock! P 4312 25 3 0 136 8 vP30_144

private theorem pP30_136 :
    Dense.pack ((P.drop 136).take 8) 4312 25 3 0 vP30_144 = vP30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_136 : Dense.pack (P.drop 136) 4312 25 3 0 0 = vP30_136 :=
  Dense.suffix (start := 136) (count := 8) qP30_144 pP30_136

private noncomputable def vP30_128 : Nat :=
  sevenBlock! P 4312 25 3 0 128 8 vP30_136

private theorem pP30_128 :
    Dense.pack ((P.drop 128).take 8) 4312 25 3 0 vP30_136 = vP30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_128 : Dense.pack (P.drop 128) 4312 25 3 0 0 = vP30_128 :=
  Dense.suffix (start := 128) (count := 8) qP30_136 pP30_128

private noncomputable def vP30_120 : Nat :=
  sevenBlock! P 4312 25 3 0 120 8 vP30_128

private theorem pP30_120 :
    Dense.pack ((P.drop 120).take 8) 4312 25 3 0 vP30_128 = vP30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_120 : Dense.pack (P.drop 120) 4312 25 3 0 0 = vP30_120 :=
  Dense.suffix (start := 120) (count := 8) qP30_128 pP30_120

private noncomputable def vP30_112 : Nat :=
  sevenBlock! P 4312 25 3 0 112 8 vP30_120

private theorem pP30_112 :
    Dense.pack ((P.drop 112).take 8) 4312 25 3 0 vP30_120 = vP30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_112 : Dense.pack (P.drop 112) 4312 25 3 0 0 = vP30_112 :=
  Dense.suffix (start := 112) (count := 8) qP30_120 pP30_112

private noncomputable def vP30_104 : Nat :=
  sevenBlock! P 4312 25 3 0 104 8 vP30_112

private theorem pP30_104 :
    Dense.pack ((P.drop 104).take 8) 4312 25 3 0 vP30_112 = vP30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_104 : Dense.pack (P.drop 104) 4312 25 3 0 0 = vP30_104 :=
  Dense.suffix (start := 104) (count := 8) qP30_112 pP30_104

private noncomputable def vP30_96 : Nat :=
  sevenBlock! P 4312 25 3 0 96 8 vP30_104

private theorem pP30_96 :
    Dense.pack ((P.drop 96).take 8) 4312 25 3 0 vP30_104 = vP30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_96 : Dense.pack (P.drop 96) 4312 25 3 0 0 = vP30_96 :=
  Dense.suffix (start := 96) (count := 8) qP30_104 pP30_96

private noncomputable def vP30_88 : Nat :=
  sevenBlock! P 4312 25 3 0 88 8 vP30_96

private theorem pP30_88 :
    Dense.pack ((P.drop 88).take 8) 4312 25 3 0 vP30_96 = vP30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_88 : Dense.pack (P.drop 88) 4312 25 3 0 0 = vP30_88 :=
  Dense.suffix (start := 88) (count := 8) qP30_96 pP30_88

private noncomputable def vP30_80 : Nat :=
  sevenBlock! P 4312 25 3 0 80 8 vP30_88

private theorem pP30_80 :
    Dense.pack ((P.drop 80).take 8) 4312 25 3 0 vP30_88 = vP30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_80 : Dense.pack (P.drop 80) 4312 25 3 0 0 = vP30_80 :=
  Dense.suffix (start := 80) (count := 8) qP30_88 pP30_80

private noncomputable def vP30_72 : Nat :=
  sevenBlock! P 4312 25 3 0 72 8 vP30_80

private theorem pP30_72 :
    Dense.pack ((P.drop 72).take 8) 4312 25 3 0 vP30_80 = vP30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_72 : Dense.pack (P.drop 72) 4312 25 3 0 0 = vP30_72 :=
  Dense.suffix (start := 72) (count := 8) qP30_80 pP30_72

private noncomputable def vP30_64 : Nat :=
  sevenBlock! P 4312 25 3 0 64 8 vP30_72

private theorem pP30_64 :
    Dense.pack ((P.drop 64).take 8) 4312 25 3 0 vP30_72 = vP30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_64 : Dense.pack (P.drop 64) 4312 25 3 0 0 = vP30_64 :=
  Dense.suffix (start := 64) (count := 8) qP30_72 pP30_64

private noncomputable def vP30_56 : Nat :=
  sevenBlock! P 4312 25 3 0 56 8 vP30_64

private theorem pP30_56 :
    Dense.pack ((P.drop 56).take 8) 4312 25 3 0 vP30_64 = vP30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_56 : Dense.pack (P.drop 56) 4312 25 3 0 0 = vP30_56 :=
  Dense.suffix (start := 56) (count := 8) qP30_64 pP30_56

private noncomputable def vP30_48 : Nat :=
  sevenBlock! P 4312 25 3 0 48 8 vP30_56

private theorem pP30_48 :
    Dense.pack ((P.drop 48).take 8) 4312 25 3 0 vP30_56 = vP30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_48 : Dense.pack (P.drop 48) 4312 25 3 0 0 = vP30_48 :=
  Dense.suffix (start := 48) (count := 8) qP30_56 pP30_48

private noncomputable def vP30_40 : Nat :=
  sevenBlock! P 4312 25 3 0 40 8 vP30_48

private theorem pP30_40 :
    Dense.pack ((P.drop 40).take 8) 4312 25 3 0 vP30_48 = vP30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_40 : Dense.pack (P.drop 40) 4312 25 3 0 0 = vP30_40 :=
  Dense.suffix (start := 40) (count := 8) qP30_48 pP30_40

private noncomputable def vP30_32 : Nat :=
  sevenBlock! P 4312 25 3 0 32 8 vP30_40

private theorem pP30_32 :
    Dense.pack ((P.drop 32).take 8) 4312 25 3 0 vP30_40 = vP30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_32 : Dense.pack (P.drop 32) 4312 25 3 0 0 = vP30_32 :=
  Dense.suffix (start := 32) (count := 8) qP30_40 pP30_32

private noncomputable def vP30_24 : Nat :=
  sevenBlock! P 4312 25 3 0 24 8 vP30_32

private theorem pP30_24 :
    Dense.pack ((P.drop 24).take 8) 4312 25 3 0 vP30_32 = vP30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_24 : Dense.pack (P.drop 24) 4312 25 3 0 0 = vP30_24 :=
  Dense.suffix (start := 24) (count := 8) qP30_32 pP30_24

private noncomputable def vP30_16 : Nat :=
  sevenBlock! P 4312 25 3 0 16 8 vP30_24

private theorem pP30_16 :
    Dense.pack ((P.drop 16).take 8) 4312 25 3 0 vP30_24 = vP30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_16 : Dense.pack (P.drop 16) 4312 25 3 0 0 = vP30_16 :=
  Dense.suffix (start := 16) (count := 8) qP30_24 pP30_16

private noncomputable def vP30_8 : Nat :=
  sevenBlock! P 4312 25 3 0 8 8 vP30_16

private theorem pP30_8 :
    Dense.pack ((P.drop 8).take 8) 4312 25 3 0 vP30_16 = vP30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_8 : Dense.pack (P.drop 8) 4312 25 3 0 0 = vP30_8 :=
  Dense.suffix (start := 8) (count := 8) qP30_16 pP30_8

private noncomputable def vP30_0 : Nat :=
  sevenBlock! P 4312 25 3 0 0 8 vP30_8

private theorem pP30_0 : Dense.pack (P.take 8) 4312 25 3 0 vP30_8 = vP30_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_0 : Dense.pack P 4312 25 3 0 0 = vP30_0 :=
  Dense.first (count := 8) qP30_8 pP30_0

private noncomputable def vQ30_168 : Nat :=
  sevenBlock! Q 4312 25 3 0 168 5 0

private theorem qQ30_168 : Dense.pack (Q.drop 168) 4312 25 3 0 0 = vQ30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ30_160 : Nat :=
  sevenBlock! Q 4312 25 3 0 160 8 vQ30_168

private theorem pQ30_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 25 3 0 vQ30_168 = vQ30_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_160 : Dense.pack (Q.drop 160) 4312 25 3 0 0 = vQ30_160 :=
  Dense.suffix (start := 160) (count := 8) qQ30_168 pQ30_160

private noncomputable def vQ30_152 : Nat :=
  sevenBlock! Q 4312 25 3 0 152 8 vQ30_160

private theorem pQ30_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 25 3 0 vQ30_160 = vQ30_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_152 : Dense.pack (Q.drop 152) 4312 25 3 0 0 = vQ30_152 :=
  Dense.suffix (start := 152) (count := 8) qQ30_160 pQ30_152

private noncomputable def vQ30_144 : Nat :=
  sevenBlock! Q 4312 25 3 0 144 8 vQ30_152

private theorem pQ30_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 25 3 0 vQ30_152 = vQ30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_144 : Dense.pack (Q.drop 144) 4312 25 3 0 0 = vQ30_144 :=
  Dense.suffix (start := 144) (count := 8) qQ30_152 pQ30_144

private noncomputable def vQ30_136 : Nat :=
  sevenBlock! Q 4312 25 3 0 136 8 vQ30_144

private theorem pQ30_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 25 3 0 vQ30_144 = vQ30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_136 : Dense.pack (Q.drop 136) 4312 25 3 0 0 = vQ30_136 :=
  Dense.suffix (start := 136) (count := 8) qQ30_144 pQ30_136

private noncomputable def vQ30_128 : Nat :=
  sevenBlock! Q 4312 25 3 0 128 8 vQ30_136

private theorem pQ30_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 25 3 0 vQ30_136 = vQ30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_128 : Dense.pack (Q.drop 128) 4312 25 3 0 0 = vQ30_128 :=
  Dense.suffix (start := 128) (count := 8) qQ30_136 pQ30_128

private noncomputable def vQ30_120 : Nat :=
  sevenBlock! Q 4312 25 3 0 120 8 vQ30_128

private theorem pQ30_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 25 3 0 vQ30_128 = vQ30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_120 : Dense.pack (Q.drop 120) 4312 25 3 0 0 = vQ30_120 :=
  Dense.suffix (start := 120) (count := 8) qQ30_128 pQ30_120

private noncomputable def vQ30_112 : Nat :=
  sevenBlock! Q 4312 25 3 0 112 8 vQ30_120

private theorem pQ30_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 25 3 0 vQ30_120 = vQ30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_112 : Dense.pack (Q.drop 112) 4312 25 3 0 0 = vQ30_112 :=
  Dense.suffix (start := 112) (count := 8) qQ30_120 pQ30_112

private noncomputable def vQ30_104 : Nat :=
  sevenBlock! Q 4312 25 3 0 104 8 vQ30_112

private theorem pQ30_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 25 3 0 vQ30_112 = vQ30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_104 : Dense.pack (Q.drop 104) 4312 25 3 0 0 = vQ30_104 :=
  Dense.suffix (start := 104) (count := 8) qQ30_112 pQ30_104

private noncomputable def vQ30_96 : Nat :=
  sevenBlock! Q 4312 25 3 0 96 8 vQ30_104

private theorem pQ30_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 25 3 0 vQ30_104 = vQ30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_96 : Dense.pack (Q.drop 96) 4312 25 3 0 0 = vQ30_96 :=
  Dense.suffix (start := 96) (count := 8) qQ30_104 pQ30_96

private noncomputable def vQ30_88 : Nat :=
  sevenBlock! Q 4312 25 3 0 88 8 vQ30_96

private theorem pQ30_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 25 3 0 vQ30_96 = vQ30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_88 : Dense.pack (Q.drop 88) 4312 25 3 0 0 = vQ30_88 :=
  Dense.suffix (start := 88) (count := 8) qQ30_96 pQ30_88

private noncomputable def vQ30_80 : Nat :=
  sevenBlock! Q 4312 25 3 0 80 8 vQ30_88

private theorem pQ30_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 25 3 0 vQ30_88 = vQ30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_80 : Dense.pack (Q.drop 80) 4312 25 3 0 0 = vQ30_80 :=
  Dense.suffix (start := 80) (count := 8) qQ30_88 pQ30_80

private noncomputable def vQ30_72 : Nat :=
  sevenBlock! Q 4312 25 3 0 72 8 vQ30_80

private theorem pQ30_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 25 3 0 vQ30_80 = vQ30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_72 : Dense.pack (Q.drop 72) 4312 25 3 0 0 = vQ30_72 :=
  Dense.suffix (start := 72) (count := 8) qQ30_80 pQ30_72

private noncomputable def vQ30_64 : Nat :=
  sevenBlock! Q 4312 25 3 0 64 8 vQ30_72

private theorem pQ30_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 25 3 0 vQ30_72 = vQ30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_64 : Dense.pack (Q.drop 64) 4312 25 3 0 0 = vQ30_64 :=
  Dense.suffix (start := 64) (count := 8) qQ30_72 pQ30_64

private noncomputable def vQ30_56 : Nat :=
  sevenBlock! Q 4312 25 3 0 56 8 vQ30_64

private theorem pQ30_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 25 3 0 vQ30_64 = vQ30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_56 : Dense.pack (Q.drop 56) 4312 25 3 0 0 = vQ30_56 :=
  Dense.suffix (start := 56) (count := 8) qQ30_64 pQ30_56

private noncomputable def vQ30_48 : Nat :=
  sevenBlock! Q 4312 25 3 0 48 8 vQ30_56

private theorem pQ30_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 25 3 0 vQ30_56 = vQ30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_48 : Dense.pack (Q.drop 48) 4312 25 3 0 0 = vQ30_48 :=
  Dense.suffix (start := 48) (count := 8) qQ30_56 pQ30_48

private noncomputable def vQ30_40 : Nat :=
  sevenBlock! Q 4312 25 3 0 40 8 vQ30_48

private theorem pQ30_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 25 3 0 vQ30_48 = vQ30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_40 : Dense.pack (Q.drop 40) 4312 25 3 0 0 = vQ30_40 :=
  Dense.suffix (start := 40) (count := 8) qQ30_48 pQ30_40

private noncomputable def vQ30_32 : Nat :=
  sevenBlock! Q 4312 25 3 0 32 8 vQ30_40

private theorem pQ30_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 25 3 0 vQ30_40 = vQ30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_32 : Dense.pack (Q.drop 32) 4312 25 3 0 0 = vQ30_32 :=
  Dense.suffix (start := 32) (count := 8) qQ30_40 pQ30_32

private noncomputable def vQ30_24 : Nat :=
  sevenBlock! Q 4312 25 3 0 24 8 vQ30_32

private theorem pQ30_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 25 3 0 vQ30_32 = vQ30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_24 : Dense.pack (Q.drop 24) 4312 25 3 0 0 = vQ30_24 :=
  Dense.suffix (start := 24) (count := 8) qQ30_32 pQ30_24

private noncomputable def vQ30_16 : Nat :=
  sevenBlock! Q 4312 25 3 0 16 8 vQ30_24

private theorem pQ30_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 25 3 0 vQ30_24 = vQ30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_16 : Dense.pack (Q.drop 16) 4312 25 3 0 0 = vQ30_16 :=
  Dense.suffix (start := 16) (count := 8) qQ30_24 pQ30_16

private noncomputable def vQ30_8 : Nat :=
  sevenBlock! Q 4312 25 3 0 8 8 vQ30_16

private theorem pQ30_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 25 3 0 vQ30_16 = vQ30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_8 : Dense.pack (Q.drop 8) 4312 25 3 0 0 = vQ30_8 :=
  Dense.suffix (start := 8) (count := 8) qQ30_16 pQ30_8

private theorem pQ30_0 : Dense.pack (Q.take 8) 4312 25 3 0 vQ30_8 = vP30_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_0 : Dense.pack Q 4312 25 3 0 0 = vP30_0 :=
  Dense.first (count := 8) qQ30_8 pQ30_0

theorem joinedB30 : Dense.widePack P 4312 25 3 0 0 = Dense.widePack Q 4312 25 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP30_0.trans qQ30_0.symm

private noncomputable def vP31_168 : Nat :=
  sevenBlock! P 4312 37 3 1 168 5 0

private theorem qP31_168 : Dense.pack (P.drop 168) 4312 37 3 1 0 = vP31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP31_160 : Nat :=
  sevenBlock! P 4312 37 3 1 160 8 vP31_168

private theorem pP31_160 :
    Dense.pack ((P.drop 160).take 8) 4312 37 3 1 vP31_168 = vP31_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_160 : Dense.pack (P.drop 160) 4312 37 3 1 0 = vP31_160 :=
  Dense.suffix (start := 160) (count := 8) qP31_168 pP31_160

private noncomputable def vP31_152 : Nat :=
  sevenBlock! P 4312 37 3 1 152 8 vP31_160

private theorem pP31_152 :
    Dense.pack ((P.drop 152).take 8) 4312 37 3 1 vP31_160 = vP31_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_152 : Dense.pack (P.drop 152) 4312 37 3 1 0 = vP31_152 :=
  Dense.suffix (start := 152) (count := 8) qP31_160 pP31_152

private noncomputable def vP31_144 : Nat :=
  sevenBlock! P 4312 37 3 1 144 8 vP31_152

private theorem pP31_144 :
    Dense.pack ((P.drop 144).take 8) 4312 37 3 1 vP31_152 = vP31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_144 : Dense.pack (P.drop 144) 4312 37 3 1 0 = vP31_144 :=
  Dense.suffix (start := 144) (count := 8) qP31_152 pP31_144

private noncomputable def vP31_136 : Nat :=
  sevenBlock! P 4312 37 3 1 136 8 vP31_144

private theorem pP31_136 :
    Dense.pack ((P.drop 136).take 8) 4312 37 3 1 vP31_144 = vP31_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_136 : Dense.pack (P.drop 136) 4312 37 3 1 0 = vP31_136 :=
  Dense.suffix (start := 136) (count := 8) qP31_144 pP31_136

private noncomputable def vP31_128 : Nat :=
  sevenBlock! P 4312 37 3 1 128 8 vP31_136

private theorem pP31_128 :
    Dense.pack ((P.drop 128).take 8) 4312 37 3 1 vP31_136 = vP31_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_128 : Dense.pack (P.drop 128) 4312 37 3 1 0 = vP31_128 :=
  Dense.suffix (start := 128) (count := 8) qP31_136 pP31_128

private noncomputable def vP31_120 : Nat :=
  sevenBlock! P 4312 37 3 1 120 8 vP31_128

private theorem pP31_120 :
    Dense.pack ((P.drop 120).take 8) 4312 37 3 1 vP31_128 = vP31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_120 : Dense.pack (P.drop 120) 4312 37 3 1 0 = vP31_120 :=
  Dense.suffix (start := 120) (count := 8) qP31_128 pP31_120

private noncomputable def vP31_112 : Nat :=
  sevenBlock! P 4312 37 3 1 112 8 vP31_120

private theorem pP31_112 :
    Dense.pack ((P.drop 112).take 8) 4312 37 3 1 vP31_120 = vP31_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_112 : Dense.pack (P.drop 112) 4312 37 3 1 0 = vP31_112 :=
  Dense.suffix (start := 112) (count := 8) qP31_120 pP31_112

private noncomputable def vP31_104 : Nat :=
  sevenBlock! P 4312 37 3 1 104 8 vP31_112

private theorem pP31_104 :
    Dense.pack ((P.drop 104).take 8) 4312 37 3 1 vP31_112 = vP31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_104 : Dense.pack (P.drop 104) 4312 37 3 1 0 = vP31_104 :=
  Dense.suffix (start := 104) (count := 8) qP31_112 pP31_104

private noncomputable def vP31_96 : Nat :=
  sevenBlock! P 4312 37 3 1 96 8 vP31_104

private theorem pP31_96 :
    Dense.pack ((P.drop 96).take 8) 4312 37 3 1 vP31_104 = vP31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_96 : Dense.pack (P.drop 96) 4312 37 3 1 0 = vP31_96 :=
  Dense.suffix (start := 96) (count := 8) qP31_104 pP31_96

private noncomputable def vP31_88 : Nat :=
  sevenBlock! P 4312 37 3 1 88 8 vP31_96

private theorem pP31_88 :
    Dense.pack ((P.drop 88).take 8) 4312 37 3 1 vP31_96 = vP31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_88 : Dense.pack (P.drop 88) 4312 37 3 1 0 = vP31_88 :=
  Dense.suffix (start := 88) (count := 8) qP31_96 pP31_88

private noncomputable def vP31_80 : Nat :=
  sevenBlock! P 4312 37 3 1 80 8 vP31_88

private theorem pP31_80 :
    Dense.pack ((P.drop 80).take 8) 4312 37 3 1 vP31_88 = vP31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_80 : Dense.pack (P.drop 80) 4312 37 3 1 0 = vP31_80 :=
  Dense.suffix (start := 80) (count := 8) qP31_88 pP31_80

private noncomputable def vP31_72 : Nat :=
  sevenBlock! P 4312 37 3 1 72 8 vP31_80

private theorem pP31_72 :
    Dense.pack ((P.drop 72).take 8) 4312 37 3 1 vP31_80 = vP31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_72 : Dense.pack (P.drop 72) 4312 37 3 1 0 = vP31_72 :=
  Dense.suffix (start := 72) (count := 8) qP31_80 pP31_72

private noncomputable def vP31_64 : Nat :=
  sevenBlock! P 4312 37 3 1 64 8 vP31_72

private theorem pP31_64 :
    Dense.pack ((P.drop 64).take 8) 4312 37 3 1 vP31_72 = vP31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_64 : Dense.pack (P.drop 64) 4312 37 3 1 0 = vP31_64 :=
  Dense.suffix (start := 64) (count := 8) qP31_72 pP31_64

private noncomputable def vP31_56 : Nat :=
  sevenBlock! P 4312 37 3 1 56 8 vP31_64

private theorem pP31_56 :
    Dense.pack ((P.drop 56).take 8) 4312 37 3 1 vP31_64 = vP31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_56 : Dense.pack (P.drop 56) 4312 37 3 1 0 = vP31_56 :=
  Dense.suffix (start := 56) (count := 8) qP31_64 pP31_56

private noncomputable def vP31_48 : Nat :=
  sevenBlock! P 4312 37 3 1 48 8 vP31_56

private theorem pP31_48 :
    Dense.pack ((P.drop 48).take 8) 4312 37 3 1 vP31_56 = vP31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_48 : Dense.pack (P.drop 48) 4312 37 3 1 0 = vP31_48 :=
  Dense.suffix (start := 48) (count := 8) qP31_56 pP31_48

private noncomputable def vP31_40 : Nat :=
  sevenBlock! P 4312 37 3 1 40 8 vP31_48

private theorem pP31_40 :
    Dense.pack ((P.drop 40).take 8) 4312 37 3 1 vP31_48 = vP31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_40 : Dense.pack (P.drop 40) 4312 37 3 1 0 = vP31_40 :=
  Dense.suffix (start := 40) (count := 8) qP31_48 pP31_40

private noncomputable def vP31_32 : Nat :=
  sevenBlock! P 4312 37 3 1 32 8 vP31_40

private theorem pP31_32 :
    Dense.pack ((P.drop 32).take 8) 4312 37 3 1 vP31_40 = vP31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_32 : Dense.pack (P.drop 32) 4312 37 3 1 0 = vP31_32 :=
  Dense.suffix (start := 32) (count := 8) qP31_40 pP31_32

private noncomputable def vP31_24 : Nat :=
  sevenBlock! P 4312 37 3 1 24 8 vP31_32

private theorem pP31_24 :
    Dense.pack ((P.drop 24).take 8) 4312 37 3 1 vP31_32 = vP31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_24 : Dense.pack (P.drop 24) 4312 37 3 1 0 = vP31_24 :=
  Dense.suffix (start := 24) (count := 8) qP31_32 pP31_24

private noncomputable def vP31_16 : Nat :=
  sevenBlock! P 4312 37 3 1 16 8 vP31_24

private theorem pP31_16 :
    Dense.pack ((P.drop 16).take 8) 4312 37 3 1 vP31_24 = vP31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_16 : Dense.pack (P.drop 16) 4312 37 3 1 0 = vP31_16 :=
  Dense.suffix (start := 16) (count := 8) qP31_24 pP31_16

private noncomputable def vP31_8 : Nat :=
  sevenBlock! P 4312 37 3 1 8 8 vP31_16

private theorem pP31_8 :
    Dense.pack ((P.drop 8).take 8) 4312 37 3 1 vP31_16 = vP31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_8 : Dense.pack (P.drop 8) 4312 37 3 1 0 = vP31_8 :=
  Dense.suffix (start := 8) (count := 8) qP31_16 pP31_8

private noncomputable def vP31_0 : Nat :=
  sevenBlock! P 4312 37 3 1 0 8 vP31_8

private theorem pP31_0 : Dense.pack (P.take 8) 4312 37 3 1 vP31_8 = vP31_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_0 : Dense.pack P 4312 37 3 1 0 = vP31_0 :=
  Dense.first (count := 8) qP31_8 pP31_0

private noncomputable def vQ31_168 : Nat :=
  sevenBlock! Q 4312 37 3 1 168 5 0

private theorem qQ31_168 : Dense.pack (Q.drop 168) 4312 37 3 1 0 = vQ31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ31_160 : Nat :=
  sevenBlock! Q 4312 37 3 1 160 8 vQ31_168

private theorem pQ31_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 37 3 1 vQ31_168 = vQ31_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_160 : Dense.pack (Q.drop 160) 4312 37 3 1 0 = vQ31_160 :=
  Dense.suffix (start := 160) (count := 8) qQ31_168 pQ31_160

private noncomputable def vQ31_152 : Nat :=
  sevenBlock! Q 4312 37 3 1 152 8 vQ31_160

private theorem pQ31_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 37 3 1 vQ31_160 = vQ31_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_152 : Dense.pack (Q.drop 152) 4312 37 3 1 0 = vQ31_152 :=
  Dense.suffix (start := 152) (count := 8) qQ31_160 pQ31_152

private noncomputable def vQ31_144 : Nat :=
  sevenBlock! Q 4312 37 3 1 144 8 vQ31_152

private theorem pQ31_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 37 3 1 vQ31_152 = vQ31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_144 : Dense.pack (Q.drop 144) 4312 37 3 1 0 = vQ31_144 :=
  Dense.suffix (start := 144) (count := 8) qQ31_152 pQ31_144

private noncomputable def vQ31_136 : Nat :=
  sevenBlock! Q 4312 37 3 1 136 8 vQ31_144

private theorem pQ31_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 37 3 1 vQ31_144 = vQ31_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_136 : Dense.pack (Q.drop 136) 4312 37 3 1 0 = vQ31_136 :=
  Dense.suffix (start := 136) (count := 8) qQ31_144 pQ31_136

private noncomputable def vQ31_128 : Nat :=
  sevenBlock! Q 4312 37 3 1 128 8 vQ31_136

private theorem pQ31_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 37 3 1 vQ31_136 = vQ31_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_128 : Dense.pack (Q.drop 128) 4312 37 3 1 0 = vQ31_128 :=
  Dense.suffix (start := 128) (count := 8) qQ31_136 pQ31_128

private noncomputable def vQ31_120 : Nat :=
  sevenBlock! Q 4312 37 3 1 120 8 vQ31_128

private theorem pQ31_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 37 3 1 vQ31_128 = vQ31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_120 : Dense.pack (Q.drop 120) 4312 37 3 1 0 = vQ31_120 :=
  Dense.suffix (start := 120) (count := 8) qQ31_128 pQ31_120

private noncomputable def vQ31_112 : Nat :=
  sevenBlock! Q 4312 37 3 1 112 8 vQ31_120

private theorem pQ31_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 37 3 1 vQ31_120 = vQ31_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_112 : Dense.pack (Q.drop 112) 4312 37 3 1 0 = vQ31_112 :=
  Dense.suffix (start := 112) (count := 8) qQ31_120 pQ31_112

private noncomputable def vQ31_104 : Nat :=
  sevenBlock! Q 4312 37 3 1 104 8 vQ31_112

private theorem pQ31_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 37 3 1 vQ31_112 = vQ31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_104 : Dense.pack (Q.drop 104) 4312 37 3 1 0 = vQ31_104 :=
  Dense.suffix (start := 104) (count := 8) qQ31_112 pQ31_104

private noncomputable def vQ31_96 : Nat :=
  sevenBlock! Q 4312 37 3 1 96 8 vQ31_104

private theorem pQ31_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 37 3 1 vQ31_104 = vQ31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_96 : Dense.pack (Q.drop 96) 4312 37 3 1 0 = vQ31_96 :=
  Dense.suffix (start := 96) (count := 8) qQ31_104 pQ31_96

private noncomputable def vQ31_88 : Nat :=
  sevenBlock! Q 4312 37 3 1 88 8 vQ31_96

private theorem pQ31_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 37 3 1 vQ31_96 = vQ31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_88 : Dense.pack (Q.drop 88) 4312 37 3 1 0 = vQ31_88 :=
  Dense.suffix (start := 88) (count := 8) qQ31_96 pQ31_88

private noncomputable def vQ31_80 : Nat :=
  sevenBlock! Q 4312 37 3 1 80 8 vQ31_88

private theorem pQ31_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 37 3 1 vQ31_88 = vQ31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_80 : Dense.pack (Q.drop 80) 4312 37 3 1 0 = vQ31_80 :=
  Dense.suffix (start := 80) (count := 8) qQ31_88 pQ31_80

private noncomputable def vQ31_72 : Nat :=
  sevenBlock! Q 4312 37 3 1 72 8 vQ31_80

private theorem pQ31_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 37 3 1 vQ31_80 = vQ31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_72 : Dense.pack (Q.drop 72) 4312 37 3 1 0 = vQ31_72 :=
  Dense.suffix (start := 72) (count := 8) qQ31_80 pQ31_72

private noncomputable def vQ31_64 : Nat :=
  sevenBlock! Q 4312 37 3 1 64 8 vQ31_72

private theorem pQ31_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 37 3 1 vQ31_72 = vQ31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_64 : Dense.pack (Q.drop 64) 4312 37 3 1 0 = vQ31_64 :=
  Dense.suffix (start := 64) (count := 8) qQ31_72 pQ31_64

private noncomputable def vQ31_56 : Nat :=
  sevenBlock! Q 4312 37 3 1 56 8 vQ31_64

private theorem pQ31_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 37 3 1 vQ31_64 = vQ31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_56 : Dense.pack (Q.drop 56) 4312 37 3 1 0 = vQ31_56 :=
  Dense.suffix (start := 56) (count := 8) qQ31_64 pQ31_56

private noncomputable def vQ31_48 : Nat :=
  sevenBlock! Q 4312 37 3 1 48 8 vQ31_56

private theorem pQ31_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 37 3 1 vQ31_56 = vQ31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_48 : Dense.pack (Q.drop 48) 4312 37 3 1 0 = vQ31_48 :=
  Dense.suffix (start := 48) (count := 8) qQ31_56 pQ31_48

private noncomputable def vQ31_40 : Nat :=
  sevenBlock! Q 4312 37 3 1 40 8 vQ31_48

private theorem pQ31_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 37 3 1 vQ31_48 = vQ31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_40 : Dense.pack (Q.drop 40) 4312 37 3 1 0 = vQ31_40 :=
  Dense.suffix (start := 40) (count := 8) qQ31_48 pQ31_40

private noncomputable def vQ31_32 : Nat :=
  sevenBlock! Q 4312 37 3 1 32 8 vQ31_40

private theorem pQ31_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 37 3 1 vQ31_40 = vQ31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_32 : Dense.pack (Q.drop 32) 4312 37 3 1 0 = vQ31_32 :=
  Dense.suffix (start := 32) (count := 8) qQ31_40 pQ31_32

private noncomputable def vQ31_24 : Nat :=
  sevenBlock! Q 4312 37 3 1 24 8 vQ31_32

private theorem pQ31_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 37 3 1 vQ31_32 = vQ31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_24 : Dense.pack (Q.drop 24) 4312 37 3 1 0 = vQ31_24 :=
  Dense.suffix (start := 24) (count := 8) qQ31_32 pQ31_24

private noncomputable def vQ31_16 : Nat :=
  sevenBlock! Q 4312 37 3 1 16 8 vQ31_24

private theorem pQ31_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 37 3 1 vQ31_24 = vQ31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_16 : Dense.pack (Q.drop 16) 4312 37 3 1 0 = vQ31_16 :=
  Dense.suffix (start := 16) (count := 8) qQ31_24 pQ31_16

private noncomputable def vQ31_8 : Nat :=
  sevenBlock! Q 4312 37 3 1 8 8 vQ31_16

private theorem pQ31_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 37 3 1 vQ31_16 = vQ31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_8 : Dense.pack (Q.drop 8) 4312 37 3 1 0 = vQ31_8 :=
  Dense.suffix (start := 8) (count := 8) qQ31_16 pQ31_8

private theorem pQ31_0 : Dense.pack (Q.take 8) 4312 37 3 1 vQ31_8 = vP31_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_0 : Dense.pack Q 4312 37 3 1 0 = vP31_0 :=
  Dense.first (count := 8) qQ31_8 pQ31_0

theorem joinedB31 : Dense.widePack P 4312 37 3 1 0 = Dense.widePack Q 4312 37 3 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP31_0.trans qQ31_0.symm

private noncomputable def vP32_168 : Nat :=
  sevenBlock! P 4312 20 3 2 168 5 0

private theorem qP32_168 : Dense.pack (P.drop 168) 4312 20 3 2 0 = vP32_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP32_160 : Nat :=
  sevenBlock! P 4312 20 3 2 160 8 vP32_168

private theorem pP32_160 :
    Dense.pack ((P.drop 160).take 8) 4312 20 3 2 vP32_168 = vP32_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_160 : Dense.pack (P.drop 160) 4312 20 3 2 0 = vP32_160 :=
  Dense.suffix (start := 160) (count := 8) qP32_168 pP32_160

private noncomputable def vP32_152 : Nat :=
  sevenBlock! P 4312 20 3 2 152 8 vP32_160

private theorem pP32_152 :
    Dense.pack ((P.drop 152).take 8) 4312 20 3 2 vP32_160 = vP32_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_152 : Dense.pack (P.drop 152) 4312 20 3 2 0 = vP32_152 :=
  Dense.suffix (start := 152) (count := 8) qP32_160 pP32_152

private noncomputable def vP32_144 : Nat :=
  sevenBlock! P 4312 20 3 2 144 8 vP32_152

private theorem pP32_144 :
    Dense.pack ((P.drop 144).take 8) 4312 20 3 2 vP32_152 = vP32_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_144 : Dense.pack (P.drop 144) 4312 20 3 2 0 = vP32_144 :=
  Dense.suffix (start := 144) (count := 8) qP32_152 pP32_144

private noncomputable def vP32_136 : Nat :=
  sevenBlock! P 4312 20 3 2 136 8 vP32_144

private theorem pP32_136 :
    Dense.pack ((P.drop 136).take 8) 4312 20 3 2 vP32_144 = vP32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_136 : Dense.pack (P.drop 136) 4312 20 3 2 0 = vP32_136 :=
  Dense.suffix (start := 136) (count := 8) qP32_144 pP32_136

private noncomputable def vP32_128 : Nat :=
  sevenBlock! P 4312 20 3 2 128 8 vP32_136

private theorem pP32_128 :
    Dense.pack ((P.drop 128).take 8) 4312 20 3 2 vP32_136 = vP32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_128 : Dense.pack (P.drop 128) 4312 20 3 2 0 = vP32_128 :=
  Dense.suffix (start := 128) (count := 8) qP32_136 pP32_128

private noncomputable def vP32_120 : Nat :=
  sevenBlock! P 4312 20 3 2 120 8 vP32_128

private theorem pP32_120 :
    Dense.pack ((P.drop 120).take 8) 4312 20 3 2 vP32_128 = vP32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_120 : Dense.pack (P.drop 120) 4312 20 3 2 0 = vP32_120 :=
  Dense.suffix (start := 120) (count := 8) qP32_128 pP32_120

private noncomputable def vP32_112 : Nat :=
  sevenBlock! P 4312 20 3 2 112 8 vP32_120

private theorem pP32_112 :
    Dense.pack ((P.drop 112).take 8) 4312 20 3 2 vP32_120 = vP32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_112 : Dense.pack (P.drop 112) 4312 20 3 2 0 = vP32_112 :=
  Dense.suffix (start := 112) (count := 8) qP32_120 pP32_112

private noncomputable def vP32_104 : Nat :=
  sevenBlock! P 4312 20 3 2 104 8 vP32_112

private theorem pP32_104 :
    Dense.pack ((P.drop 104).take 8) 4312 20 3 2 vP32_112 = vP32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_104 : Dense.pack (P.drop 104) 4312 20 3 2 0 = vP32_104 :=
  Dense.suffix (start := 104) (count := 8) qP32_112 pP32_104

private noncomputable def vP32_96 : Nat :=
  sevenBlock! P 4312 20 3 2 96 8 vP32_104

private theorem pP32_96 :
    Dense.pack ((P.drop 96).take 8) 4312 20 3 2 vP32_104 = vP32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_96 : Dense.pack (P.drop 96) 4312 20 3 2 0 = vP32_96 :=
  Dense.suffix (start := 96) (count := 8) qP32_104 pP32_96

private noncomputable def vP32_88 : Nat :=
  sevenBlock! P 4312 20 3 2 88 8 vP32_96

private theorem pP32_88 :
    Dense.pack ((P.drop 88).take 8) 4312 20 3 2 vP32_96 = vP32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_88 : Dense.pack (P.drop 88) 4312 20 3 2 0 = vP32_88 :=
  Dense.suffix (start := 88) (count := 8) qP32_96 pP32_88

private noncomputable def vP32_80 : Nat :=
  sevenBlock! P 4312 20 3 2 80 8 vP32_88

private theorem pP32_80 :
    Dense.pack ((P.drop 80).take 8) 4312 20 3 2 vP32_88 = vP32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_80 : Dense.pack (P.drop 80) 4312 20 3 2 0 = vP32_80 :=
  Dense.suffix (start := 80) (count := 8) qP32_88 pP32_80

private noncomputable def vP32_72 : Nat :=
  sevenBlock! P 4312 20 3 2 72 8 vP32_80

private theorem pP32_72 :
    Dense.pack ((P.drop 72).take 8) 4312 20 3 2 vP32_80 = vP32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_72 : Dense.pack (P.drop 72) 4312 20 3 2 0 = vP32_72 :=
  Dense.suffix (start := 72) (count := 8) qP32_80 pP32_72

private noncomputable def vP32_64 : Nat :=
  sevenBlock! P 4312 20 3 2 64 8 vP32_72

private theorem pP32_64 :
    Dense.pack ((P.drop 64).take 8) 4312 20 3 2 vP32_72 = vP32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_64 : Dense.pack (P.drop 64) 4312 20 3 2 0 = vP32_64 :=
  Dense.suffix (start := 64) (count := 8) qP32_72 pP32_64

private noncomputable def vP32_56 : Nat :=
  sevenBlock! P 4312 20 3 2 56 8 vP32_64

private theorem pP32_56 :
    Dense.pack ((P.drop 56).take 8) 4312 20 3 2 vP32_64 = vP32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_56 : Dense.pack (P.drop 56) 4312 20 3 2 0 = vP32_56 :=
  Dense.suffix (start := 56) (count := 8) qP32_64 pP32_56

private noncomputable def vP32_48 : Nat :=
  sevenBlock! P 4312 20 3 2 48 8 vP32_56

private theorem pP32_48 :
    Dense.pack ((P.drop 48).take 8) 4312 20 3 2 vP32_56 = vP32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_48 : Dense.pack (P.drop 48) 4312 20 3 2 0 = vP32_48 :=
  Dense.suffix (start := 48) (count := 8) qP32_56 pP32_48

private noncomputable def vP32_40 : Nat :=
  sevenBlock! P 4312 20 3 2 40 8 vP32_48

private theorem pP32_40 :
    Dense.pack ((P.drop 40).take 8) 4312 20 3 2 vP32_48 = vP32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_40 : Dense.pack (P.drop 40) 4312 20 3 2 0 = vP32_40 :=
  Dense.suffix (start := 40) (count := 8) qP32_48 pP32_40

private noncomputable def vP32_32 : Nat :=
  sevenBlock! P 4312 20 3 2 32 8 vP32_40

private theorem pP32_32 :
    Dense.pack ((P.drop 32).take 8) 4312 20 3 2 vP32_40 = vP32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_32 : Dense.pack (P.drop 32) 4312 20 3 2 0 = vP32_32 :=
  Dense.suffix (start := 32) (count := 8) qP32_40 pP32_32

private noncomputable def vP32_24 : Nat :=
  sevenBlock! P 4312 20 3 2 24 8 vP32_32

private theorem pP32_24 :
    Dense.pack ((P.drop 24).take 8) 4312 20 3 2 vP32_32 = vP32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_24 : Dense.pack (P.drop 24) 4312 20 3 2 0 = vP32_24 :=
  Dense.suffix (start := 24) (count := 8) qP32_32 pP32_24

private noncomputable def vP32_16 : Nat :=
  sevenBlock! P 4312 20 3 2 16 8 vP32_24

private theorem pP32_16 :
    Dense.pack ((P.drop 16).take 8) 4312 20 3 2 vP32_24 = vP32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_16 : Dense.pack (P.drop 16) 4312 20 3 2 0 = vP32_16 :=
  Dense.suffix (start := 16) (count := 8) qP32_24 pP32_16

private noncomputable def vP32_8 : Nat :=
  sevenBlock! P 4312 20 3 2 8 8 vP32_16

private theorem pP32_8 :
    Dense.pack ((P.drop 8).take 8) 4312 20 3 2 vP32_16 = vP32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_8 : Dense.pack (P.drop 8) 4312 20 3 2 0 = vP32_8 :=
  Dense.suffix (start := 8) (count := 8) qP32_16 pP32_8

private noncomputable def vP32_0 : Nat :=
  sevenBlock! P 4312 20 3 2 0 8 vP32_8

private theorem pP32_0 : Dense.pack (P.take 8) 4312 20 3 2 vP32_8 = vP32_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_0 : Dense.pack P 4312 20 3 2 0 = vP32_0 :=
  Dense.first (count := 8) qP32_8 pP32_0

private noncomputable def vQ32_168 : Nat :=
  sevenBlock! Q 4312 20 3 2 168 5 0

private theorem qQ32_168 : Dense.pack (Q.drop 168) 4312 20 3 2 0 = vQ32_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ32_160 : Nat :=
  sevenBlock! Q 4312 20 3 2 160 8 vQ32_168

private theorem pQ32_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 20 3 2 vQ32_168 = vQ32_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_160 : Dense.pack (Q.drop 160) 4312 20 3 2 0 = vQ32_160 :=
  Dense.suffix (start := 160) (count := 8) qQ32_168 pQ32_160

private noncomputable def vQ32_152 : Nat :=
  sevenBlock! Q 4312 20 3 2 152 8 vQ32_160

private theorem pQ32_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 20 3 2 vQ32_160 = vQ32_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_152 : Dense.pack (Q.drop 152) 4312 20 3 2 0 = vQ32_152 :=
  Dense.suffix (start := 152) (count := 8) qQ32_160 pQ32_152

private noncomputable def vQ32_144 : Nat :=
  sevenBlock! Q 4312 20 3 2 144 8 vQ32_152

private theorem pQ32_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 20 3 2 vQ32_152 = vQ32_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_144 : Dense.pack (Q.drop 144) 4312 20 3 2 0 = vQ32_144 :=
  Dense.suffix (start := 144) (count := 8) qQ32_152 pQ32_144

private noncomputable def vQ32_136 : Nat :=
  sevenBlock! Q 4312 20 3 2 136 8 vQ32_144

private theorem pQ32_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 20 3 2 vQ32_144 = vQ32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_136 : Dense.pack (Q.drop 136) 4312 20 3 2 0 = vQ32_136 :=
  Dense.suffix (start := 136) (count := 8) qQ32_144 pQ32_136

private noncomputable def vQ32_128 : Nat :=
  sevenBlock! Q 4312 20 3 2 128 8 vQ32_136

private theorem pQ32_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 20 3 2 vQ32_136 = vQ32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_128 : Dense.pack (Q.drop 128) 4312 20 3 2 0 = vQ32_128 :=
  Dense.suffix (start := 128) (count := 8) qQ32_136 pQ32_128

private noncomputable def vQ32_120 : Nat :=
  sevenBlock! Q 4312 20 3 2 120 8 vQ32_128

private theorem pQ32_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 20 3 2 vQ32_128 = vQ32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_120 : Dense.pack (Q.drop 120) 4312 20 3 2 0 = vQ32_120 :=
  Dense.suffix (start := 120) (count := 8) qQ32_128 pQ32_120

private noncomputable def vQ32_112 : Nat :=
  sevenBlock! Q 4312 20 3 2 112 8 vQ32_120

private theorem pQ32_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 20 3 2 vQ32_120 = vQ32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_112 : Dense.pack (Q.drop 112) 4312 20 3 2 0 = vQ32_112 :=
  Dense.suffix (start := 112) (count := 8) qQ32_120 pQ32_112

private noncomputable def vQ32_104 : Nat :=
  sevenBlock! Q 4312 20 3 2 104 8 vQ32_112

private theorem pQ32_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 20 3 2 vQ32_112 = vQ32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_104 : Dense.pack (Q.drop 104) 4312 20 3 2 0 = vQ32_104 :=
  Dense.suffix (start := 104) (count := 8) qQ32_112 pQ32_104

private noncomputable def vQ32_96 : Nat :=
  sevenBlock! Q 4312 20 3 2 96 8 vQ32_104

private theorem pQ32_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 20 3 2 vQ32_104 = vQ32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_96 : Dense.pack (Q.drop 96) 4312 20 3 2 0 = vQ32_96 :=
  Dense.suffix (start := 96) (count := 8) qQ32_104 pQ32_96

private noncomputable def vQ32_88 : Nat :=
  sevenBlock! Q 4312 20 3 2 88 8 vQ32_96

private theorem pQ32_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 20 3 2 vQ32_96 = vQ32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_88 : Dense.pack (Q.drop 88) 4312 20 3 2 0 = vQ32_88 :=
  Dense.suffix (start := 88) (count := 8) qQ32_96 pQ32_88

private noncomputable def vQ32_80 : Nat :=
  sevenBlock! Q 4312 20 3 2 80 8 vQ32_88

private theorem pQ32_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 20 3 2 vQ32_88 = vQ32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_80 : Dense.pack (Q.drop 80) 4312 20 3 2 0 = vQ32_80 :=
  Dense.suffix (start := 80) (count := 8) qQ32_88 pQ32_80

private noncomputable def vQ32_72 : Nat :=
  sevenBlock! Q 4312 20 3 2 72 8 vQ32_80

private theorem pQ32_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 20 3 2 vQ32_80 = vQ32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_72 : Dense.pack (Q.drop 72) 4312 20 3 2 0 = vQ32_72 :=
  Dense.suffix (start := 72) (count := 8) qQ32_80 pQ32_72

private noncomputable def vQ32_64 : Nat :=
  sevenBlock! Q 4312 20 3 2 64 8 vQ32_72

private theorem pQ32_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 20 3 2 vQ32_72 = vQ32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_64 : Dense.pack (Q.drop 64) 4312 20 3 2 0 = vQ32_64 :=
  Dense.suffix (start := 64) (count := 8) qQ32_72 pQ32_64

private noncomputable def vQ32_56 : Nat :=
  sevenBlock! Q 4312 20 3 2 56 8 vQ32_64

private theorem pQ32_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 20 3 2 vQ32_64 = vQ32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_56 : Dense.pack (Q.drop 56) 4312 20 3 2 0 = vQ32_56 :=
  Dense.suffix (start := 56) (count := 8) qQ32_64 pQ32_56

private noncomputable def vQ32_48 : Nat :=
  sevenBlock! Q 4312 20 3 2 48 8 vQ32_56

private theorem pQ32_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 20 3 2 vQ32_56 = vQ32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_48 : Dense.pack (Q.drop 48) 4312 20 3 2 0 = vQ32_48 :=
  Dense.suffix (start := 48) (count := 8) qQ32_56 pQ32_48

private noncomputable def vQ32_40 : Nat :=
  sevenBlock! Q 4312 20 3 2 40 8 vQ32_48

private theorem pQ32_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 20 3 2 vQ32_48 = vQ32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_40 : Dense.pack (Q.drop 40) 4312 20 3 2 0 = vQ32_40 :=
  Dense.suffix (start := 40) (count := 8) qQ32_48 pQ32_40

private noncomputable def vQ32_32 : Nat :=
  sevenBlock! Q 4312 20 3 2 32 8 vQ32_40

private theorem pQ32_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 20 3 2 vQ32_40 = vQ32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_32 : Dense.pack (Q.drop 32) 4312 20 3 2 0 = vQ32_32 :=
  Dense.suffix (start := 32) (count := 8) qQ32_40 pQ32_32

private noncomputable def vQ32_24 : Nat :=
  sevenBlock! Q 4312 20 3 2 24 8 vQ32_32

private theorem pQ32_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 20 3 2 vQ32_32 = vQ32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_24 : Dense.pack (Q.drop 24) 4312 20 3 2 0 = vQ32_24 :=
  Dense.suffix (start := 24) (count := 8) qQ32_32 pQ32_24

private noncomputable def vQ32_16 : Nat :=
  sevenBlock! Q 4312 20 3 2 16 8 vQ32_24

private theorem pQ32_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 20 3 2 vQ32_24 = vQ32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_16 : Dense.pack (Q.drop 16) 4312 20 3 2 0 = vQ32_16 :=
  Dense.suffix (start := 16) (count := 8) qQ32_24 pQ32_16

private noncomputable def vQ32_8 : Nat :=
  sevenBlock! Q 4312 20 3 2 8 8 vQ32_16

private theorem pQ32_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 20 3 2 vQ32_16 = vQ32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_8 : Dense.pack (Q.drop 8) 4312 20 3 2 0 = vQ32_8 :=
  Dense.suffix (start := 8) (count := 8) qQ32_16 pQ32_8

private theorem pQ32_0 : Dense.pack (Q.take 8) 4312 20 3 2 vQ32_8 = vP32_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_0 : Dense.pack Q 4312 20 3 2 0 = vP32_0 :=
  Dense.first (count := 8) qQ32_8 pQ32_0

theorem joinedB32 : Dense.widePack P 4312 20 3 2 0 = Dense.widePack Q 4312 20 3 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP32_0.trans qQ32_0.symm

private noncomputable def vP33_168 : Nat :=
  sevenBlock! P 4312 45 3 3 168 5 0

private theorem qP33_168 : Dense.pack (P.drop 168) 4312 45 3 3 0 = vP33_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP33_160 : Nat :=
  sevenBlock! P 4312 45 3 3 160 8 vP33_168

private theorem pP33_160 :
    Dense.pack ((P.drop 160).take 8) 4312 45 3 3 vP33_168 = vP33_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_160 : Dense.pack (P.drop 160) 4312 45 3 3 0 = vP33_160 :=
  Dense.suffix (start := 160) (count := 8) qP33_168 pP33_160

private noncomputable def vP33_152 : Nat :=
  sevenBlock! P 4312 45 3 3 152 8 vP33_160

private theorem pP33_152 :
    Dense.pack ((P.drop 152).take 8) 4312 45 3 3 vP33_160 = vP33_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_152 : Dense.pack (P.drop 152) 4312 45 3 3 0 = vP33_152 :=
  Dense.suffix (start := 152) (count := 8) qP33_160 pP33_152

private noncomputable def vP33_144 : Nat :=
  sevenBlock! P 4312 45 3 3 144 8 vP33_152

private theorem pP33_144 :
    Dense.pack ((P.drop 144).take 8) 4312 45 3 3 vP33_152 = vP33_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_144 : Dense.pack (P.drop 144) 4312 45 3 3 0 = vP33_144 :=
  Dense.suffix (start := 144) (count := 8) qP33_152 pP33_144

private noncomputable def vP33_136 : Nat :=
  sevenBlock! P 4312 45 3 3 136 8 vP33_144

private theorem pP33_136 :
    Dense.pack ((P.drop 136).take 8) 4312 45 3 3 vP33_144 = vP33_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_136 : Dense.pack (P.drop 136) 4312 45 3 3 0 = vP33_136 :=
  Dense.suffix (start := 136) (count := 8) qP33_144 pP33_136

private noncomputable def vP33_128 : Nat :=
  sevenBlock! P 4312 45 3 3 128 8 vP33_136

private theorem pP33_128 :
    Dense.pack ((P.drop 128).take 8) 4312 45 3 3 vP33_136 = vP33_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_128 : Dense.pack (P.drop 128) 4312 45 3 3 0 = vP33_128 :=
  Dense.suffix (start := 128) (count := 8) qP33_136 pP33_128

private noncomputable def vP33_120 : Nat :=
  sevenBlock! P 4312 45 3 3 120 8 vP33_128

private theorem pP33_120 :
    Dense.pack ((P.drop 120).take 8) 4312 45 3 3 vP33_128 = vP33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_120 : Dense.pack (P.drop 120) 4312 45 3 3 0 = vP33_120 :=
  Dense.suffix (start := 120) (count := 8) qP33_128 pP33_120

private noncomputable def vP33_112 : Nat :=
  sevenBlock! P 4312 45 3 3 112 8 vP33_120

private theorem pP33_112 :
    Dense.pack ((P.drop 112).take 8) 4312 45 3 3 vP33_120 = vP33_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_112 : Dense.pack (P.drop 112) 4312 45 3 3 0 = vP33_112 :=
  Dense.suffix (start := 112) (count := 8) qP33_120 pP33_112

private noncomputable def vP33_104 : Nat :=
  sevenBlock! P 4312 45 3 3 104 8 vP33_112

private theorem pP33_104 :
    Dense.pack ((P.drop 104).take 8) 4312 45 3 3 vP33_112 = vP33_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_104 : Dense.pack (P.drop 104) 4312 45 3 3 0 = vP33_104 :=
  Dense.suffix (start := 104) (count := 8) qP33_112 pP33_104

private noncomputable def vP33_96 : Nat :=
  sevenBlock! P 4312 45 3 3 96 8 vP33_104

private theorem pP33_96 :
    Dense.pack ((P.drop 96).take 8) 4312 45 3 3 vP33_104 = vP33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_96 : Dense.pack (P.drop 96) 4312 45 3 3 0 = vP33_96 :=
  Dense.suffix (start := 96) (count := 8) qP33_104 pP33_96

private noncomputable def vP33_88 : Nat :=
  sevenBlock! P 4312 45 3 3 88 8 vP33_96

private theorem pP33_88 :
    Dense.pack ((P.drop 88).take 8) 4312 45 3 3 vP33_96 = vP33_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_88 : Dense.pack (P.drop 88) 4312 45 3 3 0 = vP33_88 :=
  Dense.suffix (start := 88) (count := 8) qP33_96 pP33_88

private noncomputable def vP33_80 : Nat :=
  sevenBlock! P 4312 45 3 3 80 8 vP33_88

private theorem pP33_80 :
    Dense.pack ((P.drop 80).take 8) 4312 45 3 3 vP33_88 = vP33_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_80 : Dense.pack (P.drop 80) 4312 45 3 3 0 = vP33_80 :=
  Dense.suffix (start := 80) (count := 8) qP33_88 pP33_80

private noncomputable def vP33_72 : Nat :=
  sevenBlock! P 4312 45 3 3 72 8 vP33_80

private theorem pP33_72 :
    Dense.pack ((P.drop 72).take 8) 4312 45 3 3 vP33_80 = vP33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_72 : Dense.pack (P.drop 72) 4312 45 3 3 0 = vP33_72 :=
  Dense.suffix (start := 72) (count := 8) qP33_80 pP33_72

private noncomputable def vP33_64 : Nat :=
  sevenBlock! P 4312 45 3 3 64 8 vP33_72

private theorem pP33_64 :
    Dense.pack ((P.drop 64).take 8) 4312 45 3 3 vP33_72 = vP33_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_64 : Dense.pack (P.drop 64) 4312 45 3 3 0 = vP33_64 :=
  Dense.suffix (start := 64) (count := 8) qP33_72 pP33_64

private noncomputable def vP33_56 : Nat :=
  sevenBlock! P 4312 45 3 3 56 8 vP33_64

private theorem pP33_56 :
    Dense.pack ((P.drop 56).take 8) 4312 45 3 3 vP33_64 = vP33_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_56 : Dense.pack (P.drop 56) 4312 45 3 3 0 = vP33_56 :=
  Dense.suffix (start := 56) (count := 8) qP33_64 pP33_56

private noncomputable def vP33_48 : Nat :=
  sevenBlock! P 4312 45 3 3 48 8 vP33_56

private theorem pP33_48 :
    Dense.pack ((P.drop 48).take 8) 4312 45 3 3 vP33_56 = vP33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_48 : Dense.pack (P.drop 48) 4312 45 3 3 0 = vP33_48 :=
  Dense.suffix (start := 48) (count := 8) qP33_56 pP33_48

private noncomputable def vP33_40 : Nat :=
  sevenBlock! P 4312 45 3 3 40 8 vP33_48

private theorem pP33_40 :
    Dense.pack ((P.drop 40).take 8) 4312 45 3 3 vP33_48 = vP33_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_40 : Dense.pack (P.drop 40) 4312 45 3 3 0 = vP33_40 :=
  Dense.suffix (start := 40) (count := 8) qP33_48 pP33_40

private noncomputable def vP33_32 : Nat :=
  sevenBlock! P 4312 45 3 3 32 8 vP33_40

private theorem pP33_32 :
    Dense.pack ((P.drop 32).take 8) 4312 45 3 3 vP33_40 = vP33_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_32 : Dense.pack (P.drop 32) 4312 45 3 3 0 = vP33_32 :=
  Dense.suffix (start := 32) (count := 8) qP33_40 pP33_32

private noncomputable def vP33_24 : Nat :=
  sevenBlock! P 4312 45 3 3 24 8 vP33_32

private theorem pP33_24 :
    Dense.pack ((P.drop 24).take 8) 4312 45 3 3 vP33_32 = vP33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_24 : Dense.pack (P.drop 24) 4312 45 3 3 0 = vP33_24 :=
  Dense.suffix (start := 24) (count := 8) qP33_32 pP33_24

private noncomputable def vP33_16 : Nat :=
  sevenBlock! P 4312 45 3 3 16 8 vP33_24

private theorem pP33_16 :
    Dense.pack ((P.drop 16).take 8) 4312 45 3 3 vP33_24 = vP33_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_16 : Dense.pack (P.drop 16) 4312 45 3 3 0 = vP33_16 :=
  Dense.suffix (start := 16) (count := 8) qP33_24 pP33_16

private noncomputable def vP33_8 : Nat :=
  sevenBlock! P 4312 45 3 3 8 8 vP33_16

private theorem pP33_8 :
    Dense.pack ((P.drop 8).take 8) 4312 45 3 3 vP33_16 = vP33_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_8 : Dense.pack (P.drop 8) 4312 45 3 3 0 = vP33_8 :=
  Dense.suffix (start := 8) (count := 8) qP33_16 pP33_8

private noncomputable def vP33_0 : Nat :=
  sevenBlock! P 4312 45 3 3 0 8 vP33_8

private theorem pP33_0 : Dense.pack (P.take 8) 4312 45 3 3 vP33_8 = vP33_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_0 : Dense.pack P 4312 45 3 3 0 = vP33_0 :=
  Dense.first (count := 8) qP33_8 pP33_0

private noncomputable def vQ33_168 : Nat :=
  sevenBlock! Q 4312 45 3 3 168 5 0

private theorem qQ33_168 : Dense.pack (Q.drop 168) 4312 45 3 3 0 = vQ33_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ33_160 : Nat :=
  sevenBlock! Q 4312 45 3 3 160 8 vQ33_168

private theorem pQ33_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 45 3 3 vQ33_168 = vQ33_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_160 : Dense.pack (Q.drop 160) 4312 45 3 3 0 = vQ33_160 :=
  Dense.suffix (start := 160) (count := 8) qQ33_168 pQ33_160

private noncomputable def vQ33_152 : Nat :=
  sevenBlock! Q 4312 45 3 3 152 8 vQ33_160

private theorem pQ33_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 45 3 3 vQ33_160 = vQ33_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_152 : Dense.pack (Q.drop 152) 4312 45 3 3 0 = vQ33_152 :=
  Dense.suffix (start := 152) (count := 8) qQ33_160 pQ33_152

private noncomputable def vQ33_144 : Nat :=
  sevenBlock! Q 4312 45 3 3 144 8 vQ33_152

private theorem pQ33_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 45 3 3 vQ33_152 = vQ33_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_144 : Dense.pack (Q.drop 144) 4312 45 3 3 0 = vQ33_144 :=
  Dense.suffix (start := 144) (count := 8) qQ33_152 pQ33_144

private noncomputable def vQ33_136 : Nat :=
  sevenBlock! Q 4312 45 3 3 136 8 vQ33_144

private theorem pQ33_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 45 3 3 vQ33_144 = vQ33_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_136 : Dense.pack (Q.drop 136) 4312 45 3 3 0 = vQ33_136 :=
  Dense.suffix (start := 136) (count := 8) qQ33_144 pQ33_136

private noncomputable def vQ33_128 : Nat :=
  sevenBlock! Q 4312 45 3 3 128 8 vQ33_136

private theorem pQ33_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 45 3 3 vQ33_136 = vQ33_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_128 : Dense.pack (Q.drop 128) 4312 45 3 3 0 = vQ33_128 :=
  Dense.suffix (start := 128) (count := 8) qQ33_136 pQ33_128

private noncomputable def vQ33_120 : Nat :=
  sevenBlock! Q 4312 45 3 3 120 8 vQ33_128

private theorem pQ33_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 45 3 3 vQ33_128 = vQ33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_120 : Dense.pack (Q.drop 120) 4312 45 3 3 0 = vQ33_120 :=
  Dense.suffix (start := 120) (count := 8) qQ33_128 pQ33_120

private noncomputable def vQ33_112 : Nat :=
  sevenBlock! Q 4312 45 3 3 112 8 vQ33_120

private theorem pQ33_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 45 3 3 vQ33_120 = vQ33_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_112 : Dense.pack (Q.drop 112) 4312 45 3 3 0 = vQ33_112 :=
  Dense.suffix (start := 112) (count := 8) qQ33_120 pQ33_112

private noncomputable def vQ33_104 : Nat :=
  sevenBlock! Q 4312 45 3 3 104 8 vQ33_112

private theorem pQ33_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 45 3 3 vQ33_112 = vQ33_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_104 : Dense.pack (Q.drop 104) 4312 45 3 3 0 = vQ33_104 :=
  Dense.suffix (start := 104) (count := 8) qQ33_112 pQ33_104

private noncomputable def vQ33_96 : Nat :=
  sevenBlock! Q 4312 45 3 3 96 8 vQ33_104

private theorem pQ33_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 45 3 3 vQ33_104 = vQ33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_96 : Dense.pack (Q.drop 96) 4312 45 3 3 0 = vQ33_96 :=
  Dense.suffix (start := 96) (count := 8) qQ33_104 pQ33_96

private noncomputable def vQ33_88 : Nat :=
  sevenBlock! Q 4312 45 3 3 88 8 vQ33_96

private theorem pQ33_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 45 3 3 vQ33_96 = vQ33_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_88 : Dense.pack (Q.drop 88) 4312 45 3 3 0 = vQ33_88 :=
  Dense.suffix (start := 88) (count := 8) qQ33_96 pQ33_88

private noncomputable def vQ33_80 : Nat :=
  sevenBlock! Q 4312 45 3 3 80 8 vQ33_88

private theorem pQ33_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 45 3 3 vQ33_88 = vQ33_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_80 : Dense.pack (Q.drop 80) 4312 45 3 3 0 = vQ33_80 :=
  Dense.suffix (start := 80) (count := 8) qQ33_88 pQ33_80

private noncomputable def vQ33_72 : Nat :=
  sevenBlock! Q 4312 45 3 3 72 8 vQ33_80

private theorem pQ33_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 45 3 3 vQ33_80 = vQ33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_72 : Dense.pack (Q.drop 72) 4312 45 3 3 0 = vQ33_72 :=
  Dense.suffix (start := 72) (count := 8) qQ33_80 pQ33_72

private noncomputable def vQ33_64 : Nat :=
  sevenBlock! Q 4312 45 3 3 64 8 vQ33_72

private theorem pQ33_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 45 3 3 vQ33_72 = vQ33_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_64 : Dense.pack (Q.drop 64) 4312 45 3 3 0 = vQ33_64 :=
  Dense.suffix (start := 64) (count := 8) qQ33_72 pQ33_64

private noncomputable def vQ33_56 : Nat :=
  sevenBlock! Q 4312 45 3 3 56 8 vQ33_64

private theorem pQ33_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 45 3 3 vQ33_64 = vQ33_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_56 : Dense.pack (Q.drop 56) 4312 45 3 3 0 = vQ33_56 :=
  Dense.suffix (start := 56) (count := 8) qQ33_64 pQ33_56

private noncomputable def vQ33_48 : Nat :=
  sevenBlock! Q 4312 45 3 3 48 8 vQ33_56

private theorem pQ33_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 45 3 3 vQ33_56 = vQ33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_48 : Dense.pack (Q.drop 48) 4312 45 3 3 0 = vQ33_48 :=
  Dense.suffix (start := 48) (count := 8) qQ33_56 pQ33_48

private noncomputable def vQ33_40 : Nat :=
  sevenBlock! Q 4312 45 3 3 40 8 vQ33_48

private theorem pQ33_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 45 3 3 vQ33_48 = vQ33_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_40 : Dense.pack (Q.drop 40) 4312 45 3 3 0 = vQ33_40 :=
  Dense.suffix (start := 40) (count := 8) qQ33_48 pQ33_40

private noncomputable def vQ33_32 : Nat :=
  sevenBlock! Q 4312 45 3 3 32 8 vQ33_40

private theorem pQ33_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 45 3 3 vQ33_40 = vQ33_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_32 : Dense.pack (Q.drop 32) 4312 45 3 3 0 = vQ33_32 :=
  Dense.suffix (start := 32) (count := 8) qQ33_40 pQ33_32

private noncomputable def vQ33_24 : Nat :=
  sevenBlock! Q 4312 45 3 3 24 8 vQ33_32

private theorem pQ33_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 45 3 3 vQ33_32 = vQ33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_24 : Dense.pack (Q.drop 24) 4312 45 3 3 0 = vQ33_24 :=
  Dense.suffix (start := 24) (count := 8) qQ33_32 pQ33_24

private noncomputable def vQ33_16 : Nat :=
  sevenBlock! Q 4312 45 3 3 16 8 vQ33_24

private theorem pQ33_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 45 3 3 vQ33_24 = vQ33_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_16 : Dense.pack (Q.drop 16) 4312 45 3 3 0 = vQ33_16 :=
  Dense.suffix (start := 16) (count := 8) qQ33_24 pQ33_16

private noncomputable def vQ33_8 : Nat :=
  sevenBlock! Q 4312 45 3 3 8 8 vQ33_16

private theorem pQ33_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 45 3 3 vQ33_16 = vQ33_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_8 : Dense.pack (Q.drop 8) 4312 45 3 3 0 = vQ33_8 :=
  Dense.suffix (start := 8) (count := 8) qQ33_16 pQ33_8

private theorem pQ33_0 : Dense.pack (Q.take 8) 4312 45 3 3 vQ33_8 = vP33_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_0 : Dense.pack Q 4312 45 3 3 0 = vP33_0 :=
  Dense.first (count := 8) qQ33_8 pQ33_0

theorem joinedB33 : Dense.widePack P 4312 45 3 3 0 = Dense.widePack Q 4312 45 3 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP33_0.trans qQ33_0.symm

private noncomputable def vP34_168 : Nat :=
  sevenBlock! P 4312 43 3 4 168 5 0

private theorem qP34_168 : Dense.pack (P.drop 168) 4312 43 3 4 0 = vP34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP34_160 : Nat :=
  sevenBlock! P 4312 43 3 4 160 8 vP34_168

private theorem pP34_160 :
    Dense.pack ((P.drop 160).take 8) 4312 43 3 4 vP34_168 = vP34_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_160 : Dense.pack (P.drop 160) 4312 43 3 4 0 = vP34_160 :=
  Dense.suffix (start := 160) (count := 8) qP34_168 pP34_160

private noncomputable def vP34_152 : Nat :=
  sevenBlock! P 4312 43 3 4 152 8 vP34_160

private theorem pP34_152 :
    Dense.pack ((P.drop 152).take 8) 4312 43 3 4 vP34_160 = vP34_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_152 : Dense.pack (P.drop 152) 4312 43 3 4 0 = vP34_152 :=
  Dense.suffix (start := 152) (count := 8) qP34_160 pP34_152

private noncomputable def vP34_144 : Nat :=
  sevenBlock! P 4312 43 3 4 144 8 vP34_152

private theorem pP34_144 :
    Dense.pack ((P.drop 144).take 8) 4312 43 3 4 vP34_152 = vP34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_144 : Dense.pack (P.drop 144) 4312 43 3 4 0 = vP34_144 :=
  Dense.suffix (start := 144) (count := 8) qP34_152 pP34_144

private noncomputable def vP34_136 : Nat :=
  sevenBlock! P 4312 43 3 4 136 8 vP34_144

private theorem pP34_136 :
    Dense.pack ((P.drop 136).take 8) 4312 43 3 4 vP34_144 = vP34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_136 : Dense.pack (P.drop 136) 4312 43 3 4 0 = vP34_136 :=
  Dense.suffix (start := 136) (count := 8) qP34_144 pP34_136

private noncomputable def vP34_128 : Nat :=
  sevenBlock! P 4312 43 3 4 128 8 vP34_136

private theorem pP34_128 :
    Dense.pack ((P.drop 128).take 8) 4312 43 3 4 vP34_136 = vP34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_128 : Dense.pack (P.drop 128) 4312 43 3 4 0 = vP34_128 :=
  Dense.suffix (start := 128) (count := 8) qP34_136 pP34_128

private noncomputable def vP34_120 : Nat :=
  sevenBlock! P 4312 43 3 4 120 8 vP34_128

private theorem pP34_120 :
    Dense.pack ((P.drop 120).take 8) 4312 43 3 4 vP34_128 = vP34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_120 : Dense.pack (P.drop 120) 4312 43 3 4 0 = vP34_120 :=
  Dense.suffix (start := 120) (count := 8) qP34_128 pP34_120

private noncomputable def vP34_112 : Nat :=
  sevenBlock! P 4312 43 3 4 112 8 vP34_120

private theorem pP34_112 :
    Dense.pack ((P.drop 112).take 8) 4312 43 3 4 vP34_120 = vP34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_112 : Dense.pack (P.drop 112) 4312 43 3 4 0 = vP34_112 :=
  Dense.suffix (start := 112) (count := 8) qP34_120 pP34_112

private noncomputable def vP34_104 : Nat :=
  sevenBlock! P 4312 43 3 4 104 8 vP34_112

private theorem pP34_104 :
    Dense.pack ((P.drop 104).take 8) 4312 43 3 4 vP34_112 = vP34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_104 : Dense.pack (P.drop 104) 4312 43 3 4 0 = vP34_104 :=
  Dense.suffix (start := 104) (count := 8) qP34_112 pP34_104

private noncomputable def vP34_96 : Nat :=
  sevenBlock! P 4312 43 3 4 96 8 vP34_104

private theorem pP34_96 :
    Dense.pack ((P.drop 96).take 8) 4312 43 3 4 vP34_104 = vP34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_96 : Dense.pack (P.drop 96) 4312 43 3 4 0 = vP34_96 :=
  Dense.suffix (start := 96) (count := 8) qP34_104 pP34_96

private noncomputable def vP34_88 : Nat :=
  sevenBlock! P 4312 43 3 4 88 8 vP34_96

private theorem pP34_88 :
    Dense.pack ((P.drop 88).take 8) 4312 43 3 4 vP34_96 = vP34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_88 : Dense.pack (P.drop 88) 4312 43 3 4 0 = vP34_88 :=
  Dense.suffix (start := 88) (count := 8) qP34_96 pP34_88

private noncomputable def vP34_80 : Nat :=
  sevenBlock! P 4312 43 3 4 80 8 vP34_88

private theorem pP34_80 :
    Dense.pack ((P.drop 80).take 8) 4312 43 3 4 vP34_88 = vP34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_80 : Dense.pack (P.drop 80) 4312 43 3 4 0 = vP34_80 :=
  Dense.suffix (start := 80) (count := 8) qP34_88 pP34_80

private noncomputable def vP34_72 : Nat :=
  sevenBlock! P 4312 43 3 4 72 8 vP34_80

private theorem pP34_72 :
    Dense.pack ((P.drop 72).take 8) 4312 43 3 4 vP34_80 = vP34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_72 : Dense.pack (P.drop 72) 4312 43 3 4 0 = vP34_72 :=
  Dense.suffix (start := 72) (count := 8) qP34_80 pP34_72

private noncomputable def vP34_64 : Nat :=
  sevenBlock! P 4312 43 3 4 64 8 vP34_72

private theorem pP34_64 :
    Dense.pack ((P.drop 64).take 8) 4312 43 3 4 vP34_72 = vP34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_64 : Dense.pack (P.drop 64) 4312 43 3 4 0 = vP34_64 :=
  Dense.suffix (start := 64) (count := 8) qP34_72 pP34_64

private noncomputable def vP34_56 : Nat :=
  sevenBlock! P 4312 43 3 4 56 8 vP34_64

private theorem pP34_56 :
    Dense.pack ((P.drop 56).take 8) 4312 43 3 4 vP34_64 = vP34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_56 : Dense.pack (P.drop 56) 4312 43 3 4 0 = vP34_56 :=
  Dense.suffix (start := 56) (count := 8) qP34_64 pP34_56

private noncomputable def vP34_48 : Nat :=
  sevenBlock! P 4312 43 3 4 48 8 vP34_56

private theorem pP34_48 :
    Dense.pack ((P.drop 48).take 8) 4312 43 3 4 vP34_56 = vP34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_48 : Dense.pack (P.drop 48) 4312 43 3 4 0 = vP34_48 :=
  Dense.suffix (start := 48) (count := 8) qP34_56 pP34_48

private noncomputable def vP34_40 : Nat :=
  sevenBlock! P 4312 43 3 4 40 8 vP34_48

private theorem pP34_40 :
    Dense.pack ((P.drop 40).take 8) 4312 43 3 4 vP34_48 = vP34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_40 : Dense.pack (P.drop 40) 4312 43 3 4 0 = vP34_40 :=
  Dense.suffix (start := 40) (count := 8) qP34_48 pP34_40

private noncomputable def vP34_32 : Nat :=
  sevenBlock! P 4312 43 3 4 32 8 vP34_40

private theorem pP34_32 :
    Dense.pack ((P.drop 32).take 8) 4312 43 3 4 vP34_40 = vP34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_32 : Dense.pack (P.drop 32) 4312 43 3 4 0 = vP34_32 :=
  Dense.suffix (start := 32) (count := 8) qP34_40 pP34_32

private noncomputable def vP34_24 : Nat :=
  sevenBlock! P 4312 43 3 4 24 8 vP34_32

private theorem pP34_24 :
    Dense.pack ((P.drop 24).take 8) 4312 43 3 4 vP34_32 = vP34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_24 : Dense.pack (P.drop 24) 4312 43 3 4 0 = vP34_24 :=
  Dense.suffix (start := 24) (count := 8) qP34_32 pP34_24

private noncomputable def vP34_16 : Nat :=
  sevenBlock! P 4312 43 3 4 16 8 vP34_24

private theorem pP34_16 :
    Dense.pack ((P.drop 16).take 8) 4312 43 3 4 vP34_24 = vP34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_16 : Dense.pack (P.drop 16) 4312 43 3 4 0 = vP34_16 :=
  Dense.suffix (start := 16) (count := 8) qP34_24 pP34_16

private noncomputable def vP34_8 : Nat :=
  sevenBlock! P 4312 43 3 4 8 8 vP34_16

private theorem pP34_8 :
    Dense.pack ((P.drop 8).take 8) 4312 43 3 4 vP34_16 = vP34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_8 : Dense.pack (P.drop 8) 4312 43 3 4 0 = vP34_8 :=
  Dense.suffix (start := 8) (count := 8) qP34_16 pP34_8

private noncomputable def vP34_0 : Nat :=
  sevenBlock! P 4312 43 3 4 0 8 vP34_8

private theorem pP34_0 : Dense.pack (P.take 8) 4312 43 3 4 vP34_8 = vP34_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_0 : Dense.pack P 4312 43 3 4 0 = vP34_0 :=
  Dense.first (count := 8) qP34_8 pP34_0

private noncomputable def vQ34_168 : Nat :=
  sevenBlock! Q 4312 43 3 4 168 5 0

private theorem qQ34_168 : Dense.pack (Q.drop 168) 4312 43 3 4 0 = vQ34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ34_160 : Nat :=
  sevenBlock! Q 4312 43 3 4 160 8 vQ34_168

private theorem pQ34_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 43 3 4 vQ34_168 = vQ34_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_160 : Dense.pack (Q.drop 160) 4312 43 3 4 0 = vQ34_160 :=
  Dense.suffix (start := 160) (count := 8) qQ34_168 pQ34_160

private noncomputable def vQ34_152 : Nat :=
  sevenBlock! Q 4312 43 3 4 152 8 vQ34_160

private theorem pQ34_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 43 3 4 vQ34_160 = vQ34_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_152 : Dense.pack (Q.drop 152) 4312 43 3 4 0 = vQ34_152 :=
  Dense.suffix (start := 152) (count := 8) qQ34_160 pQ34_152

private noncomputable def vQ34_144 : Nat :=
  sevenBlock! Q 4312 43 3 4 144 8 vQ34_152

private theorem pQ34_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 43 3 4 vQ34_152 = vQ34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_144 : Dense.pack (Q.drop 144) 4312 43 3 4 0 = vQ34_144 :=
  Dense.suffix (start := 144) (count := 8) qQ34_152 pQ34_144

private noncomputable def vQ34_136 : Nat :=
  sevenBlock! Q 4312 43 3 4 136 8 vQ34_144

private theorem pQ34_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 43 3 4 vQ34_144 = vQ34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_136 : Dense.pack (Q.drop 136) 4312 43 3 4 0 = vQ34_136 :=
  Dense.suffix (start := 136) (count := 8) qQ34_144 pQ34_136

private noncomputable def vQ34_128 : Nat :=
  sevenBlock! Q 4312 43 3 4 128 8 vQ34_136

private theorem pQ34_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 43 3 4 vQ34_136 = vQ34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_128 : Dense.pack (Q.drop 128) 4312 43 3 4 0 = vQ34_128 :=
  Dense.suffix (start := 128) (count := 8) qQ34_136 pQ34_128

private noncomputable def vQ34_120 : Nat :=
  sevenBlock! Q 4312 43 3 4 120 8 vQ34_128

private theorem pQ34_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 43 3 4 vQ34_128 = vQ34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_120 : Dense.pack (Q.drop 120) 4312 43 3 4 0 = vQ34_120 :=
  Dense.suffix (start := 120) (count := 8) qQ34_128 pQ34_120

private noncomputable def vQ34_112 : Nat :=
  sevenBlock! Q 4312 43 3 4 112 8 vQ34_120

private theorem pQ34_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 43 3 4 vQ34_120 = vQ34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_112 : Dense.pack (Q.drop 112) 4312 43 3 4 0 = vQ34_112 :=
  Dense.suffix (start := 112) (count := 8) qQ34_120 pQ34_112

private noncomputable def vQ34_104 : Nat :=
  sevenBlock! Q 4312 43 3 4 104 8 vQ34_112

private theorem pQ34_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 43 3 4 vQ34_112 = vQ34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_104 : Dense.pack (Q.drop 104) 4312 43 3 4 0 = vQ34_104 :=
  Dense.suffix (start := 104) (count := 8) qQ34_112 pQ34_104

private noncomputable def vQ34_96 : Nat :=
  sevenBlock! Q 4312 43 3 4 96 8 vQ34_104

private theorem pQ34_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 43 3 4 vQ34_104 = vQ34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_96 : Dense.pack (Q.drop 96) 4312 43 3 4 0 = vQ34_96 :=
  Dense.suffix (start := 96) (count := 8) qQ34_104 pQ34_96

private noncomputable def vQ34_88 : Nat :=
  sevenBlock! Q 4312 43 3 4 88 8 vQ34_96

private theorem pQ34_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 43 3 4 vQ34_96 = vQ34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_88 : Dense.pack (Q.drop 88) 4312 43 3 4 0 = vQ34_88 :=
  Dense.suffix (start := 88) (count := 8) qQ34_96 pQ34_88

private noncomputable def vQ34_80 : Nat :=
  sevenBlock! Q 4312 43 3 4 80 8 vQ34_88

private theorem pQ34_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 43 3 4 vQ34_88 = vQ34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_80 : Dense.pack (Q.drop 80) 4312 43 3 4 0 = vQ34_80 :=
  Dense.suffix (start := 80) (count := 8) qQ34_88 pQ34_80

private noncomputable def vQ34_72 : Nat :=
  sevenBlock! Q 4312 43 3 4 72 8 vQ34_80

private theorem pQ34_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 43 3 4 vQ34_80 = vQ34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_72 : Dense.pack (Q.drop 72) 4312 43 3 4 0 = vQ34_72 :=
  Dense.suffix (start := 72) (count := 8) qQ34_80 pQ34_72

private noncomputable def vQ34_64 : Nat :=
  sevenBlock! Q 4312 43 3 4 64 8 vQ34_72

private theorem pQ34_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 43 3 4 vQ34_72 = vQ34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_64 : Dense.pack (Q.drop 64) 4312 43 3 4 0 = vQ34_64 :=
  Dense.suffix (start := 64) (count := 8) qQ34_72 pQ34_64

private noncomputable def vQ34_56 : Nat :=
  sevenBlock! Q 4312 43 3 4 56 8 vQ34_64

private theorem pQ34_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 43 3 4 vQ34_64 = vQ34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_56 : Dense.pack (Q.drop 56) 4312 43 3 4 0 = vQ34_56 :=
  Dense.suffix (start := 56) (count := 8) qQ34_64 pQ34_56

private noncomputable def vQ34_48 : Nat :=
  sevenBlock! Q 4312 43 3 4 48 8 vQ34_56

private theorem pQ34_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 43 3 4 vQ34_56 = vQ34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_48 : Dense.pack (Q.drop 48) 4312 43 3 4 0 = vQ34_48 :=
  Dense.suffix (start := 48) (count := 8) qQ34_56 pQ34_48

private noncomputable def vQ34_40 : Nat :=
  sevenBlock! Q 4312 43 3 4 40 8 vQ34_48

private theorem pQ34_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 43 3 4 vQ34_48 = vQ34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_40 : Dense.pack (Q.drop 40) 4312 43 3 4 0 = vQ34_40 :=
  Dense.suffix (start := 40) (count := 8) qQ34_48 pQ34_40

private noncomputable def vQ34_32 : Nat :=
  sevenBlock! Q 4312 43 3 4 32 8 vQ34_40

private theorem pQ34_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 43 3 4 vQ34_40 = vQ34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_32 : Dense.pack (Q.drop 32) 4312 43 3 4 0 = vQ34_32 :=
  Dense.suffix (start := 32) (count := 8) qQ34_40 pQ34_32

private noncomputable def vQ34_24 : Nat :=
  sevenBlock! Q 4312 43 3 4 24 8 vQ34_32

private theorem pQ34_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 43 3 4 vQ34_32 = vQ34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_24 : Dense.pack (Q.drop 24) 4312 43 3 4 0 = vQ34_24 :=
  Dense.suffix (start := 24) (count := 8) qQ34_32 pQ34_24

private noncomputable def vQ34_16 : Nat :=
  sevenBlock! Q 4312 43 3 4 16 8 vQ34_24

private theorem pQ34_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 43 3 4 vQ34_24 = vQ34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_16 : Dense.pack (Q.drop 16) 4312 43 3 4 0 = vQ34_16 :=
  Dense.suffix (start := 16) (count := 8) qQ34_24 pQ34_16

private noncomputable def vQ34_8 : Nat :=
  sevenBlock! Q 4312 43 3 4 8 8 vQ34_16

private theorem pQ34_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 43 3 4 vQ34_16 = vQ34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_8 : Dense.pack (Q.drop 8) 4312 43 3 4 0 = vQ34_8 :=
  Dense.suffix (start := 8) (count := 8) qQ34_16 pQ34_8

private theorem pQ34_0 : Dense.pack (Q.take 8) 4312 43 3 4 vQ34_8 = vP34_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_0 : Dense.pack Q 4312 43 3 4 0 = vP34_0 :=
  Dense.first (count := 8) qQ34_8 pQ34_0

theorem joinedB34 : Dense.widePack P 4312 43 3 4 0 = Dense.widePack Q 4312 43 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP34_0.trans qQ34_0.symm

end Erdos699.Peaks.Eight.P3150Case172
