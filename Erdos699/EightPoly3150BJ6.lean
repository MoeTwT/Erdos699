module

public import Erdos699.EightPoly3150BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 6
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP60_168 : Nat :=
  sevenBlock! P 4312 12 6 0 168 5 0

private theorem qP60_168 : Dense.pack (P.drop 168) 4312 12 6 0 0 = vP60_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP60_160 : Nat :=
  sevenBlock! P 4312 12 6 0 160 8 vP60_168

private theorem pP60_160 :
    Dense.pack ((P.drop 160).take 8) 4312 12 6 0 vP60_168 = vP60_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_160 : Dense.pack (P.drop 160) 4312 12 6 0 0 = vP60_160 :=
  Dense.suffix (start := 160) (count := 8) qP60_168 pP60_160

private noncomputable def vP60_152 : Nat :=
  sevenBlock! P 4312 12 6 0 152 8 vP60_160

private theorem pP60_152 :
    Dense.pack ((P.drop 152).take 8) 4312 12 6 0 vP60_160 = vP60_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_152 : Dense.pack (P.drop 152) 4312 12 6 0 0 = vP60_152 :=
  Dense.suffix (start := 152) (count := 8) qP60_160 pP60_152

private noncomputable def vP60_144 : Nat :=
  sevenBlock! P 4312 12 6 0 144 8 vP60_152

private theorem pP60_144 :
    Dense.pack ((P.drop 144).take 8) 4312 12 6 0 vP60_152 = vP60_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_144 : Dense.pack (P.drop 144) 4312 12 6 0 0 = vP60_144 :=
  Dense.suffix (start := 144) (count := 8) qP60_152 pP60_144

private noncomputable def vP60_136 : Nat :=
  sevenBlock! P 4312 12 6 0 136 8 vP60_144

private theorem pP60_136 :
    Dense.pack ((P.drop 136).take 8) 4312 12 6 0 vP60_144 = vP60_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_136 : Dense.pack (P.drop 136) 4312 12 6 0 0 = vP60_136 :=
  Dense.suffix (start := 136) (count := 8) qP60_144 pP60_136

private noncomputable def vP60_128 : Nat :=
  sevenBlock! P 4312 12 6 0 128 8 vP60_136

private theorem pP60_128 :
    Dense.pack ((P.drop 128).take 8) 4312 12 6 0 vP60_136 = vP60_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_128 : Dense.pack (P.drop 128) 4312 12 6 0 0 = vP60_128 :=
  Dense.suffix (start := 128) (count := 8) qP60_136 pP60_128

private noncomputable def vP60_120 : Nat :=
  sevenBlock! P 4312 12 6 0 120 8 vP60_128

private theorem pP60_120 :
    Dense.pack ((P.drop 120).take 8) 4312 12 6 0 vP60_128 = vP60_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_120 : Dense.pack (P.drop 120) 4312 12 6 0 0 = vP60_120 :=
  Dense.suffix (start := 120) (count := 8) qP60_128 pP60_120

private noncomputable def vP60_112 : Nat :=
  sevenBlock! P 4312 12 6 0 112 8 vP60_120

private theorem pP60_112 :
    Dense.pack ((P.drop 112).take 8) 4312 12 6 0 vP60_120 = vP60_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_112 : Dense.pack (P.drop 112) 4312 12 6 0 0 = vP60_112 :=
  Dense.suffix (start := 112) (count := 8) qP60_120 pP60_112

private noncomputable def vP60_104 : Nat :=
  sevenBlock! P 4312 12 6 0 104 8 vP60_112

private theorem pP60_104 :
    Dense.pack ((P.drop 104).take 8) 4312 12 6 0 vP60_112 = vP60_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_104 : Dense.pack (P.drop 104) 4312 12 6 0 0 = vP60_104 :=
  Dense.suffix (start := 104) (count := 8) qP60_112 pP60_104

private noncomputable def vP60_96 : Nat :=
  sevenBlock! P 4312 12 6 0 96 8 vP60_104

private theorem pP60_96 :
    Dense.pack ((P.drop 96).take 8) 4312 12 6 0 vP60_104 = vP60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_96 : Dense.pack (P.drop 96) 4312 12 6 0 0 = vP60_96 :=
  Dense.suffix (start := 96) (count := 8) qP60_104 pP60_96

private noncomputable def vP60_88 : Nat :=
  sevenBlock! P 4312 12 6 0 88 8 vP60_96

private theorem pP60_88 :
    Dense.pack ((P.drop 88).take 8) 4312 12 6 0 vP60_96 = vP60_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_88 : Dense.pack (P.drop 88) 4312 12 6 0 0 = vP60_88 :=
  Dense.suffix (start := 88) (count := 8) qP60_96 pP60_88

private noncomputable def vP60_80 : Nat :=
  sevenBlock! P 4312 12 6 0 80 8 vP60_88

private theorem pP60_80 :
    Dense.pack ((P.drop 80).take 8) 4312 12 6 0 vP60_88 = vP60_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_80 : Dense.pack (P.drop 80) 4312 12 6 0 0 = vP60_80 :=
  Dense.suffix (start := 80) (count := 8) qP60_88 pP60_80

private noncomputable def vP60_72 : Nat :=
  sevenBlock! P 4312 12 6 0 72 8 vP60_80

private theorem pP60_72 :
    Dense.pack ((P.drop 72).take 8) 4312 12 6 0 vP60_80 = vP60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_72 : Dense.pack (P.drop 72) 4312 12 6 0 0 = vP60_72 :=
  Dense.suffix (start := 72) (count := 8) qP60_80 pP60_72

private noncomputable def vP60_64 : Nat :=
  sevenBlock! P 4312 12 6 0 64 8 vP60_72

private theorem pP60_64 :
    Dense.pack ((P.drop 64).take 8) 4312 12 6 0 vP60_72 = vP60_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_64 : Dense.pack (P.drop 64) 4312 12 6 0 0 = vP60_64 :=
  Dense.suffix (start := 64) (count := 8) qP60_72 pP60_64

private noncomputable def vP60_56 : Nat :=
  sevenBlock! P 4312 12 6 0 56 8 vP60_64

private theorem pP60_56 :
    Dense.pack ((P.drop 56).take 8) 4312 12 6 0 vP60_64 = vP60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_56 : Dense.pack (P.drop 56) 4312 12 6 0 0 = vP60_56 :=
  Dense.suffix (start := 56) (count := 8) qP60_64 pP60_56

private noncomputable def vP60_48 : Nat :=
  sevenBlock! P 4312 12 6 0 48 8 vP60_56

private theorem pP60_48 :
    Dense.pack ((P.drop 48).take 8) 4312 12 6 0 vP60_56 = vP60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_48 : Dense.pack (P.drop 48) 4312 12 6 0 0 = vP60_48 :=
  Dense.suffix (start := 48) (count := 8) qP60_56 pP60_48

private noncomputable def vP60_40 : Nat :=
  sevenBlock! P 4312 12 6 0 40 8 vP60_48

private theorem pP60_40 :
    Dense.pack ((P.drop 40).take 8) 4312 12 6 0 vP60_48 = vP60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_40 : Dense.pack (P.drop 40) 4312 12 6 0 0 = vP60_40 :=
  Dense.suffix (start := 40) (count := 8) qP60_48 pP60_40

private noncomputable def vP60_32 : Nat :=
  sevenBlock! P 4312 12 6 0 32 8 vP60_40

private theorem pP60_32 :
    Dense.pack ((P.drop 32).take 8) 4312 12 6 0 vP60_40 = vP60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_32 : Dense.pack (P.drop 32) 4312 12 6 0 0 = vP60_32 :=
  Dense.suffix (start := 32) (count := 8) qP60_40 pP60_32

private noncomputable def vP60_24 : Nat :=
  sevenBlock! P 4312 12 6 0 24 8 vP60_32

private theorem pP60_24 :
    Dense.pack ((P.drop 24).take 8) 4312 12 6 0 vP60_32 = vP60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_24 : Dense.pack (P.drop 24) 4312 12 6 0 0 = vP60_24 :=
  Dense.suffix (start := 24) (count := 8) qP60_32 pP60_24

private noncomputable def vP60_16 : Nat :=
  sevenBlock! P 4312 12 6 0 16 8 vP60_24

private theorem pP60_16 :
    Dense.pack ((P.drop 16).take 8) 4312 12 6 0 vP60_24 = vP60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_16 : Dense.pack (P.drop 16) 4312 12 6 0 0 = vP60_16 :=
  Dense.suffix (start := 16) (count := 8) qP60_24 pP60_16

private noncomputable def vP60_8 : Nat :=
  sevenBlock! P 4312 12 6 0 8 8 vP60_16

private theorem pP60_8 :
    Dense.pack ((P.drop 8).take 8) 4312 12 6 0 vP60_16 = vP60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_8 : Dense.pack (P.drop 8) 4312 12 6 0 0 = vP60_8 :=
  Dense.suffix (start := 8) (count := 8) qP60_16 pP60_8

private noncomputable def vP60_0 : Nat :=
  sevenBlock! P 4312 12 6 0 0 8 vP60_8

private theorem pP60_0 : Dense.pack (P.take 8) 4312 12 6 0 vP60_8 = vP60_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP60_0 : Dense.pack P 4312 12 6 0 0 = vP60_0 :=
  Dense.first (count := 8) qP60_8 pP60_0

private noncomputable def vQ60_168 : Nat :=
  sevenBlock! Q 4312 12 6 0 168 5 0

private theorem qQ60_168 : Dense.pack (Q.drop 168) 4312 12 6 0 0 = vQ60_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ60_160 : Nat :=
  sevenBlock! Q 4312 12 6 0 160 8 vQ60_168

private theorem pQ60_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 12 6 0 vQ60_168 = vQ60_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_160 : Dense.pack (Q.drop 160) 4312 12 6 0 0 = vQ60_160 :=
  Dense.suffix (start := 160) (count := 8) qQ60_168 pQ60_160

private noncomputable def vQ60_152 : Nat :=
  sevenBlock! Q 4312 12 6 0 152 8 vQ60_160

private theorem pQ60_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 12 6 0 vQ60_160 = vQ60_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_152 : Dense.pack (Q.drop 152) 4312 12 6 0 0 = vQ60_152 :=
  Dense.suffix (start := 152) (count := 8) qQ60_160 pQ60_152

private noncomputable def vQ60_144 : Nat :=
  sevenBlock! Q 4312 12 6 0 144 8 vQ60_152

private theorem pQ60_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 12 6 0 vQ60_152 = vQ60_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_144 : Dense.pack (Q.drop 144) 4312 12 6 0 0 = vQ60_144 :=
  Dense.suffix (start := 144) (count := 8) qQ60_152 pQ60_144

private noncomputable def vQ60_136 : Nat :=
  sevenBlock! Q 4312 12 6 0 136 8 vQ60_144

private theorem pQ60_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 12 6 0 vQ60_144 = vQ60_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_136 : Dense.pack (Q.drop 136) 4312 12 6 0 0 = vQ60_136 :=
  Dense.suffix (start := 136) (count := 8) qQ60_144 pQ60_136

private noncomputable def vQ60_128 : Nat :=
  sevenBlock! Q 4312 12 6 0 128 8 vQ60_136

private theorem pQ60_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 12 6 0 vQ60_136 = vQ60_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_128 : Dense.pack (Q.drop 128) 4312 12 6 0 0 = vQ60_128 :=
  Dense.suffix (start := 128) (count := 8) qQ60_136 pQ60_128

private noncomputable def vQ60_120 : Nat :=
  sevenBlock! Q 4312 12 6 0 120 8 vQ60_128

private theorem pQ60_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 12 6 0 vQ60_128 = vQ60_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_120 : Dense.pack (Q.drop 120) 4312 12 6 0 0 = vQ60_120 :=
  Dense.suffix (start := 120) (count := 8) qQ60_128 pQ60_120

private noncomputable def vQ60_112 : Nat :=
  sevenBlock! Q 4312 12 6 0 112 8 vQ60_120

private theorem pQ60_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 12 6 0 vQ60_120 = vQ60_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_112 : Dense.pack (Q.drop 112) 4312 12 6 0 0 = vQ60_112 :=
  Dense.suffix (start := 112) (count := 8) qQ60_120 pQ60_112

private noncomputable def vQ60_104 : Nat :=
  sevenBlock! Q 4312 12 6 0 104 8 vQ60_112

private theorem pQ60_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 12 6 0 vQ60_112 = vQ60_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_104 : Dense.pack (Q.drop 104) 4312 12 6 0 0 = vQ60_104 :=
  Dense.suffix (start := 104) (count := 8) qQ60_112 pQ60_104

private noncomputable def vQ60_96 : Nat :=
  sevenBlock! Q 4312 12 6 0 96 8 vQ60_104

private theorem pQ60_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 12 6 0 vQ60_104 = vQ60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_96 : Dense.pack (Q.drop 96) 4312 12 6 0 0 = vQ60_96 :=
  Dense.suffix (start := 96) (count := 8) qQ60_104 pQ60_96

private noncomputable def vQ60_88 : Nat :=
  sevenBlock! Q 4312 12 6 0 88 8 vQ60_96

private theorem pQ60_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 12 6 0 vQ60_96 = vQ60_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_88 : Dense.pack (Q.drop 88) 4312 12 6 0 0 = vQ60_88 :=
  Dense.suffix (start := 88) (count := 8) qQ60_96 pQ60_88

private noncomputable def vQ60_80 : Nat :=
  sevenBlock! Q 4312 12 6 0 80 8 vQ60_88

private theorem pQ60_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 12 6 0 vQ60_88 = vQ60_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_80 : Dense.pack (Q.drop 80) 4312 12 6 0 0 = vQ60_80 :=
  Dense.suffix (start := 80) (count := 8) qQ60_88 pQ60_80

private noncomputable def vQ60_72 : Nat :=
  sevenBlock! Q 4312 12 6 0 72 8 vQ60_80

private theorem pQ60_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 12 6 0 vQ60_80 = vQ60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_72 : Dense.pack (Q.drop 72) 4312 12 6 0 0 = vQ60_72 :=
  Dense.suffix (start := 72) (count := 8) qQ60_80 pQ60_72

private noncomputable def vQ60_64 : Nat :=
  sevenBlock! Q 4312 12 6 0 64 8 vQ60_72

private theorem pQ60_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 12 6 0 vQ60_72 = vQ60_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_64 : Dense.pack (Q.drop 64) 4312 12 6 0 0 = vQ60_64 :=
  Dense.suffix (start := 64) (count := 8) qQ60_72 pQ60_64

private noncomputable def vQ60_56 : Nat :=
  sevenBlock! Q 4312 12 6 0 56 8 vQ60_64

private theorem pQ60_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 12 6 0 vQ60_64 = vQ60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_56 : Dense.pack (Q.drop 56) 4312 12 6 0 0 = vQ60_56 :=
  Dense.suffix (start := 56) (count := 8) qQ60_64 pQ60_56

private noncomputable def vQ60_48 : Nat :=
  sevenBlock! Q 4312 12 6 0 48 8 vQ60_56

private theorem pQ60_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 12 6 0 vQ60_56 = vQ60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_48 : Dense.pack (Q.drop 48) 4312 12 6 0 0 = vQ60_48 :=
  Dense.suffix (start := 48) (count := 8) qQ60_56 pQ60_48

private noncomputable def vQ60_40 : Nat :=
  sevenBlock! Q 4312 12 6 0 40 8 vQ60_48

private theorem pQ60_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 12 6 0 vQ60_48 = vQ60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_40 : Dense.pack (Q.drop 40) 4312 12 6 0 0 = vQ60_40 :=
  Dense.suffix (start := 40) (count := 8) qQ60_48 pQ60_40

private noncomputable def vQ60_32 : Nat :=
  sevenBlock! Q 4312 12 6 0 32 8 vQ60_40

private theorem pQ60_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 12 6 0 vQ60_40 = vQ60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_32 : Dense.pack (Q.drop 32) 4312 12 6 0 0 = vQ60_32 :=
  Dense.suffix (start := 32) (count := 8) qQ60_40 pQ60_32

private noncomputable def vQ60_24 : Nat :=
  sevenBlock! Q 4312 12 6 0 24 8 vQ60_32

private theorem pQ60_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 12 6 0 vQ60_32 = vQ60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_24 : Dense.pack (Q.drop 24) 4312 12 6 0 0 = vQ60_24 :=
  Dense.suffix (start := 24) (count := 8) qQ60_32 pQ60_24

private noncomputable def vQ60_16 : Nat :=
  sevenBlock! Q 4312 12 6 0 16 8 vQ60_24

private theorem pQ60_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 12 6 0 vQ60_24 = vQ60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_16 : Dense.pack (Q.drop 16) 4312 12 6 0 0 = vQ60_16 :=
  Dense.suffix (start := 16) (count := 8) qQ60_24 pQ60_16

private noncomputable def vQ60_8 : Nat :=
  sevenBlock! Q 4312 12 6 0 8 8 vQ60_16

private theorem pQ60_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 12 6 0 vQ60_16 = vQ60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_8 : Dense.pack (Q.drop 8) 4312 12 6 0 0 = vQ60_8 :=
  Dense.suffix (start := 8) (count := 8) qQ60_16 pQ60_8

private theorem pQ60_0 : Dense.pack (Q.take 8) 4312 12 6 0 vQ60_8 = vP60_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ60_0 : Dense.pack Q 4312 12 6 0 0 = vP60_0 :=
  Dense.first (count := 8) qQ60_8 pQ60_0

theorem joinedB60 : Dense.widePack P 4312 12 6 0 0 = Dense.widePack Q 4312 12 6 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP60_0.trans qQ60_0.symm

private noncomputable def vP61_168 : Nat :=
  sevenBlock! P 4312 13 6 1 168 5 0

private theorem qP61_168 : Dense.pack (P.drop 168) 4312 13 6 1 0 = vP61_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP61_160 : Nat :=
  sevenBlock! P 4312 13 6 1 160 8 vP61_168

private theorem pP61_160 :
    Dense.pack ((P.drop 160).take 8) 4312 13 6 1 vP61_168 = vP61_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_160 : Dense.pack (P.drop 160) 4312 13 6 1 0 = vP61_160 :=
  Dense.suffix (start := 160) (count := 8) qP61_168 pP61_160

private noncomputable def vP61_152 : Nat :=
  sevenBlock! P 4312 13 6 1 152 8 vP61_160

private theorem pP61_152 :
    Dense.pack ((P.drop 152).take 8) 4312 13 6 1 vP61_160 = vP61_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_152 : Dense.pack (P.drop 152) 4312 13 6 1 0 = vP61_152 :=
  Dense.suffix (start := 152) (count := 8) qP61_160 pP61_152

private noncomputable def vP61_144 : Nat :=
  sevenBlock! P 4312 13 6 1 144 8 vP61_152

private theorem pP61_144 :
    Dense.pack ((P.drop 144).take 8) 4312 13 6 1 vP61_152 = vP61_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_144 : Dense.pack (P.drop 144) 4312 13 6 1 0 = vP61_144 :=
  Dense.suffix (start := 144) (count := 8) qP61_152 pP61_144

private noncomputable def vP61_136 : Nat :=
  sevenBlock! P 4312 13 6 1 136 8 vP61_144

private theorem pP61_136 :
    Dense.pack ((P.drop 136).take 8) 4312 13 6 1 vP61_144 = vP61_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_136 : Dense.pack (P.drop 136) 4312 13 6 1 0 = vP61_136 :=
  Dense.suffix (start := 136) (count := 8) qP61_144 pP61_136

private noncomputable def vP61_128 : Nat :=
  sevenBlock! P 4312 13 6 1 128 8 vP61_136

private theorem pP61_128 :
    Dense.pack ((P.drop 128).take 8) 4312 13 6 1 vP61_136 = vP61_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_128 : Dense.pack (P.drop 128) 4312 13 6 1 0 = vP61_128 :=
  Dense.suffix (start := 128) (count := 8) qP61_136 pP61_128

private noncomputable def vP61_120 : Nat :=
  sevenBlock! P 4312 13 6 1 120 8 vP61_128

private theorem pP61_120 :
    Dense.pack ((P.drop 120).take 8) 4312 13 6 1 vP61_128 = vP61_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_120 : Dense.pack (P.drop 120) 4312 13 6 1 0 = vP61_120 :=
  Dense.suffix (start := 120) (count := 8) qP61_128 pP61_120

private noncomputable def vP61_112 : Nat :=
  sevenBlock! P 4312 13 6 1 112 8 vP61_120

private theorem pP61_112 :
    Dense.pack ((P.drop 112).take 8) 4312 13 6 1 vP61_120 = vP61_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_112 : Dense.pack (P.drop 112) 4312 13 6 1 0 = vP61_112 :=
  Dense.suffix (start := 112) (count := 8) qP61_120 pP61_112

private noncomputable def vP61_104 : Nat :=
  sevenBlock! P 4312 13 6 1 104 8 vP61_112

private theorem pP61_104 :
    Dense.pack ((P.drop 104).take 8) 4312 13 6 1 vP61_112 = vP61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_104 : Dense.pack (P.drop 104) 4312 13 6 1 0 = vP61_104 :=
  Dense.suffix (start := 104) (count := 8) qP61_112 pP61_104

private noncomputable def vP61_96 : Nat :=
  sevenBlock! P 4312 13 6 1 96 8 vP61_104

private theorem pP61_96 :
    Dense.pack ((P.drop 96).take 8) 4312 13 6 1 vP61_104 = vP61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_96 : Dense.pack (P.drop 96) 4312 13 6 1 0 = vP61_96 :=
  Dense.suffix (start := 96) (count := 8) qP61_104 pP61_96

private noncomputable def vP61_88 : Nat :=
  sevenBlock! P 4312 13 6 1 88 8 vP61_96

private theorem pP61_88 :
    Dense.pack ((P.drop 88).take 8) 4312 13 6 1 vP61_96 = vP61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_88 : Dense.pack (P.drop 88) 4312 13 6 1 0 = vP61_88 :=
  Dense.suffix (start := 88) (count := 8) qP61_96 pP61_88

private noncomputable def vP61_80 : Nat :=
  sevenBlock! P 4312 13 6 1 80 8 vP61_88

private theorem pP61_80 :
    Dense.pack ((P.drop 80).take 8) 4312 13 6 1 vP61_88 = vP61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_80 : Dense.pack (P.drop 80) 4312 13 6 1 0 = vP61_80 :=
  Dense.suffix (start := 80) (count := 8) qP61_88 pP61_80

private noncomputable def vP61_72 : Nat :=
  sevenBlock! P 4312 13 6 1 72 8 vP61_80

private theorem pP61_72 :
    Dense.pack ((P.drop 72).take 8) 4312 13 6 1 vP61_80 = vP61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_72 : Dense.pack (P.drop 72) 4312 13 6 1 0 = vP61_72 :=
  Dense.suffix (start := 72) (count := 8) qP61_80 pP61_72

private noncomputable def vP61_64 : Nat :=
  sevenBlock! P 4312 13 6 1 64 8 vP61_72

private theorem pP61_64 :
    Dense.pack ((P.drop 64).take 8) 4312 13 6 1 vP61_72 = vP61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_64 : Dense.pack (P.drop 64) 4312 13 6 1 0 = vP61_64 :=
  Dense.suffix (start := 64) (count := 8) qP61_72 pP61_64

private noncomputable def vP61_56 : Nat :=
  sevenBlock! P 4312 13 6 1 56 8 vP61_64

private theorem pP61_56 :
    Dense.pack ((P.drop 56).take 8) 4312 13 6 1 vP61_64 = vP61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_56 : Dense.pack (P.drop 56) 4312 13 6 1 0 = vP61_56 :=
  Dense.suffix (start := 56) (count := 8) qP61_64 pP61_56

private noncomputable def vP61_48 : Nat :=
  sevenBlock! P 4312 13 6 1 48 8 vP61_56

private theorem pP61_48 :
    Dense.pack ((P.drop 48).take 8) 4312 13 6 1 vP61_56 = vP61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_48 : Dense.pack (P.drop 48) 4312 13 6 1 0 = vP61_48 :=
  Dense.suffix (start := 48) (count := 8) qP61_56 pP61_48

private noncomputable def vP61_40 : Nat :=
  sevenBlock! P 4312 13 6 1 40 8 vP61_48

private theorem pP61_40 :
    Dense.pack ((P.drop 40).take 8) 4312 13 6 1 vP61_48 = vP61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_40 : Dense.pack (P.drop 40) 4312 13 6 1 0 = vP61_40 :=
  Dense.suffix (start := 40) (count := 8) qP61_48 pP61_40

private noncomputable def vP61_32 : Nat :=
  sevenBlock! P 4312 13 6 1 32 8 vP61_40

private theorem pP61_32 :
    Dense.pack ((P.drop 32).take 8) 4312 13 6 1 vP61_40 = vP61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_32 : Dense.pack (P.drop 32) 4312 13 6 1 0 = vP61_32 :=
  Dense.suffix (start := 32) (count := 8) qP61_40 pP61_32

private noncomputable def vP61_24 : Nat :=
  sevenBlock! P 4312 13 6 1 24 8 vP61_32

private theorem pP61_24 :
    Dense.pack ((P.drop 24).take 8) 4312 13 6 1 vP61_32 = vP61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_24 : Dense.pack (P.drop 24) 4312 13 6 1 0 = vP61_24 :=
  Dense.suffix (start := 24) (count := 8) qP61_32 pP61_24

private noncomputable def vP61_16 : Nat :=
  sevenBlock! P 4312 13 6 1 16 8 vP61_24

private theorem pP61_16 :
    Dense.pack ((P.drop 16).take 8) 4312 13 6 1 vP61_24 = vP61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_16 : Dense.pack (P.drop 16) 4312 13 6 1 0 = vP61_16 :=
  Dense.suffix (start := 16) (count := 8) qP61_24 pP61_16

private noncomputable def vP61_8 : Nat :=
  sevenBlock! P 4312 13 6 1 8 8 vP61_16

private theorem pP61_8 :
    Dense.pack ((P.drop 8).take 8) 4312 13 6 1 vP61_16 = vP61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_8 : Dense.pack (P.drop 8) 4312 13 6 1 0 = vP61_8 :=
  Dense.suffix (start := 8) (count := 8) qP61_16 pP61_8

private noncomputable def vP61_0 : Nat :=
  sevenBlock! P 4312 13 6 1 0 8 vP61_8

private theorem pP61_0 : Dense.pack (P.take 8) 4312 13 6 1 vP61_8 = vP61_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP61_0 : Dense.pack P 4312 13 6 1 0 = vP61_0 :=
  Dense.first (count := 8) qP61_8 pP61_0

private noncomputable def vQ61_168 : Nat :=
  sevenBlock! Q 4312 13 6 1 168 5 0

private theorem qQ61_168 : Dense.pack (Q.drop 168) 4312 13 6 1 0 = vQ61_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ61_160 : Nat :=
  sevenBlock! Q 4312 13 6 1 160 8 vQ61_168

private theorem pQ61_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 13 6 1 vQ61_168 = vQ61_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_160 : Dense.pack (Q.drop 160) 4312 13 6 1 0 = vQ61_160 :=
  Dense.suffix (start := 160) (count := 8) qQ61_168 pQ61_160

private noncomputable def vQ61_152 : Nat :=
  sevenBlock! Q 4312 13 6 1 152 8 vQ61_160

private theorem pQ61_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 13 6 1 vQ61_160 = vQ61_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_152 : Dense.pack (Q.drop 152) 4312 13 6 1 0 = vQ61_152 :=
  Dense.suffix (start := 152) (count := 8) qQ61_160 pQ61_152

private noncomputable def vQ61_144 : Nat :=
  sevenBlock! Q 4312 13 6 1 144 8 vQ61_152

private theorem pQ61_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 13 6 1 vQ61_152 = vQ61_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_144 : Dense.pack (Q.drop 144) 4312 13 6 1 0 = vQ61_144 :=
  Dense.suffix (start := 144) (count := 8) qQ61_152 pQ61_144

private noncomputable def vQ61_136 : Nat :=
  sevenBlock! Q 4312 13 6 1 136 8 vQ61_144

private theorem pQ61_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 13 6 1 vQ61_144 = vQ61_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_136 : Dense.pack (Q.drop 136) 4312 13 6 1 0 = vQ61_136 :=
  Dense.suffix (start := 136) (count := 8) qQ61_144 pQ61_136

private noncomputable def vQ61_128 : Nat :=
  sevenBlock! Q 4312 13 6 1 128 8 vQ61_136

private theorem pQ61_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 13 6 1 vQ61_136 = vQ61_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_128 : Dense.pack (Q.drop 128) 4312 13 6 1 0 = vQ61_128 :=
  Dense.suffix (start := 128) (count := 8) qQ61_136 pQ61_128

private noncomputable def vQ61_120 : Nat :=
  sevenBlock! Q 4312 13 6 1 120 8 vQ61_128

private theorem pQ61_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 13 6 1 vQ61_128 = vQ61_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_120 : Dense.pack (Q.drop 120) 4312 13 6 1 0 = vQ61_120 :=
  Dense.suffix (start := 120) (count := 8) qQ61_128 pQ61_120

private noncomputable def vQ61_112 : Nat :=
  sevenBlock! Q 4312 13 6 1 112 8 vQ61_120

private theorem pQ61_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 13 6 1 vQ61_120 = vQ61_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_112 : Dense.pack (Q.drop 112) 4312 13 6 1 0 = vQ61_112 :=
  Dense.suffix (start := 112) (count := 8) qQ61_120 pQ61_112

private noncomputable def vQ61_104 : Nat :=
  sevenBlock! Q 4312 13 6 1 104 8 vQ61_112

private theorem pQ61_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 13 6 1 vQ61_112 = vQ61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_104 : Dense.pack (Q.drop 104) 4312 13 6 1 0 = vQ61_104 :=
  Dense.suffix (start := 104) (count := 8) qQ61_112 pQ61_104

private noncomputable def vQ61_96 : Nat :=
  sevenBlock! Q 4312 13 6 1 96 8 vQ61_104

private theorem pQ61_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 13 6 1 vQ61_104 = vQ61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_96 : Dense.pack (Q.drop 96) 4312 13 6 1 0 = vQ61_96 :=
  Dense.suffix (start := 96) (count := 8) qQ61_104 pQ61_96

private noncomputable def vQ61_88 : Nat :=
  sevenBlock! Q 4312 13 6 1 88 8 vQ61_96

private theorem pQ61_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 13 6 1 vQ61_96 = vQ61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_88 : Dense.pack (Q.drop 88) 4312 13 6 1 0 = vQ61_88 :=
  Dense.suffix (start := 88) (count := 8) qQ61_96 pQ61_88

private noncomputable def vQ61_80 : Nat :=
  sevenBlock! Q 4312 13 6 1 80 8 vQ61_88

private theorem pQ61_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 13 6 1 vQ61_88 = vQ61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_80 : Dense.pack (Q.drop 80) 4312 13 6 1 0 = vQ61_80 :=
  Dense.suffix (start := 80) (count := 8) qQ61_88 pQ61_80

private noncomputable def vQ61_72 : Nat :=
  sevenBlock! Q 4312 13 6 1 72 8 vQ61_80

private theorem pQ61_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 13 6 1 vQ61_80 = vQ61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_72 : Dense.pack (Q.drop 72) 4312 13 6 1 0 = vQ61_72 :=
  Dense.suffix (start := 72) (count := 8) qQ61_80 pQ61_72

private noncomputable def vQ61_64 : Nat :=
  sevenBlock! Q 4312 13 6 1 64 8 vQ61_72

private theorem pQ61_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 13 6 1 vQ61_72 = vQ61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_64 : Dense.pack (Q.drop 64) 4312 13 6 1 0 = vQ61_64 :=
  Dense.suffix (start := 64) (count := 8) qQ61_72 pQ61_64

private noncomputable def vQ61_56 : Nat :=
  sevenBlock! Q 4312 13 6 1 56 8 vQ61_64

private theorem pQ61_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 13 6 1 vQ61_64 = vQ61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_56 : Dense.pack (Q.drop 56) 4312 13 6 1 0 = vQ61_56 :=
  Dense.suffix (start := 56) (count := 8) qQ61_64 pQ61_56

private noncomputable def vQ61_48 : Nat :=
  sevenBlock! Q 4312 13 6 1 48 8 vQ61_56

private theorem pQ61_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 13 6 1 vQ61_56 = vQ61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_48 : Dense.pack (Q.drop 48) 4312 13 6 1 0 = vQ61_48 :=
  Dense.suffix (start := 48) (count := 8) qQ61_56 pQ61_48

private noncomputable def vQ61_40 : Nat :=
  sevenBlock! Q 4312 13 6 1 40 8 vQ61_48

private theorem pQ61_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 13 6 1 vQ61_48 = vQ61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_40 : Dense.pack (Q.drop 40) 4312 13 6 1 0 = vQ61_40 :=
  Dense.suffix (start := 40) (count := 8) qQ61_48 pQ61_40

private noncomputable def vQ61_32 : Nat :=
  sevenBlock! Q 4312 13 6 1 32 8 vQ61_40

private theorem pQ61_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 13 6 1 vQ61_40 = vQ61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_32 : Dense.pack (Q.drop 32) 4312 13 6 1 0 = vQ61_32 :=
  Dense.suffix (start := 32) (count := 8) qQ61_40 pQ61_32

private noncomputable def vQ61_24 : Nat :=
  sevenBlock! Q 4312 13 6 1 24 8 vQ61_32

private theorem pQ61_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 13 6 1 vQ61_32 = vQ61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_24 : Dense.pack (Q.drop 24) 4312 13 6 1 0 = vQ61_24 :=
  Dense.suffix (start := 24) (count := 8) qQ61_32 pQ61_24

private noncomputable def vQ61_16 : Nat :=
  sevenBlock! Q 4312 13 6 1 16 8 vQ61_24

private theorem pQ61_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 13 6 1 vQ61_24 = vQ61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_16 : Dense.pack (Q.drop 16) 4312 13 6 1 0 = vQ61_16 :=
  Dense.suffix (start := 16) (count := 8) qQ61_24 pQ61_16

private noncomputable def vQ61_8 : Nat :=
  sevenBlock! Q 4312 13 6 1 8 8 vQ61_16

private theorem pQ61_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 13 6 1 vQ61_16 = vQ61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_8 : Dense.pack (Q.drop 8) 4312 13 6 1 0 = vQ61_8 :=
  Dense.suffix (start := 8) (count := 8) qQ61_16 pQ61_8

private theorem pQ61_0 : Dense.pack (Q.take 8) 4312 13 6 1 vQ61_8 = vP61_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ61_0 : Dense.pack Q 4312 13 6 1 0 = vP61_0 :=
  Dense.first (count := 8) qQ61_8 pQ61_0

theorem joinedB61 : Dense.widePack P 4312 13 6 1 0 = Dense.widePack Q 4312 13 6 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP61_0.trans qQ61_0.symm

end Erdos699.Peaks.Eight.P3150Case172
