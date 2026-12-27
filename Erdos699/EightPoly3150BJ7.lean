module

public import Erdos699.EightPoly3150BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP70_168 : Nat :=
  sevenBlock! P 4312 5 7 0 168 5 0

private theorem qP70_168 : Dense.pack (P.drop 168) 4312 5 7 0 0 = vP70_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP70_160 : Nat :=
  sevenBlock! P 4312 5 7 0 160 8 vP70_168

private theorem pP70_160 :
    Dense.pack ((P.drop 160).take 8) 4312 5 7 0 vP70_168 = vP70_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_160 : Dense.pack (P.drop 160) 4312 5 7 0 0 = vP70_160 :=
  Dense.suffix (start := 160) (count := 8) qP70_168 pP70_160

private noncomputable def vP70_152 : Nat :=
  sevenBlock! P 4312 5 7 0 152 8 vP70_160

private theorem pP70_152 :
    Dense.pack ((P.drop 152).take 8) 4312 5 7 0 vP70_160 = vP70_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_152 : Dense.pack (P.drop 152) 4312 5 7 0 0 = vP70_152 :=
  Dense.suffix (start := 152) (count := 8) qP70_160 pP70_152

private noncomputable def vP70_144 : Nat :=
  sevenBlock! P 4312 5 7 0 144 8 vP70_152

private theorem pP70_144 :
    Dense.pack ((P.drop 144).take 8) 4312 5 7 0 vP70_152 = vP70_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_144 : Dense.pack (P.drop 144) 4312 5 7 0 0 = vP70_144 :=
  Dense.suffix (start := 144) (count := 8) qP70_152 pP70_144

private noncomputable def vP70_136 : Nat :=
  sevenBlock! P 4312 5 7 0 136 8 vP70_144

private theorem pP70_136 :
    Dense.pack ((P.drop 136).take 8) 4312 5 7 0 vP70_144 = vP70_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_136 : Dense.pack (P.drop 136) 4312 5 7 0 0 = vP70_136 :=
  Dense.suffix (start := 136) (count := 8) qP70_144 pP70_136

private noncomputable def vP70_128 : Nat :=
  sevenBlock! P 4312 5 7 0 128 8 vP70_136

private theorem pP70_128 :
    Dense.pack ((P.drop 128).take 8) 4312 5 7 0 vP70_136 = vP70_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_128 : Dense.pack (P.drop 128) 4312 5 7 0 0 = vP70_128 :=
  Dense.suffix (start := 128) (count := 8) qP70_136 pP70_128

private noncomputable def vP70_120 : Nat :=
  sevenBlock! P 4312 5 7 0 120 8 vP70_128

private theorem pP70_120 :
    Dense.pack ((P.drop 120).take 8) 4312 5 7 0 vP70_128 = vP70_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_120 : Dense.pack (P.drop 120) 4312 5 7 0 0 = vP70_120 :=
  Dense.suffix (start := 120) (count := 8) qP70_128 pP70_120

private noncomputable def vP70_112 : Nat :=
  sevenBlock! P 4312 5 7 0 112 8 vP70_120

private theorem pP70_112 :
    Dense.pack ((P.drop 112).take 8) 4312 5 7 0 vP70_120 = vP70_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_112 : Dense.pack (P.drop 112) 4312 5 7 0 0 = vP70_112 :=
  Dense.suffix (start := 112) (count := 8) qP70_120 pP70_112

private noncomputable def vP70_104 : Nat :=
  sevenBlock! P 4312 5 7 0 104 8 vP70_112

private theorem pP70_104 :
    Dense.pack ((P.drop 104).take 8) 4312 5 7 0 vP70_112 = vP70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_104 : Dense.pack (P.drop 104) 4312 5 7 0 0 = vP70_104 :=
  Dense.suffix (start := 104) (count := 8) qP70_112 pP70_104

private noncomputable def vP70_96 : Nat :=
  sevenBlock! P 4312 5 7 0 96 8 vP70_104

private theorem pP70_96 :
    Dense.pack ((P.drop 96).take 8) 4312 5 7 0 vP70_104 = vP70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_96 : Dense.pack (P.drop 96) 4312 5 7 0 0 = vP70_96 :=
  Dense.suffix (start := 96) (count := 8) qP70_104 pP70_96

private noncomputable def vP70_88 : Nat :=
  sevenBlock! P 4312 5 7 0 88 8 vP70_96

private theorem pP70_88 :
    Dense.pack ((P.drop 88).take 8) 4312 5 7 0 vP70_96 = vP70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_88 : Dense.pack (P.drop 88) 4312 5 7 0 0 = vP70_88 :=
  Dense.suffix (start := 88) (count := 8) qP70_96 pP70_88

private noncomputable def vP70_80 : Nat :=
  sevenBlock! P 4312 5 7 0 80 8 vP70_88

private theorem pP70_80 :
    Dense.pack ((P.drop 80).take 8) 4312 5 7 0 vP70_88 = vP70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_80 : Dense.pack (P.drop 80) 4312 5 7 0 0 = vP70_80 :=
  Dense.suffix (start := 80) (count := 8) qP70_88 pP70_80

private noncomputable def vP70_72 : Nat :=
  sevenBlock! P 4312 5 7 0 72 8 vP70_80

private theorem pP70_72 :
    Dense.pack ((P.drop 72).take 8) 4312 5 7 0 vP70_80 = vP70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_72 : Dense.pack (P.drop 72) 4312 5 7 0 0 = vP70_72 :=
  Dense.suffix (start := 72) (count := 8) qP70_80 pP70_72

private noncomputable def vP70_64 : Nat :=
  sevenBlock! P 4312 5 7 0 64 8 vP70_72

private theorem pP70_64 :
    Dense.pack ((P.drop 64).take 8) 4312 5 7 0 vP70_72 = vP70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_64 : Dense.pack (P.drop 64) 4312 5 7 0 0 = vP70_64 :=
  Dense.suffix (start := 64) (count := 8) qP70_72 pP70_64

private noncomputable def vP70_56 : Nat :=
  sevenBlock! P 4312 5 7 0 56 8 vP70_64

private theorem pP70_56 :
    Dense.pack ((P.drop 56).take 8) 4312 5 7 0 vP70_64 = vP70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_56 : Dense.pack (P.drop 56) 4312 5 7 0 0 = vP70_56 :=
  Dense.suffix (start := 56) (count := 8) qP70_64 pP70_56

private noncomputable def vP70_48 : Nat :=
  sevenBlock! P 4312 5 7 0 48 8 vP70_56

private theorem pP70_48 :
    Dense.pack ((P.drop 48).take 8) 4312 5 7 0 vP70_56 = vP70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_48 : Dense.pack (P.drop 48) 4312 5 7 0 0 = vP70_48 :=
  Dense.suffix (start := 48) (count := 8) qP70_56 pP70_48

private noncomputable def vP70_40 : Nat :=
  sevenBlock! P 4312 5 7 0 40 8 vP70_48

private theorem pP70_40 :
    Dense.pack ((P.drop 40).take 8) 4312 5 7 0 vP70_48 = vP70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_40 : Dense.pack (P.drop 40) 4312 5 7 0 0 = vP70_40 :=
  Dense.suffix (start := 40) (count := 8) qP70_48 pP70_40

private noncomputable def vP70_32 : Nat :=
  sevenBlock! P 4312 5 7 0 32 8 vP70_40

private theorem pP70_32 :
    Dense.pack ((P.drop 32).take 8) 4312 5 7 0 vP70_40 = vP70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_32 : Dense.pack (P.drop 32) 4312 5 7 0 0 = vP70_32 :=
  Dense.suffix (start := 32) (count := 8) qP70_40 pP70_32

private noncomputable def vP70_24 : Nat :=
  sevenBlock! P 4312 5 7 0 24 8 vP70_32

private theorem pP70_24 :
    Dense.pack ((P.drop 24).take 8) 4312 5 7 0 vP70_32 = vP70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_24 : Dense.pack (P.drop 24) 4312 5 7 0 0 = vP70_24 :=
  Dense.suffix (start := 24) (count := 8) qP70_32 pP70_24

private noncomputable def vP70_16 : Nat :=
  sevenBlock! P 4312 5 7 0 16 8 vP70_24

private theorem pP70_16 :
    Dense.pack ((P.drop 16).take 8) 4312 5 7 0 vP70_24 = vP70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_16 : Dense.pack (P.drop 16) 4312 5 7 0 0 = vP70_16 :=
  Dense.suffix (start := 16) (count := 8) qP70_24 pP70_16

private noncomputable def vP70_8 : Nat :=
  sevenBlock! P 4312 5 7 0 8 8 vP70_16

private theorem pP70_8 :
    Dense.pack ((P.drop 8).take 8) 4312 5 7 0 vP70_16 = vP70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_8 : Dense.pack (P.drop 8) 4312 5 7 0 0 = vP70_8 :=
  Dense.suffix (start := 8) (count := 8) qP70_16 pP70_8

private noncomputable def vP70_0 : Nat :=
  sevenBlock! P 4312 5 7 0 0 8 vP70_8

private theorem pP70_0 : Dense.pack (P.take 8) 4312 5 7 0 vP70_8 = vP70_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP70_0 : Dense.pack P 4312 5 7 0 0 = vP70_0 :=
  Dense.first (count := 8) qP70_8 pP70_0

private noncomputable def vQ70_168 : Nat :=
  sevenBlock! Q 4312 5 7 0 168 5 0

private theorem qQ70_168 : Dense.pack (Q.drop 168) 4312 5 7 0 0 = vQ70_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ70_160 : Nat :=
  sevenBlock! Q 4312 5 7 0 160 8 vQ70_168

private theorem pQ70_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 5 7 0 vQ70_168 = vQ70_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_160 : Dense.pack (Q.drop 160) 4312 5 7 0 0 = vQ70_160 :=
  Dense.suffix (start := 160) (count := 8) qQ70_168 pQ70_160

private noncomputable def vQ70_152 : Nat :=
  sevenBlock! Q 4312 5 7 0 152 8 vQ70_160

private theorem pQ70_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 5 7 0 vQ70_160 = vQ70_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_152 : Dense.pack (Q.drop 152) 4312 5 7 0 0 = vQ70_152 :=
  Dense.suffix (start := 152) (count := 8) qQ70_160 pQ70_152

private noncomputable def vQ70_144 : Nat :=
  sevenBlock! Q 4312 5 7 0 144 8 vQ70_152

private theorem pQ70_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 5 7 0 vQ70_152 = vQ70_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_144 : Dense.pack (Q.drop 144) 4312 5 7 0 0 = vQ70_144 :=
  Dense.suffix (start := 144) (count := 8) qQ70_152 pQ70_144

private noncomputable def vQ70_136 : Nat :=
  sevenBlock! Q 4312 5 7 0 136 8 vQ70_144

private theorem pQ70_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 5 7 0 vQ70_144 = vQ70_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_136 : Dense.pack (Q.drop 136) 4312 5 7 0 0 = vQ70_136 :=
  Dense.suffix (start := 136) (count := 8) qQ70_144 pQ70_136

private noncomputable def vQ70_128 : Nat :=
  sevenBlock! Q 4312 5 7 0 128 8 vQ70_136

private theorem pQ70_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 5 7 0 vQ70_136 = vQ70_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_128 : Dense.pack (Q.drop 128) 4312 5 7 0 0 = vQ70_128 :=
  Dense.suffix (start := 128) (count := 8) qQ70_136 pQ70_128

private noncomputable def vQ70_120 : Nat :=
  sevenBlock! Q 4312 5 7 0 120 8 vQ70_128

private theorem pQ70_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 5 7 0 vQ70_128 = vQ70_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_120 : Dense.pack (Q.drop 120) 4312 5 7 0 0 = vQ70_120 :=
  Dense.suffix (start := 120) (count := 8) qQ70_128 pQ70_120

private noncomputable def vQ70_112 : Nat :=
  sevenBlock! Q 4312 5 7 0 112 8 vQ70_120

private theorem pQ70_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 5 7 0 vQ70_120 = vQ70_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_112 : Dense.pack (Q.drop 112) 4312 5 7 0 0 = vQ70_112 :=
  Dense.suffix (start := 112) (count := 8) qQ70_120 pQ70_112

private noncomputable def vQ70_104 : Nat :=
  sevenBlock! Q 4312 5 7 0 104 8 vQ70_112

private theorem pQ70_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 5 7 0 vQ70_112 = vQ70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_104 : Dense.pack (Q.drop 104) 4312 5 7 0 0 = vQ70_104 :=
  Dense.suffix (start := 104) (count := 8) qQ70_112 pQ70_104

private noncomputable def vQ70_96 : Nat :=
  sevenBlock! Q 4312 5 7 0 96 8 vQ70_104

private theorem pQ70_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 5 7 0 vQ70_104 = vQ70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_96 : Dense.pack (Q.drop 96) 4312 5 7 0 0 = vQ70_96 :=
  Dense.suffix (start := 96) (count := 8) qQ70_104 pQ70_96

private noncomputable def vQ70_88 : Nat :=
  sevenBlock! Q 4312 5 7 0 88 8 vQ70_96

private theorem pQ70_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 5 7 0 vQ70_96 = vQ70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_88 : Dense.pack (Q.drop 88) 4312 5 7 0 0 = vQ70_88 :=
  Dense.suffix (start := 88) (count := 8) qQ70_96 pQ70_88

private noncomputable def vQ70_80 : Nat :=
  sevenBlock! Q 4312 5 7 0 80 8 vQ70_88

private theorem pQ70_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 5 7 0 vQ70_88 = vQ70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_80 : Dense.pack (Q.drop 80) 4312 5 7 0 0 = vQ70_80 :=
  Dense.suffix (start := 80) (count := 8) qQ70_88 pQ70_80

private noncomputable def vQ70_72 : Nat :=
  sevenBlock! Q 4312 5 7 0 72 8 vQ70_80

private theorem pQ70_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 5 7 0 vQ70_80 = vQ70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_72 : Dense.pack (Q.drop 72) 4312 5 7 0 0 = vQ70_72 :=
  Dense.suffix (start := 72) (count := 8) qQ70_80 pQ70_72

private noncomputable def vQ70_64 : Nat :=
  sevenBlock! Q 4312 5 7 0 64 8 vQ70_72

private theorem pQ70_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 5 7 0 vQ70_72 = vQ70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_64 : Dense.pack (Q.drop 64) 4312 5 7 0 0 = vQ70_64 :=
  Dense.suffix (start := 64) (count := 8) qQ70_72 pQ70_64

private noncomputable def vQ70_56 : Nat :=
  sevenBlock! Q 4312 5 7 0 56 8 vQ70_64

private theorem pQ70_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 5 7 0 vQ70_64 = vQ70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_56 : Dense.pack (Q.drop 56) 4312 5 7 0 0 = vQ70_56 :=
  Dense.suffix (start := 56) (count := 8) qQ70_64 pQ70_56

private noncomputable def vQ70_48 : Nat :=
  sevenBlock! Q 4312 5 7 0 48 8 vQ70_56

private theorem pQ70_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 5 7 0 vQ70_56 = vQ70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_48 : Dense.pack (Q.drop 48) 4312 5 7 0 0 = vQ70_48 :=
  Dense.suffix (start := 48) (count := 8) qQ70_56 pQ70_48

private noncomputable def vQ70_40 : Nat :=
  sevenBlock! Q 4312 5 7 0 40 8 vQ70_48

private theorem pQ70_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 5 7 0 vQ70_48 = vQ70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_40 : Dense.pack (Q.drop 40) 4312 5 7 0 0 = vQ70_40 :=
  Dense.suffix (start := 40) (count := 8) qQ70_48 pQ70_40

private noncomputable def vQ70_32 : Nat :=
  sevenBlock! Q 4312 5 7 0 32 8 vQ70_40

private theorem pQ70_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 5 7 0 vQ70_40 = vQ70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_32 : Dense.pack (Q.drop 32) 4312 5 7 0 0 = vQ70_32 :=
  Dense.suffix (start := 32) (count := 8) qQ70_40 pQ70_32

private noncomputable def vQ70_24 : Nat :=
  sevenBlock! Q 4312 5 7 0 24 8 vQ70_32

private theorem pQ70_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 5 7 0 vQ70_32 = vQ70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_24 : Dense.pack (Q.drop 24) 4312 5 7 0 0 = vQ70_24 :=
  Dense.suffix (start := 24) (count := 8) qQ70_32 pQ70_24

private noncomputable def vQ70_16 : Nat :=
  sevenBlock! Q 4312 5 7 0 16 8 vQ70_24

private theorem pQ70_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 5 7 0 vQ70_24 = vQ70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_16 : Dense.pack (Q.drop 16) 4312 5 7 0 0 = vQ70_16 :=
  Dense.suffix (start := 16) (count := 8) qQ70_24 pQ70_16

private noncomputable def vQ70_8 : Nat :=
  sevenBlock! Q 4312 5 7 0 8 8 vQ70_16

private theorem pQ70_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 5 7 0 vQ70_16 = vQ70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_8 : Dense.pack (Q.drop 8) 4312 5 7 0 0 = vQ70_8 :=
  Dense.suffix (start := 8) (count := 8) qQ70_16 pQ70_8

private theorem pQ70_0 : Dense.pack (Q.take 8) 4312 5 7 0 vQ70_8 = vP70_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ70_0 : Dense.pack Q 4312 5 7 0 0 = vP70_0 :=
  Dense.first (count := 8) qQ70_8 pQ70_0

theorem joinedB70 : Dense.widePack P 4312 5 7 0 0 = Dense.widePack Q 4312 5 7 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP70_0.trans qQ70_0.symm

end Erdos699.Peaks.Eight.P3150Case172
