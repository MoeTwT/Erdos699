module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (3, 2) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP32_192 : Nat :=
  sevenBlock! P 10765 43 3 2 192 3 0

private theorem qP32_192 : Dense.pack (P.drop 192) 10765 43 3 2 0 = vP32_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP32_184 : Nat :=
  sevenBlock! P 10765 43 3 2 184 8 vP32_192

private theorem pP32_184 :
    Dense.pack ((P.drop 184).take 8) 10765 43 3 2 vP32_192 = vP32_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_184 : Dense.pack (P.drop 184) 10765 43 3 2 0 = vP32_184 :=
  Dense.suffix (start := 184) (count := 8) qP32_192 pP32_184

private noncomputable def vP32_176 : Nat :=
  sevenBlock! P 10765 43 3 2 176 8 vP32_184

private theorem pP32_176 :
    Dense.pack ((P.drop 176).take 8) 10765 43 3 2 vP32_184 = vP32_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_176 : Dense.pack (P.drop 176) 10765 43 3 2 0 = vP32_176 :=
  Dense.suffix (start := 176) (count := 8) qP32_184 pP32_176

private noncomputable def vP32_168 : Nat :=
  sevenBlock! P 10765 43 3 2 168 8 vP32_176

private theorem pP32_168 :
    Dense.pack ((P.drop 168).take 8) 10765 43 3 2 vP32_176 = vP32_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_168 : Dense.pack (P.drop 168) 10765 43 3 2 0 = vP32_168 :=
  Dense.suffix (start := 168) (count := 8) qP32_176 pP32_168

private noncomputable def vP32_160 : Nat :=
  sevenBlock! P 10765 43 3 2 160 8 vP32_168

private theorem pP32_160 :
    Dense.pack ((P.drop 160).take 8) 10765 43 3 2 vP32_168 = vP32_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_160 : Dense.pack (P.drop 160) 10765 43 3 2 0 = vP32_160 :=
  Dense.suffix (start := 160) (count := 8) qP32_168 pP32_160

private noncomputable def vP32_152 : Nat :=
  sevenBlock! P 10765 43 3 2 152 8 vP32_160

private theorem pP32_152 :
    Dense.pack ((P.drop 152).take 8) 10765 43 3 2 vP32_160 = vP32_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_152 : Dense.pack (P.drop 152) 10765 43 3 2 0 = vP32_152 :=
  Dense.suffix (start := 152) (count := 8) qP32_160 pP32_152

private noncomputable def vP32_144 : Nat :=
  sevenBlock! P 10765 43 3 2 144 8 vP32_152

private theorem pP32_144 :
    Dense.pack ((P.drop 144).take 8) 10765 43 3 2 vP32_152 = vP32_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_144 : Dense.pack (P.drop 144) 10765 43 3 2 0 = vP32_144 :=
  Dense.suffix (start := 144) (count := 8) qP32_152 pP32_144

private noncomputable def vP32_136 : Nat :=
  sevenBlock! P 10765 43 3 2 136 8 vP32_144

private theorem pP32_136 :
    Dense.pack ((P.drop 136).take 8) 10765 43 3 2 vP32_144 = vP32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_136 : Dense.pack (P.drop 136) 10765 43 3 2 0 = vP32_136 :=
  Dense.suffix (start := 136) (count := 8) qP32_144 pP32_136

private noncomputable def vP32_128 : Nat :=
  sevenBlock! P 10765 43 3 2 128 8 vP32_136

private theorem pP32_128 :
    Dense.pack ((P.drop 128).take 8) 10765 43 3 2 vP32_136 = vP32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_128 : Dense.pack (P.drop 128) 10765 43 3 2 0 = vP32_128 :=
  Dense.suffix (start := 128) (count := 8) qP32_136 pP32_128

private noncomputable def vP32_120 : Nat :=
  sevenBlock! P 10765 43 3 2 120 8 vP32_128

private theorem pP32_120 :
    Dense.pack ((P.drop 120).take 8) 10765 43 3 2 vP32_128 = vP32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_120 : Dense.pack (P.drop 120) 10765 43 3 2 0 = vP32_120 :=
  Dense.suffix (start := 120) (count := 8) qP32_128 pP32_120

private noncomputable def vP32_112 : Nat :=
  sevenBlock! P 10765 43 3 2 112 8 vP32_120

private theorem pP32_112 :
    Dense.pack ((P.drop 112).take 8) 10765 43 3 2 vP32_120 = vP32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_112 : Dense.pack (P.drop 112) 10765 43 3 2 0 = vP32_112 :=
  Dense.suffix (start := 112) (count := 8) qP32_120 pP32_112

private noncomputable def vP32_104 : Nat :=
  sevenBlock! P 10765 43 3 2 104 8 vP32_112

private theorem pP32_104 :
    Dense.pack ((P.drop 104).take 8) 10765 43 3 2 vP32_112 = vP32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_104 : Dense.pack (P.drop 104) 10765 43 3 2 0 = vP32_104 :=
  Dense.suffix (start := 104) (count := 8) qP32_112 pP32_104

private noncomputable def vP32_96 : Nat :=
  sevenBlock! P 10765 43 3 2 96 8 vP32_104

private theorem pP32_96 :
    Dense.pack ((P.drop 96).take 8) 10765 43 3 2 vP32_104 = vP32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_96 : Dense.pack (P.drop 96) 10765 43 3 2 0 = vP32_96 :=
  Dense.suffix (start := 96) (count := 8) qP32_104 pP32_96

private noncomputable def vP32_88 : Nat :=
  sevenBlock! P 10765 43 3 2 88 8 vP32_96

private theorem pP32_88 :
    Dense.pack ((P.drop 88).take 8) 10765 43 3 2 vP32_96 = vP32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_88 : Dense.pack (P.drop 88) 10765 43 3 2 0 = vP32_88 :=
  Dense.suffix (start := 88) (count := 8) qP32_96 pP32_88

private noncomputable def vP32_80 : Nat :=
  sevenBlock! P 10765 43 3 2 80 8 vP32_88

private theorem pP32_80 :
    Dense.pack ((P.drop 80).take 8) 10765 43 3 2 vP32_88 = vP32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_80 : Dense.pack (P.drop 80) 10765 43 3 2 0 = vP32_80 :=
  Dense.suffix (start := 80) (count := 8) qP32_88 pP32_80

private noncomputable def vP32_72 : Nat :=
  sevenBlock! P 10765 43 3 2 72 8 vP32_80

private theorem pP32_72 :
    Dense.pack ((P.drop 72).take 8) 10765 43 3 2 vP32_80 = vP32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_72 : Dense.pack (P.drop 72) 10765 43 3 2 0 = vP32_72 :=
  Dense.suffix (start := 72) (count := 8) qP32_80 pP32_72

private noncomputable def vP32_64 : Nat :=
  sevenBlock! P 10765 43 3 2 64 8 vP32_72

private theorem pP32_64 :
    Dense.pack ((P.drop 64).take 8) 10765 43 3 2 vP32_72 = vP32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_64 : Dense.pack (P.drop 64) 10765 43 3 2 0 = vP32_64 :=
  Dense.suffix (start := 64) (count := 8) qP32_72 pP32_64

private noncomputable def vP32_56 : Nat :=
  sevenBlock! P 10765 43 3 2 56 8 vP32_64

private theorem pP32_56 :
    Dense.pack ((P.drop 56).take 8) 10765 43 3 2 vP32_64 = vP32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_56 : Dense.pack (P.drop 56) 10765 43 3 2 0 = vP32_56 :=
  Dense.suffix (start := 56) (count := 8) qP32_64 pP32_56

private noncomputable def vP32_48 : Nat :=
  sevenBlock! P 10765 43 3 2 48 8 vP32_56

private theorem pP32_48 :
    Dense.pack ((P.drop 48).take 8) 10765 43 3 2 vP32_56 = vP32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_48 : Dense.pack (P.drop 48) 10765 43 3 2 0 = vP32_48 :=
  Dense.suffix (start := 48) (count := 8) qP32_56 pP32_48

private noncomputable def vP32_40 : Nat :=
  sevenBlock! P 10765 43 3 2 40 8 vP32_48

private theorem pP32_40 :
    Dense.pack ((P.drop 40).take 8) 10765 43 3 2 vP32_48 = vP32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_40 : Dense.pack (P.drop 40) 10765 43 3 2 0 = vP32_40 :=
  Dense.suffix (start := 40) (count := 8) qP32_48 pP32_40

private noncomputable def vP32_32 : Nat :=
  sevenBlock! P 10765 43 3 2 32 8 vP32_40

private theorem pP32_32 :
    Dense.pack ((P.drop 32).take 8) 10765 43 3 2 vP32_40 = vP32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_32 : Dense.pack (P.drop 32) 10765 43 3 2 0 = vP32_32 :=
  Dense.suffix (start := 32) (count := 8) qP32_40 pP32_32

private noncomputable def vP32_24 : Nat :=
  sevenBlock! P 10765 43 3 2 24 8 vP32_32

private theorem pP32_24 :
    Dense.pack ((P.drop 24).take 8) 10765 43 3 2 vP32_32 = vP32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_24 : Dense.pack (P.drop 24) 10765 43 3 2 0 = vP32_24 :=
  Dense.suffix (start := 24) (count := 8) qP32_32 pP32_24

private noncomputable def vP32_16 : Nat :=
  sevenBlock! P 10765 43 3 2 16 8 vP32_24

private theorem pP32_16 :
    Dense.pack ((P.drop 16).take 8) 10765 43 3 2 vP32_24 = vP32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_16 : Dense.pack (P.drop 16) 10765 43 3 2 0 = vP32_16 :=
  Dense.suffix (start := 16) (count := 8) qP32_24 pP32_16

private noncomputable def vP32_8 : Nat :=
  sevenBlock! P 10765 43 3 2 8 8 vP32_16

private theorem pP32_8 :
    Dense.pack ((P.drop 8).take 8) 10765 43 3 2 vP32_16 = vP32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_8 : Dense.pack (P.drop 8) 10765 43 3 2 0 = vP32_8 :=
  Dense.suffix (start := 8) (count := 8) qP32_16 pP32_8

private noncomputable def result32 : Nat :=
  sevenBlock! P 10765 43 3 2 0 8 vP32_8

private theorem pP32_0 :
    Dense.pack (P.take 8) 10765 43 3 2 vP32_8 = result32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_0 : Dense.pack P 10765 43 3 2 0 = result32 :=
  Dense.first (count := 8) qP32_8 pP32_0

private noncomputable def vQ32_192 : Nat :=
  sevenBlock! Q 10765 43 3 2 192 3 0

private theorem qQ32_192 : Dense.pack (Q.drop 192) 10765 43 3 2 0 = vQ32_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ32_184 : Nat :=
  sevenBlock! Q 10765 43 3 2 184 8 vQ32_192

private theorem pQ32_184 :
    Dense.pack ((Q.drop 184).take 8) 10765 43 3 2 vQ32_192 = vQ32_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_184 : Dense.pack (Q.drop 184) 10765 43 3 2 0 = vQ32_184 :=
  Dense.suffix (start := 184) (count := 8) qQ32_192 pQ32_184

private noncomputable def vQ32_176 : Nat :=
  sevenBlock! Q 10765 43 3 2 176 8 vQ32_184

private theorem pQ32_176 :
    Dense.pack ((Q.drop 176).take 8) 10765 43 3 2 vQ32_184 = vQ32_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_176 : Dense.pack (Q.drop 176) 10765 43 3 2 0 = vQ32_176 :=
  Dense.suffix (start := 176) (count := 8) qQ32_184 pQ32_176

private noncomputable def vQ32_168 : Nat :=
  sevenBlock! Q 10765 43 3 2 168 8 vQ32_176

private theorem pQ32_168 :
    Dense.pack ((Q.drop 168).take 8) 10765 43 3 2 vQ32_176 = vQ32_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_168 : Dense.pack (Q.drop 168) 10765 43 3 2 0 = vQ32_168 :=
  Dense.suffix (start := 168) (count := 8) qQ32_176 pQ32_168

private noncomputable def vQ32_160 : Nat :=
  sevenBlock! Q 10765 43 3 2 160 8 vQ32_168

private theorem pQ32_160 :
    Dense.pack ((Q.drop 160).take 8) 10765 43 3 2 vQ32_168 = vQ32_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_160 : Dense.pack (Q.drop 160) 10765 43 3 2 0 = vQ32_160 :=
  Dense.suffix (start := 160) (count := 8) qQ32_168 pQ32_160

private noncomputable def vQ32_152 : Nat :=
  sevenBlock! Q 10765 43 3 2 152 8 vQ32_160

private theorem pQ32_152 :
    Dense.pack ((Q.drop 152).take 8) 10765 43 3 2 vQ32_160 = vQ32_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_152 : Dense.pack (Q.drop 152) 10765 43 3 2 0 = vQ32_152 :=
  Dense.suffix (start := 152) (count := 8) qQ32_160 pQ32_152

private noncomputable def vQ32_144 : Nat :=
  sevenBlock! Q 10765 43 3 2 144 8 vQ32_152

private theorem pQ32_144 :
    Dense.pack ((Q.drop 144).take 8) 10765 43 3 2 vQ32_152 = vQ32_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_144 : Dense.pack (Q.drop 144) 10765 43 3 2 0 = vQ32_144 :=
  Dense.suffix (start := 144) (count := 8) qQ32_152 pQ32_144

private noncomputable def vQ32_136 : Nat :=
  sevenBlock! Q 10765 43 3 2 136 8 vQ32_144

private theorem pQ32_136 :
    Dense.pack ((Q.drop 136).take 8) 10765 43 3 2 vQ32_144 = vQ32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_136 : Dense.pack (Q.drop 136) 10765 43 3 2 0 = vQ32_136 :=
  Dense.suffix (start := 136) (count := 8) qQ32_144 pQ32_136

private noncomputable def vQ32_128 : Nat :=
  sevenBlock! Q 10765 43 3 2 128 8 vQ32_136

private theorem pQ32_128 :
    Dense.pack ((Q.drop 128).take 8) 10765 43 3 2 vQ32_136 = vQ32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_128 : Dense.pack (Q.drop 128) 10765 43 3 2 0 = vQ32_128 :=
  Dense.suffix (start := 128) (count := 8) qQ32_136 pQ32_128

private noncomputable def vQ32_120 : Nat :=
  sevenBlock! Q 10765 43 3 2 120 8 vQ32_128

private theorem pQ32_120 :
    Dense.pack ((Q.drop 120).take 8) 10765 43 3 2 vQ32_128 = vQ32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_120 : Dense.pack (Q.drop 120) 10765 43 3 2 0 = vQ32_120 :=
  Dense.suffix (start := 120) (count := 8) qQ32_128 pQ32_120

private noncomputable def vQ32_112 : Nat :=
  sevenBlock! Q 10765 43 3 2 112 8 vQ32_120

private theorem pQ32_112 :
    Dense.pack ((Q.drop 112).take 8) 10765 43 3 2 vQ32_120 = vQ32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_112 : Dense.pack (Q.drop 112) 10765 43 3 2 0 = vQ32_112 :=
  Dense.suffix (start := 112) (count := 8) qQ32_120 pQ32_112

private noncomputable def vQ32_104 : Nat :=
  sevenBlock! Q 10765 43 3 2 104 8 vQ32_112

private theorem pQ32_104 :
    Dense.pack ((Q.drop 104).take 8) 10765 43 3 2 vQ32_112 = vQ32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_104 : Dense.pack (Q.drop 104) 10765 43 3 2 0 = vQ32_104 :=
  Dense.suffix (start := 104) (count := 8) qQ32_112 pQ32_104

private noncomputable def vQ32_96 : Nat :=
  sevenBlock! Q 10765 43 3 2 96 8 vQ32_104

private theorem pQ32_96 :
    Dense.pack ((Q.drop 96).take 8) 10765 43 3 2 vQ32_104 = vQ32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_96 : Dense.pack (Q.drop 96) 10765 43 3 2 0 = vQ32_96 :=
  Dense.suffix (start := 96) (count := 8) qQ32_104 pQ32_96

private noncomputable def vQ32_88 : Nat :=
  sevenBlock! Q 10765 43 3 2 88 8 vQ32_96

private theorem pQ32_88 :
    Dense.pack ((Q.drop 88).take 8) 10765 43 3 2 vQ32_96 = vQ32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_88 : Dense.pack (Q.drop 88) 10765 43 3 2 0 = vQ32_88 :=
  Dense.suffix (start := 88) (count := 8) qQ32_96 pQ32_88

private noncomputable def vQ32_80 : Nat :=
  sevenBlock! Q 10765 43 3 2 80 8 vQ32_88

private theorem pQ32_80 :
    Dense.pack ((Q.drop 80).take 8) 10765 43 3 2 vQ32_88 = vQ32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_80 : Dense.pack (Q.drop 80) 10765 43 3 2 0 = vQ32_80 :=
  Dense.suffix (start := 80) (count := 8) qQ32_88 pQ32_80

private noncomputable def vQ32_72 : Nat :=
  sevenBlock! Q 10765 43 3 2 72 8 vQ32_80

private theorem pQ32_72 :
    Dense.pack ((Q.drop 72).take 8) 10765 43 3 2 vQ32_80 = vQ32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_72 : Dense.pack (Q.drop 72) 10765 43 3 2 0 = vQ32_72 :=
  Dense.suffix (start := 72) (count := 8) qQ32_80 pQ32_72

private noncomputable def vQ32_64 : Nat :=
  sevenBlock! Q 10765 43 3 2 64 8 vQ32_72

private theorem pQ32_64 :
    Dense.pack ((Q.drop 64).take 8) 10765 43 3 2 vQ32_72 = vQ32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_64 : Dense.pack (Q.drop 64) 10765 43 3 2 0 = vQ32_64 :=
  Dense.suffix (start := 64) (count := 8) qQ32_72 pQ32_64

private noncomputable def vQ32_56 : Nat :=
  sevenBlock! Q 10765 43 3 2 56 8 vQ32_64

private theorem pQ32_56 :
    Dense.pack ((Q.drop 56).take 8) 10765 43 3 2 vQ32_64 = vQ32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_56 : Dense.pack (Q.drop 56) 10765 43 3 2 0 = vQ32_56 :=
  Dense.suffix (start := 56) (count := 8) qQ32_64 pQ32_56

private noncomputable def vQ32_48 : Nat :=
  sevenBlock! Q 10765 43 3 2 48 8 vQ32_56

private theorem pQ32_48 :
    Dense.pack ((Q.drop 48).take 8) 10765 43 3 2 vQ32_56 = vQ32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_48 : Dense.pack (Q.drop 48) 10765 43 3 2 0 = vQ32_48 :=
  Dense.suffix (start := 48) (count := 8) qQ32_56 pQ32_48

private noncomputable def vQ32_40 : Nat :=
  sevenBlock! Q 10765 43 3 2 40 8 vQ32_48

private theorem pQ32_40 :
    Dense.pack ((Q.drop 40).take 8) 10765 43 3 2 vQ32_48 = vQ32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_40 : Dense.pack (Q.drop 40) 10765 43 3 2 0 = vQ32_40 :=
  Dense.suffix (start := 40) (count := 8) qQ32_48 pQ32_40

private noncomputable def vQ32_32 : Nat :=
  sevenBlock! Q 10765 43 3 2 32 8 vQ32_40

private theorem pQ32_32 :
    Dense.pack ((Q.drop 32).take 8) 10765 43 3 2 vQ32_40 = vQ32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_32 : Dense.pack (Q.drop 32) 10765 43 3 2 0 = vQ32_32 :=
  Dense.suffix (start := 32) (count := 8) qQ32_40 pQ32_32

private noncomputable def vQ32_24 : Nat :=
  sevenBlock! Q 10765 43 3 2 24 8 vQ32_32

private theorem pQ32_24 :
    Dense.pack ((Q.drop 24).take 8) 10765 43 3 2 vQ32_32 = vQ32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_24 : Dense.pack (Q.drop 24) 10765 43 3 2 0 = vQ32_24 :=
  Dense.suffix (start := 24) (count := 8) qQ32_32 pQ32_24

private noncomputable def vQ32_16 : Nat :=
  sevenBlock! Q 10765 43 3 2 16 8 vQ32_24

private theorem pQ32_16 :
    Dense.pack ((Q.drop 16).take 8) 10765 43 3 2 vQ32_24 = vQ32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_16 : Dense.pack (Q.drop 16) 10765 43 3 2 0 = vQ32_16 :=
  Dense.suffix (start := 16) (count := 8) qQ32_24 pQ32_16

private noncomputable def vQ32_8 : Nat :=
  sevenBlock! Q 10765 43 3 2 8 8 vQ32_16

private theorem pQ32_8 :
    Dense.pack ((Q.drop 8).take 8) 10765 43 3 2 vQ32_16 = vQ32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_8 : Dense.pack (Q.drop 8) 10765 43 3 2 0 = vQ32_8 :=
  Dense.suffix (start := 8) (count := 8) qQ32_16 pQ32_8

private theorem pQ32_0 :
    Dense.pack (Q.take 8) 10765 43 3 2 vQ32_8 = result32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_0 : Dense.pack Q 10765 43 3 2 0 = result32 :=
  Dense.first (count := 8) qQ32_8 pQ32_0

theorem verifyB32 : Dense.widePack P 10765 43 3 2 0 = Dense.widePack Q 10765 43 3 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP32_0,qQ32_0]

end Erdos699.Peaks.Eight.Ord0341.P194
