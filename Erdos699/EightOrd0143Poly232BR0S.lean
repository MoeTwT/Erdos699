module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Smaller Taylor checks for first coordinate 0, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP03_232 : Nat :=
  fastBlock! P 23500 25 0 3 232 1 0

private theorem qP03_232 : Nodes.pack (P.drop 232) 23500 25 0 3 0 = vP03_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP03_224 : Nat :=
  fastBlock! P 23500 25 0 3 224 8 vP03_232

private theorem pP03_224 :
    Nodes.pack ((P.drop 224).take 8) 23500 25 0 3 vP03_232 = vP03_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_224 : Nodes.pack (P.drop 224) 23500 25 0 3 0 = vP03_224 :=
  Nodes.suffix (start := 224) (count := 8) qP03_232 pP03_224

private noncomputable def vP03_216 : Nat :=
  fastBlock! P 23500 25 0 3 216 8 vP03_224

private theorem pP03_216 :
    Nodes.pack ((P.drop 216).take 8) 23500 25 0 3 vP03_224 = vP03_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_216 : Nodes.pack (P.drop 216) 23500 25 0 3 0 = vP03_216 :=
  Nodes.suffix (start := 216) (count := 8) qP03_224 pP03_216

private noncomputable def vP03_208 : Nat :=
  fastBlock! P 23500 25 0 3 208 8 vP03_216

private theorem pP03_208 :
    Nodes.pack ((P.drop 208).take 8) 23500 25 0 3 vP03_216 = vP03_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_208 : Nodes.pack (P.drop 208) 23500 25 0 3 0 = vP03_208 :=
  Nodes.suffix (start := 208) (count := 8) qP03_216 pP03_208

private noncomputable def vP03_200 : Nat :=
  fastBlock! P 23500 25 0 3 200 8 vP03_208

private theorem pP03_200 :
    Nodes.pack ((P.drop 200).take 8) 23500 25 0 3 vP03_208 = vP03_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_200 : Nodes.pack (P.drop 200) 23500 25 0 3 0 = vP03_200 :=
  Nodes.suffix (start := 200) (count := 8) qP03_208 pP03_200

private noncomputable def vP03_192 : Nat :=
  fastBlock! P 23500 25 0 3 192 8 vP03_200

private theorem pP03_192 :
    Nodes.pack ((P.drop 192).take 8) 23500 25 0 3 vP03_200 = vP03_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_192 : Nodes.pack (P.drop 192) 23500 25 0 3 0 = vP03_192 :=
  Nodes.suffix (start := 192) (count := 8) qP03_200 pP03_192

private noncomputable def vP03_184 : Nat :=
  fastBlock! P 23500 25 0 3 184 8 vP03_192

private theorem pP03_184 :
    Nodes.pack ((P.drop 184).take 8) 23500 25 0 3 vP03_192 = vP03_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_184 : Nodes.pack (P.drop 184) 23500 25 0 3 0 = vP03_184 :=
  Nodes.suffix (start := 184) (count := 8) qP03_192 pP03_184

private noncomputable def vP03_176 : Nat :=
  fastBlock! P 23500 25 0 3 176 8 vP03_184

private theorem pP03_176 :
    Nodes.pack ((P.drop 176).take 8) 23500 25 0 3 vP03_184 = vP03_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_176 : Nodes.pack (P.drop 176) 23500 25 0 3 0 = vP03_176 :=
  Nodes.suffix (start := 176) (count := 8) qP03_184 pP03_176

private noncomputable def vP03_168 : Nat :=
  fastBlock! P 23500 25 0 3 168 8 vP03_176

private theorem pP03_168 :
    Nodes.pack ((P.drop 168).take 8) 23500 25 0 3 vP03_176 = vP03_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_168 : Nodes.pack (P.drop 168) 23500 25 0 3 0 = vP03_168 :=
  Nodes.suffix (start := 168) (count := 8) qP03_176 pP03_168

private noncomputable def vP03_160 : Nat :=
  fastBlock! P 23500 25 0 3 160 8 vP03_168

private theorem pP03_160 :
    Nodes.pack ((P.drop 160).take 8) 23500 25 0 3 vP03_168 = vP03_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_160 : Nodes.pack (P.drop 160) 23500 25 0 3 0 = vP03_160 :=
  Nodes.suffix (start := 160) (count := 8) qP03_168 pP03_160

private noncomputable def vP03_152 : Nat :=
  fastBlock! P 23500 25 0 3 152 8 vP03_160

private theorem pP03_152 :
    Nodes.pack ((P.drop 152).take 8) 23500 25 0 3 vP03_160 = vP03_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_152 : Nodes.pack (P.drop 152) 23500 25 0 3 0 = vP03_152 :=
  Nodes.suffix (start := 152) (count := 8) qP03_160 pP03_152

private noncomputable def vP03_144 : Nat :=
  fastBlock! P 23500 25 0 3 144 8 vP03_152

private theorem pP03_144 :
    Nodes.pack ((P.drop 144).take 8) 23500 25 0 3 vP03_152 = vP03_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_144 : Nodes.pack (P.drop 144) 23500 25 0 3 0 = vP03_144 :=
  Nodes.suffix (start := 144) (count := 8) qP03_152 pP03_144

private noncomputable def vP03_136 : Nat :=
  fastBlock! P 23500 25 0 3 136 8 vP03_144

private theorem pP03_136 :
    Nodes.pack ((P.drop 136).take 8) 23500 25 0 3 vP03_144 = vP03_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_136 : Nodes.pack (P.drop 136) 23500 25 0 3 0 = vP03_136 :=
  Nodes.suffix (start := 136) (count := 8) qP03_144 pP03_136

private noncomputable def vP03_128 : Nat :=
  fastBlock! P 23500 25 0 3 128 8 vP03_136

private theorem pP03_128 :
    Nodes.pack ((P.drop 128).take 8) 23500 25 0 3 vP03_136 = vP03_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_128 : Nodes.pack (P.drop 128) 23500 25 0 3 0 = vP03_128 :=
  Nodes.suffix (start := 128) (count := 8) qP03_136 pP03_128

private noncomputable def vP03_120 : Nat :=
  fastBlock! P 23500 25 0 3 120 8 vP03_128

private theorem pP03_120 :
    Nodes.pack ((P.drop 120).take 8) 23500 25 0 3 vP03_128 = vP03_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_120 : Nodes.pack (P.drop 120) 23500 25 0 3 0 = vP03_120 :=
  Nodes.suffix (start := 120) (count := 8) qP03_128 pP03_120

private noncomputable def vP03_112 : Nat :=
  fastBlock! P 23500 25 0 3 112 8 vP03_120

private theorem pP03_112 :
    Nodes.pack ((P.drop 112).take 8) 23500 25 0 3 vP03_120 = vP03_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_112 : Nodes.pack (P.drop 112) 23500 25 0 3 0 = vP03_112 :=
  Nodes.suffix (start := 112) (count := 8) qP03_120 pP03_112

private noncomputable def vP03_104 : Nat :=
  fastBlock! P 23500 25 0 3 104 8 vP03_112

private theorem pP03_104 :
    Nodes.pack ((P.drop 104).take 8) 23500 25 0 3 vP03_112 = vP03_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_104 : Nodes.pack (P.drop 104) 23500 25 0 3 0 = vP03_104 :=
  Nodes.suffix (start := 104) (count := 8) qP03_112 pP03_104

private noncomputable def vP03_96 : Nat :=
  fastBlock! P 23500 25 0 3 96 8 vP03_104

private theorem pP03_96 :
    Nodes.pack ((P.drop 96).take 8) 23500 25 0 3 vP03_104 = vP03_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_96 : Nodes.pack (P.drop 96) 23500 25 0 3 0 = vP03_96 :=
  Nodes.suffix (start := 96) (count := 8) qP03_104 pP03_96

private noncomputable def vP03_88 : Nat :=
  fastBlock! P 23500 25 0 3 88 8 vP03_96

private theorem pP03_88 :
    Nodes.pack ((P.drop 88).take 8) 23500 25 0 3 vP03_96 = vP03_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_88 : Nodes.pack (P.drop 88) 23500 25 0 3 0 = vP03_88 :=
  Nodes.suffix (start := 88) (count := 8) qP03_96 pP03_88

private noncomputable def vP03_80 : Nat :=
  fastBlock! P 23500 25 0 3 80 8 vP03_88

private theorem pP03_80 :
    Nodes.pack ((P.drop 80).take 8) 23500 25 0 3 vP03_88 = vP03_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_80 : Nodes.pack (P.drop 80) 23500 25 0 3 0 = vP03_80 :=
  Nodes.suffix (start := 80) (count := 8) qP03_88 pP03_80

private noncomputable def vP03_72 : Nat :=
  fastBlock! P 23500 25 0 3 72 8 vP03_80

private theorem pP03_72 :
    Nodes.pack ((P.drop 72).take 8) 23500 25 0 3 vP03_80 = vP03_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_72 : Nodes.pack (P.drop 72) 23500 25 0 3 0 = vP03_72 :=
  Nodes.suffix (start := 72) (count := 8) qP03_80 pP03_72

private noncomputable def vP03_64 : Nat :=
  fastBlock! P 23500 25 0 3 64 8 vP03_72

private theorem pP03_64 :
    Nodes.pack ((P.drop 64).take 8) 23500 25 0 3 vP03_72 = vP03_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_64 : Nodes.pack (P.drop 64) 23500 25 0 3 0 = vP03_64 :=
  Nodes.suffix (start := 64) (count := 8) qP03_72 pP03_64

private noncomputable def vP03_56 : Nat :=
  fastBlock! P 23500 25 0 3 56 8 vP03_64

private theorem pP03_56 :
    Nodes.pack ((P.drop 56).take 8) 23500 25 0 3 vP03_64 = vP03_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_56 : Nodes.pack (P.drop 56) 23500 25 0 3 0 = vP03_56 :=
  Nodes.suffix (start := 56) (count := 8) qP03_64 pP03_56

private noncomputable def vP03_48 : Nat :=
  fastBlock! P 23500 25 0 3 48 8 vP03_56

private theorem pP03_48 :
    Nodes.pack ((P.drop 48).take 8) 23500 25 0 3 vP03_56 = vP03_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_48 : Nodes.pack (P.drop 48) 23500 25 0 3 0 = vP03_48 :=
  Nodes.suffix (start := 48) (count := 8) qP03_56 pP03_48

private noncomputable def vP03_40 : Nat :=
  fastBlock! P 23500 25 0 3 40 8 vP03_48

private theorem pP03_40 :
    Nodes.pack ((P.drop 40).take 8) 23500 25 0 3 vP03_48 = vP03_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_40 : Nodes.pack (P.drop 40) 23500 25 0 3 0 = vP03_40 :=
  Nodes.suffix (start := 40) (count := 8) qP03_48 pP03_40

private noncomputable def vP03_32 : Nat :=
  fastBlock! P 23500 25 0 3 32 8 vP03_40

private theorem pP03_32 :
    Nodes.pack ((P.drop 32).take 8) 23500 25 0 3 vP03_40 = vP03_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_32 : Nodes.pack (P.drop 32) 23500 25 0 3 0 = vP03_32 :=
  Nodes.suffix (start := 32) (count := 8) qP03_40 pP03_32

private noncomputable def vP03_24 : Nat :=
  fastBlock! P 23500 25 0 3 24 8 vP03_32

private theorem pP03_24 :
    Nodes.pack ((P.drop 24).take 8) 23500 25 0 3 vP03_32 = vP03_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_24 : Nodes.pack (P.drop 24) 23500 25 0 3 0 = vP03_24 :=
  Nodes.suffix (start := 24) (count := 8) qP03_32 pP03_24

private noncomputable def vP03_16 : Nat :=
  fastBlock! P 23500 25 0 3 16 8 vP03_24

private theorem pP03_16 :
    Nodes.pack ((P.drop 16).take 8) 23500 25 0 3 vP03_24 = vP03_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_16 : Nodes.pack (P.drop 16) 23500 25 0 3 0 = vP03_16 :=
  Nodes.suffix (start := 16) (count := 8) qP03_24 pP03_16

private noncomputable def vP03_8 : Nat :=
  fastBlock! P 23500 25 0 3 8 8 vP03_16

private theorem pP03_8 :
    Nodes.pack ((P.drop 8).take 8) 23500 25 0 3 vP03_16 = vP03_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_8 : Nodes.pack (P.drop 8) 23500 25 0 3 0 = vP03_8 :=
  Nodes.suffix (start := 8) (count := 8) qP03_16 pP03_8

private noncomputable def vP03_0 : Nat :=
  fastBlock! P 23500 25 0 3 0 8 vP03_8

private theorem pP03_0 :
    Nodes.pack (P.take 8) 23500 25 0 3 vP03_8 = vP03_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_0 : Nodes.pack P 23500 25 0 3 0 = vP03_0 :=
  Nodes.first (count := 8) qP03_8 pP03_0

private noncomputable def vQ03_232 : Nat :=
  fastBlock! Q 23500 25 0 3 232 1 0

private theorem qQ03_232 : Nodes.pack (Q.drop 232) 23500 25 0 3 0 = vQ03_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ03_224 : Nat :=
  fastBlock! Q 23500 25 0 3 224 8 vQ03_232

private theorem pQ03_224 :
    Nodes.pack ((Q.drop 224).take 8) 23500 25 0 3 vQ03_232 = vQ03_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_224 : Nodes.pack (Q.drop 224) 23500 25 0 3 0 = vQ03_224 :=
  Nodes.suffix (start := 224) (count := 8) qQ03_232 pQ03_224

private noncomputable def vQ03_216 : Nat :=
  fastBlock! Q 23500 25 0 3 216 8 vQ03_224

private theorem pQ03_216 :
    Nodes.pack ((Q.drop 216).take 8) 23500 25 0 3 vQ03_224 = vQ03_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_216 : Nodes.pack (Q.drop 216) 23500 25 0 3 0 = vQ03_216 :=
  Nodes.suffix (start := 216) (count := 8) qQ03_224 pQ03_216

private noncomputable def vQ03_208 : Nat :=
  fastBlock! Q 23500 25 0 3 208 8 vQ03_216

private theorem pQ03_208 :
    Nodes.pack ((Q.drop 208).take 8) 23500 25 0 3 vQ03_216 = vQ03_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_208 : Nodes.pack (Q.drop 208) 23500 25 0 3 0 = vQ03_208 :=
  Nodes.suffix (start := 208) (count := 8) qQ03_216 pQ03_208

private noncomputable def vQ03_200 : Nat :=
  fastBlock! Q 23500 25 0 3 200 8 vQ03_208

private theorem pQ03_200 :
    Nodes.pack ((Q.drop 200).take 8) 23500 25 0 3 vQ03_208 = vQ03_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_200 : Nodes.pack (Q.drop 200) 23500 25 0 3 0 = vQ03_200 :=
  Nodes.suffix (start := 200) (count := 8) qQ03_208 pQ03_200

private noncomputable def vQ03_192 : Nat :=
  fastBlock! Q 23500 25 0 3 192 8 vQ03_200

private theorem pQ03_192 :
    Nodes.pack ((Q.drop 192).take 8) 23500 25 0 3 vQ03_200 = vQ03_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_192 : Nodes.pack (Q.drop 192) 23500 25 0 3 0 = vQ03_192 :=
  Nodes.suffix (start := 192) (count := 8) qQ03_200 pQ03_192

private noncomputable def vQ03_184 : Nat :=
  fastBlock! Q 23500 25 0 3 184 8 vQ03_192

private theorem pQ03_184 :
    Nodes.pack ((Q.drop 184).take 8) 23500 25 0 3 vQ03_192 = vQ03_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_184 : Nodes.pack (Q.drop 184) 23500 25 0 3 0 = vQ03_184 :=
  Nodes.suffix (start := 184) (count := 8) qQ03_192 pQ03_184

private noncomputable def vQ03_176 : Nat :=
  fastBlock! Q 23500 25 0 3 176 8 vQ03_184

private theorem pQ03_176 :
    Nodes.pack ((Q.drop 176).take 8) 23500 25 0 3 vQ03_184 = vQ03_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_176 : Nodes.pack (Q.drop 176) 23500 25 0 3 0 = vQ03_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ03_184 pQ03_176

private noncomputable def vQ03_168 : Nat :=
  fastBlock! Q 23500 25 0 3 168 8 vQ03_176

private theorem pQ03_168 :
    Nodes.pack ((Q.drop 168).take 8) 23500 25 0 3 vQ03_176 = vQ03_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_168 : Nodes.pack (Q.drop 168) 23500 25 0 3 0 = vQ03_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ03_176 pQ03_168

private noncomputable def vQ03_160 : Nat :=
  fastBlock! Q 23500 25 0 3 160 8 vQ03_168

private theorem pQ03_160 :
    Nodes.pack ((Q.drop 160).take 8) 23500 25 0 3 vQ03_168 = vQ03_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_160 : Nodes.pack (Q.drop 160) 23500 25 0 3 0 = vQ03_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ03_168 pQ03_160

private noncomputable def vQ03_152 : Nat :=
  fastBlock! Q 23500 25 0 3 152 8 vQ03_160

private theorem pQ03_152 :
    Nodes.pack ((Q.drop 152).take 8) 23500 25 0 3 vQ03_160 = vQ03_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_152 : Nodes.pack (Q.drop 152) 23500 25 0 3 0 = vQ03_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ03_160 pQ03_152

private noncomputable def vQ03_144 : Nat :=
  fastBlock! Q 23500 25 0 3 144 8 vQ03_152

private theorem pQ03_144 :
    Nodes.pack ((Q.drop 144).take 8) 23500 25 0 3 vQ03_152 = vQ03_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_144 : Nodes.pack (Q.drop 144) 23500 25 0 3 0 = vQ03_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ03_152 pQ03_144

private noncomputable def vQ03_136 : Nat :=
  fastBlock! Q 23500 25 0 3 136 8 vQ03_144

private theorem pQ03_136 :
    Nodes.pack ((Q.drop 136).take 8) 23500 25 0 3 vQ03_144 = vQ03_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_136 : Nodes.pack (Q.drop 136) 23500 25 0 3 0 = vQ03_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ03_144 pQ03_136

private noncomputable def vQ03_128 : Nat :=
  fastBlock! Q 23500 25 0 3 128 8 vQ03_136

private theorem pQ03_128 :
    Nodes.pack ((Q.drop 128).take 8) 23500 25 0 3 vQ03_136 = vQ03_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_128 : Nodes.pack (Q.drop 128) 23500 25 0 3 0 = vQ03_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ03_136 pQ03_128

private noncomputable def vQ03_120 : Nat :=
  fastBlock! Q 23500 25 0 3 120 8 vQ03_128

private theorem pQ03_120 :
    Nodes.pack ((Q.drop 120).take 8) 23500 25 0 3 vQ03_128 = vQ03_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_120 : Nodes.pack (Q.drop 120) 23500 25 0 3 0 = vQ03_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ03_128 pQ03_120

private noncomputable def vQ03_112 : Nat :=
  fastBlock! Q 23500 25 0 3 112 8 vQ03_120

private theorem pQ03_112 :
    Nodes.pack ((Q.drop 112).take 8) 23500 25 0 3 vQ03_120 = vQ03_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_112 : Nodes.pack (Q.drop 112) 23500 25 0 3 0 = vQ03_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ03_120 pQ03_112

private noncomputable def vQ03_104 : Nat :=
  fastBlock! Q 23500 25 0 3 104 8 vQ03_112

private theorem pQ03_104 :
    Nodes.pack ((Q.drop 104).take 8) 23500 25 0 3 vQ03_112 = vQ03_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_104 : Nodes.pack (Q.drop 104) 23500 25 0 3 0 = vQ03_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ03_112 pQ03_104

private noncomputable def vQ03_96 : Nat :=
  fastBlock! Q 23500 25 0 3 96 8 vQ03_104

private theorem pQ03_96 :
    Nodes.pack ((Q.drop 96).take 8) 23500 25 0 3 vQ03_104 = vQ03_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_96 : Nodes.pack (Q.drop 96) 23500 25 0 3 0 = vQ03_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ03_104 pQ03_96

private noncomputable def vQ03_88 : Nat :=
  fastBlock! Q 23500 25 0 3 88 8 vQ03_96

private theorem pQ03_88 :
    Nodes.pack ((Q.drop 88).take 8) 23500 25 0 3 vQ03_96 = vQ03_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_88 : Nodes.pack (Q.drop 88) 23500 25 0 3 0 = vQ03_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ03_96 pQ03_88

private noncomputable def vQ03_80 : Nat :=
  fastBlock! Q 23500 25 0 3 80 8 vQ03_88

private theorem pQ03_80 :
    Nodes.pack ((Q.drop 80).take 8) 23500 25 0 3 vQ03_88 = vQ03_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_80 : Nodes.pack (Q.drop 80) 23500 25 0 3 0 = vQ03_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ03_88 pQ03_80

private noncomputable def vQ03_72 : Nat :=
  fastBlock! Q 23500 25 0 3 72 8 vQ03_80

private theorem pQ03_72 :
    Nodes.pack ((Q.drop 72).take 8) 23500 25 0 3 vQ03_80 = vQ03_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_72 : Nodes.pack (Q.drop 72) 23500 25 0 3 0 = vQ03_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ03_80 pQ03_72

private noncomputable def vQ03_64 : Nat :=
  fastBlock! Q 23500 25 0 3 64 8 vQ03_72

private theorem pQ03_64 :
    Nodes.pack ((Q.drop 64).take 8) 23500 25 0 3 vQ03_72 = vQ03_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_64 : Nodes.pack (Q.drop 64) 23500 25 0 3 0 = vQ03_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ03_72 pQ03_64

private noncomputable def vQ03_56 : Nat :=
  fastBlock! Q 23500 25 0 3 56 8 vQ03_64

private theorem pQ03_56 :
    Nodes.pack ((Q.drop 56).take 8) 23500 25 0 3 vQ03_64 = vQ03_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_56 : Nodes.pack (Q.drop 56) 23500 25 0 3 0 = vQ03_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ03_64 pQ03_56

private noncomputable def vQ03_48 : Nat :=
  fastBlock! Q 23500 25 0 3 48 8 vQ03_56

private theorem pQ03_48 :
    Nodes.pack ((Q.drop 48).take 8) 23500 25 0 3 vQ03_56 = vQ03_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_48 : Nodes.pack (Q.drop 48) 23500 25 0 3 0 = vQ03_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ03_56 pQ03_48

private noncomputable def vQ03_40 : Nat :=
  fastBlock! Q 23500 25 0 3 40 8 vQ03_48

private theorem pQ03_40 :
    Nodes.pack ((Q.drop 40).take 8) 23500 25 0 3 vQ03_48 = vQ03_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_40 : Nodes.pack (Q.drop 40) 23500 25 0 3 0 = vQ03_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ03_48 pQ03_40

private noncomputable def vQ03_32 : Nat :=
  fastBlock! Q 23500 25 0 3 32 8 vQ03_40

private theorem pQ03_32 :
    Nodes.pack ((Q.drop 32).take 8) 23500 25 0 3 vQ03_40 = vQ03_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_32 : Nodes.pack (Q.drop 32) 23500 25 0 3 0 = vQ03_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ03_40 pQ03_32

private noncomputable def vQ03_24 : Nat :=
  fastBlock! Q 23500 25 0 3 24 8 vQ03_32

private theorem pQ03_24 :
    Nodes.pack ((Q.drop 24).take 8) 23500 25 0 3 vQ03_32 = vQ03_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_24 : Nodes.pack (Q.drop 24) 23500 25 0 3 0 = vQ03_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ03_32 pQ03_24

private noncomputable def vQ03_16 : Nat :=
  fastBlock! Q 23500 25 0 3 16 8 vQ03_24

private theorem pQ03_16 :
    Nodes.pack ((Q.drop 16).take 8) 23500 25 0 3 vQ03_24 = vQ03_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_16 : Nodes.pack (Q.drop 16) 23500 25 0 3 0 = vQ03_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ03_24 pQ03_16

private noncomputable def vQ03_8 : Nat :=
  fastBlock! Q 23500 25 0 3 8 8 vQ03_16

private theorem pQ03_8 :
    Nodes.pack ((Q.drop 8).take 8) 23500 25 0 3 vQ03_16 = vQ03_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_8 : Nodes.pack (Q.drop 8) 23500 25 0 3 0 = vQ03_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ03_16 pQ03_8

private noncomputable def vQ03_0 : Nat :=
  fastBlock! Q 23500 25 0 3 0 8 vQ03_8

private theorem pQ03_0 :
    Nodes.pack (Q.take 8) 23500 25 0 3 vQ03_8 = vQ03_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_0 : Nodes.pack Q 23500 25 0 3 0 = vQ03_0 :=
  Nodes.first (count := 8) qQ03_8 pQ03_0

theorem verifyB03 : Nodes.widePack P 23500 25 0 3 0 = Nodes.widePack Q 23500 25 0 3 0 := by
  exact (Nodes.widePack_eq P 23500 25 0 3 0).trans
    (qP03_0.trans ((show vP03_0 = vQ03_0 from rfl).trans
      (qQ03_0.symm.trans (Nodes.widePack_eq Q 23500 25 0 3 0).symm)))

private noncomputable def vP04_228 : Nat :=
  fastBlock! P 23500 8 0 4 228 5 0

private theorem qP04_228 : Nodes.pack (P.drop 228) 23500 8 0 4 0 = vP04_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP04_216 : Nat :=
  fastBlock! P 23500 8 0 4 216 12 vP04_228

private theorem pP04_216 :
    Nodes.pack ((P.drop 216).take 12) 23500 8 0 4 vP04_228 = vP04_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_216 : Nodes.pack (P.drop 216) 23500 8 0 4 0 = vP04_216 :=
  Nodes.suffix (start := 216) (count := 12) qP04_228 pP04_216

private noncomputable def vP04_204 : Nat :=
  fastBlock! P 23500 8 0 4 204 12 vP04_216

private theorem pP04_204 :
    Nodes.pack ((P.drop 204).take 12) 23500 8 0 4 vP04_216 = vP04_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_204 : Nodes.pack (P.drop 204) 23500 8 0 4 0 = vP04_204 :=
  Nodes.suffix (start := 204) (count := 12) qP04_216 pP04_204

private noncomputable def vP04_192 : Nat :=
  fastBlock! P 23500 8 0 4 192 12 vP04_204

private theorem pP04_192 :
    Nodes.pack ((P.drop 192).take 12) 23500 8 0 4 vP04_204 = vP04_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_192 : Nodes.pack (P.drop 192) 23500 8 0 4 0 = vP04_192 :=
  Nodes.suffix (start := 192) (count := 12) qP04_204 pP04_192

private noncomputable def vP04_180 : Nat :=
  fastBlock! P 23500 8 0 4 180 12 vP04_192

private theorem pP04_180 :
    Nodes.pack ((P.drop 180).take 12) 23500 8 0 4 vP04_192 = vP04_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_180 : Nodes.pack (P.drop 180) 23500 8 0 4 0 = vP04_180 :=
  Nodes.suffix (start := 180) (count := 12) qP04_192 pP04_180

private noncomputable def vP04_168 : Nat :=
  fastBlock! P 23500 8 0 4 168 12 vP04_180

private theorem pP04_168 :
    Nodes.pack ((P.drop 168).take 12) 23500 8 0 4 vP04_180 = vP04_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_168 : Nodes.pack (P.drop 168) 23500 8 0 4 0 = vP04_168 :=
  Nodes.suffix (start := 168) (count := 12) qP04_180 pP04_168

private noncomputable def vP04_156 : Nat :=
  fastBlock! P 23500 8 0 4 156 12 vP04_168

private theorem pP04_156 :
    Nodes.pack ((P.drop 156).take 12) 23500 8 0 4 vP04_168 = vP04_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_156 : Nodes.pack (P.drop 156) 23500 8 0 4 0 = vP04_156 :=
  Nodes.suffix (start := 156) (count := 12) qP04_168 pP04_156

private noncomputable def vP04_144 : Nat :=
  fastBlock! P 23500 8 0 4 144 12 vP04_156

private theorem pP04_144 :
    Nodes.pack ((P.drop 144).take 12) 23500 8 0 4 vP04_156 = vP04_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_144 : Nodes.pack (P.drop 144) 23500 8 0 4 0 = vP04_144 :=
  Nodes.suffix (start := 144) (count := 12) qP04_156 pP04_144

private noncomputable def vP04_132 : Nat :=
  fastBlock! P 23500 8 0 4 132 12 vP04_144

private theorem pP04_132 :
    Nodes.pack ((P.drop 132).take 12) 23500 8 0 4 vP04_144 = vP04_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_132 : Nodes.pack (P.drop 132) 23500 8 0 4 0 = vP04_132 :=
  Nodes.suffix (start := 132) (count := 12) qP04_144 pP04_132

private noncomputable def vP04_120 : Nat :=
  fastBlock! P 23500 8 0 4 120 12 vP04_132

private theorem pP04_120 :
    Nodes.pack ((P.drop 120).take 12) 23500 8 0 4 vP04_132 = vP04_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_120 : Nodes.pack (P.drop 120) 23500 8 0 4 0 = vP04_120 :=
  Nodes.suffix (start := 120) (count := 12) qP04_132 pP04_120

private noncomputable def vP04_108 : Nat :=
  fastBlock! P 23500 8 0 4 108 12 vP04_120

private theorem pP04_108 :
    Nodes.pack ((P.drop 108).take 12) 23500 8 0 4 vP04_120 = vP04_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_108 : Nodes.pack (P.drop 108) 23500 8 0 4 0 = vP04_108 :=
  Nodes.suffix (start := 108) (count := 12) qP04_120 pP04_108

private noncomputable def vP04_96 : Nat :=
  fastBlock! P 23500 8 0 4 96 12 vP04_108

private theorem pP04_96 :
    Nodes.pack ((P.drop 96).take 12) 23500 8 0 4 vP04_108 = vP04_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_96 : Nodes.pack (P.drop 96) 23500 8 0 4 0 = vP04_96 :=
  Nodes.suffix (start := 96) (count := 12) qP04_108 pP04_96

private noncomputable def vP04_84 : Nat :=
  fastBlock! P 23500 8 0 4 84 12 vP04_96

private theorem pP04_84 :
    Nodes.pack ((P.drop 84).take 12) 23500 8 0 4 vP04_96 = vP04_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_84 : Nodes.pack (P.drop 84) 23500 8 0 4 0 = vP04_84 :=
  Nodes.suffix (start := 84) (count := 12) qP04_96 pP04_84

private noncomputable def vP04_72 : Nat :=
  fastBlock! P 23500 8 0 4 72 12 vP04_84

private theorem pP04_72 :
    Nodes.pack ((P.drop 72).take 12) 23500 8 0 4 vP04_84 = vP04_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_72 : Nodes.pack (P.drop 72) 23500 8 0 4 0 = vP04_72 :=
  Nodes.suffix (start := 72) (count := 12) qP04_84 pP04_72

private noncomputable def vP04_60 : Nat :=
  fastBlock! P 23500 8 0 4 60 12 vP04_72

private theorem pP04_60 :
    Nodes.pack ((P.drop 60).take 12) 23500 8 0 4 vP04_72 = vP04_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_60 : Nodes.pack (P.drop 60) 23500 8 0 4 0 = vP04_60 :=
  Nodes.suffix (start := 60) (count := 12) qP04_72 pP04_60

private noncomputable def vP04_48 : Nat :=
  fastBlock! P 23500 8 0 4 48 12 vP04_60

private theorem pP04_48 :
    Nodes.pack ((P.drop 48).take 12) 23500 8 0 4 vP04_60 = vP04_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_48 : Nodes.pack (P.drop 48) 23500 8 0 4 0 = vP04_48 :=
  Nodes.suffix (start := 48) (count := 12) qP04_60 pP04_48

private noncomputable def vP04_36 : Nat :=
  fastBlock! P 23500 8 0 4 36 12 vP04_48

private theorem pP04_36 :
    Nodes.pack ((P.drop 36).take 12) 23500 8 0 4 vP04_48 = vP04_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_36 : Nodes.pack (P.drop 36) 23500 8 0 4 0 = vP04_36 :=
  Nodes.suffix (start := 36) (count := 12) qP04_48 pP04_36

private noncomputable def vP04_24 : Nat :=
  fastBlock! P 23500 8 0 4 24 12 vP04_36

private theorem pP04_24 :
    Nodes.pack ((P.drop 24).take 12) 23500 8 0 4 vP04_36 = vP04_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_24 : Nodes.pack (P.drop 24) 23500 8 0 4 0 = vP04_24 :=
  Nodes.suffix (start := 24) (count := 12) qP04_36 pP04_24

private noncomputable def vP04_12 : Nat :=
  fastBlock! P 23500 8 0 4 12 12 vP04_24

private theorem pP04_12 :
    Nodes.pack ((P.drop 12).take 12) 23500 8 0 4 vP04_24 = vP04_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_12 : Nodes.pack (P.drop 12) 23500 8 0 4 0 = vP04_12 :=
  Nodes.suffix (start := 12) (count := 12) qP04_24 pP04_12

private noncomputable def vP04_0 : Nat :=
  fastBlock! P 23500 8 0 4 0 12 vP04_12

private theorem pP04_0 :
    Nodes.pack (P.take 12) 23500 8 0 4 vP04_12 = vP04_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_0 : Nodes.pack P 23500 8 0 4 0 = vP04_0 :=
  Nodes.first (count := 12) qP04_12 pP04_0

private noncomputable def vQ04_228 : Nat :=
  fastBlock! Q 23500 8 0 4 228 5 0

private theorem qQ04_228 : Nodes.pack (Q.drop 228) 23500 8 0 4 0 = vQ04_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ04_216 : Nat :=
  fastBlock! Q 23500 8 0 4 216 12 vQ04_228

private theorem pQ04_216 :
    Nodes.pack ((Q.drop 216).take 12) 23500 8 0 4 vQ04_228 = vQ04_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_216 : Nodes.pack (Q.drop 216) 23500 8 0 4 0 = vQ04_216 :=
  Nodes.suffix (start := 216) (count := 12) qQ04_228 pQ04_216

private noncomputable def vQ04_204 : Nat :=
  fastBlock! Q 23500 8 0 4 204 12 vQ04_216

private theorem pQ04_204 :
    Nodes.pack ((Q.drop 204).take 12) 23500 8 0 4 vQ04_216 = vQ04_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_204 : Nodes.pack (Q.drop 204) 23500 8 0 4 0 = vQ04_204 :=
  Nodes.suffix (start := 204) (count := 12) qQ04_216 pQ04_204

private noncomputable def vQ04_192 : Nat :=
  fastBlock! Q 23500 8 0 4 192 12 vQ04_204

private theorem pQ04_192 :
    Nodes.pack ((Q.drop 192).take 12) 23500 8 0 4 vQ04_204 = vQ04_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_192 : Nodes.pack (Q.drop 192) 23500 8 0 4 0 = vQ04_192 :=
  Nodes.suffix (start := 192) (count := 12) qQ04_204 pQ04_192

private noncomputable def vQ04_180 : Nat :=
  fastBlock! Q 23500 8 0 4 180 12 vQ04_192

private theorem pQ04_180 :
    Nodes.pack ((Q.drop 180).take 12) 23500 8 0 4 vQ04_192 = vQ04_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_180 : Nodes.pack (Q.drop 180) 23500 8 0 4 0 = vQ04_180 :=
  Nodes.suffix (start := 180) (count := 12) qQ04_192 pQ04_180

private noncomputable def vQ04_168 : Nat :=
  fastBlock! Q 23500 8 0 4 168 12 vQ04_180

private theorem pQ04_168 :
    Nodes.pack ((Q.drop 168).take 12) 23500 8 0 4 vQ04_180 = vQ04_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_168 : Nodes.pack (Q.drop 168) 23500 8 0 4 0 = vQ04_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ04_180 pQ04_168

private noncomputable def vQ04_156 : Nat :=
  fastBlock! Q 23500 8 0 4 156 12 vQ04_168

private theorem pQ04_156 :
    Nodes.pack ((Q.drop 156).take 12) 23500 8 0 4 vQ04_168 = vQ04_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_156 : Nodes.pack (Q.drop 156) 23500 8 0 4 0 = vQ04_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ04_168 pQ04_156

private noncomputable def vQ04_144 : Nat :=
  fastBlock! Q 23500 8 0 4 144 12 vQ04_156

private theorem pQ04_144 :
    Nodes.pack ((Q.drop 144).take 12) 23500 8 0 4 vQ04_156 = vQ04_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_144 : Nodes.pack (Q.drop 144) 23500 8 0 4 0 = vQ04_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ04_156 pQ04_144

private noncomputable def vQ04_132 : Nat :=
  fastBlock! Q 23500 8 0 4 132 12 vQ04_144

private theorem pQ04_132 :
    Nodes.pack ((Q.drop 132).take 12) 23500 8 0 4 vQ04_144 = vQ04_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_132 : Nodes.pack (Q.drop 132) 23500 8 0 4 0 = vQ04_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ04_144 pQ04_132

private noncomputable def vQ04_120 : Nat :=
  fastBlock! Q 23500 8 0 4 120 12 vQ04_132

private theorem pQ04_120 :
    Nodes.pack ((Q.drop 120).take 12) 23500 8 0 4 vQ04_132 = vQ04_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_120 : Nodes.pack (Q.drop 120) 23500 8 0 4 0 = vQ04_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ04_132 pQ04_120

private noncomputable def vQ04_108 : Nat :=
  fastBlock! Q 23500 8 0 4 108 12 vQ04_120

private theorem pQ04_108 :
    Nodes.pack ((Q.drop 108).take 12) 23500 8 0 4 vQ04_120 = vQ04_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_108 : Nodes.pack (Q.drop 108) 23500 8 0 4 0 = vQ04_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ04_120 pQ04_108

private noncomputable def vQ04_96 : Nat :=
  fastBlock! Q 23500 8 0 4 96 12 vQ04_108

private theorem pQ04_96 :
    Nodes.pack ((Q.drop 96).take 12) 23500 8 0 4 vQ04_108 = vQ04_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_96 : Nodes.pack (Q.drop 96) 23500 8 0 4 0 = vQ04_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ04_108 pQ04_96

private noncomputable def vQ04_84 : Nat :=
  fastBlock! Q 23500 8 0 4 84 12 vQ04_96

private theorem pQ04_84 :
    Nodes.pack ((Q.drop 84).take 12) 23500 8 0 4 vQ04_96 = vQ04_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_84 : Nodes.pack (Q.drop 84) 23500 8 0 4 0 = vQ04_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ04_96 pQ04_84

private noncomputable def vQ04_72 : Nat :=
  fastBlock! Q 23500 8 0 4 72 12 vQ04_84

private theorem pQ04_72 :
    Nodes.pack ((Q.drop 72).take 12) 23500 8 0 4 vQ04_84 = vQ04_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_72 : Nodes.pack (Q.drop 72) 23500 8 0 4 0 = vQ04_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ04_84 pQ04_72

private noncomputable def vQ04_60 : Nat :=
  fastBlock! Q 23500 8 0 4 60 12 vQ04_72

private theorem pQ04_60 :
    Nodes.pack ((Q.drop 60).take 12) 23500 8 0 4 vQ04_72 = vQ04_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_60 : Nodes.pack (Q.drop 60) 23500 8 0 4 0 = vQ04_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ04_72 pQ04_60

private noncomputable def vQ04_48 : Nat :=
  fastBlock! Q 23500 8 0 4 48 12 vQ04_60

private theorem pQ04_48 :
    Nodes.pack ((Q.drop 48).take 12) 23500 8 0 4 vQ04_60 = vQ04_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_48 : Nodes.pack (Q.drop 48) 23500 8 0 4 0 = vQ04_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ04_60 pQ04_48

private noncomputable def vQ04_36 : Nat :=
  fastBlock! Q 23500 8 0 4 36 12 vQ04_48

private theorem pQ04_36 :
    Nodes.pack ((Q.drop 36).take 12) 23500 8 0 4 vQ04_48 = vQ04_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_36 : Nodes.pack (Q.drop 36) 23500 8 0 4 0 = vQ04_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ04_48 pQ04_36

private noncomputable def vQ04_24 : Nat :=
  fastBlock! Q 23500 8 0 4 24 12 vQ04_36

private theorem pQ04_24 :
    Nodes.pack ((Q.drop 24).take 12) 23500 8 0 4 vQ04_36 = vQ04_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_24 : Nodes.pack (Q.drop 24) 23500 8 0 4 0 = vQ04_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ04_36 pQ04_24

private noncomputable def vQ04_12 : Nat :=
  fastBlock! Q 23500 8 0 4 12 12 vQ04_24

private theorem pQ04_12 :
    Nodes.pack ((Q.drop 12).take 12) 23500 8 0 4 vQ04_24 = vQ04_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_12 : Nodes.pack (Q.drop 12) 23500 8 0 4 0 = vQ04_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ04_24 pQ04_12

private noncomputable def vQ04_0 : Nat :=
  fastBlock! Q 23500 8 0 4 0 12 vQ04_12

private theorem pQ04_0 :
    Nodes.pack (Q.take 12) 23500 8 0 4 vQ04_12 = vQ04_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_0 : Nodes.pack Q 23500 8 0 4 0 = vQ04_0 :=
  Nodes.first (count := 12) qQ04_12 pQ04_0

theorem verifyB04 : Nodes.widePack P 23500 8 0 4 0 = Nodes.widePack Q 23500 8 0 4 0 := by
  exact (Nodes.widePack_eq P 23500 8 0 4 0).trans
    (qP04_0.trans ((show vP04_0 = vQ04_0 from rfl).trans
      (qQ04_0.symm.trans (Nodes.widePack_eq Q 23500 8 0 4 0).symm)))

private noncomputable def vP05_232 : Nat :=
  fastBlock! P 23500 24 0 5 232 1 0

private theorem qP05_232 : Nodes.pack (P.drop 232) 23500 24 0 5 0 = vP05_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP05_224 : Nat :=
  fastBlock! P 23500 24 0 5 224 8 vP05_232

private theorem pP05_224 :
    Nodes.pack ((P.drop 224).take 8) 23500 24 0 5 vP05_232 = vP05_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_224 : Nodes.pack (P.drop 224) 23500 24 0 5 0 = vP05_224 :=
  Nodes.suffix (start := 224) (count := 8) qP05_232 pP05_224

private noncomputable def vP05_216 : Nat :=
  fastBlock! P 23500 24 0 5 216 8 vP05_224

private theorem pP05_216 :
    Nodes.pack ((P.drop 216).take 8) 23500 24 0 5 vP05_224 = vP05_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_216 : Nodes.pack (P.drop 216) 23500 24 0 5 0 = vP05_216 :=
  Nodes.suffix (start := 216) (count := 8) qP05_224 pP05_216

private noncomputable def vP05_208 : Nat :=
  fastBlock! P 23500 24 0 5 208 8 vP05_216

private theorem pP05_208 :
    Nodes.pack ((P.drop 208).take 8) 23500 24 0 5 vP05_216 = vP05_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_208 : Nodes.pack (P.drop 208) 23500 24 0 5 0 = vP05_208 :=
  Nodes.suffix (start := 208) (count := 8) qP05_216 pP05_208

private noncomputable def vP05_200 : Nat :=
  fastBlock! P 23500 24 0 5 200 8 vP05_208

private theorem pP05_200 :
    Nodes.pack ((P.drop 200).take 8) 23500 24 0 5 vP05_208 = vP05_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_200 : Nodes.pack (P.drop 200) 23500 24 0 5 0 = vP05_200 :=
  Nodes.suffix (start := 200) (count := 8) qP05_208 pP05_200

private noncomputable def vP05_192 : Nat :=
  fastBlock! P 23500 24 0 5 192 8 vP05_200

private theorem pP05_192 :
    Nodes.pack ((P.drop 192).take 8) 23500 24 0 5 vP05_200 = vP05_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_192 : Nodes.pack (P.drop 192) 23500 24 0 5 0 = vP05_192 :=
  Nodes.suffix (start := 192) (count := 8) qP05_200 pP05_192

private noncomputable def vP05_184 : Nat :=
  fastBlock! P 23500 24 0 5 184 8 vP05_192

private theorem pP05_184 :
    Nodes.pack ((P.drop 184).take 8) 23500 24 0 5 vP05_192 = vP05_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_184 : Nodes.pack (P.drop 184) 23500 24 0 5 0 = vP05_184 :=
  Nodes.suffix (start := 184) (count := 8) qP05_192 pP05_184

private noncomputable def vP05_176 : Nat :=
  fastBlock! P 23500 24 0 5 176 8 vP05_184

private theorem pP05_176 :
    Nodes.pack ((P.drop 176).take 8) 23500 24 0 5 vP05_184 = vP05_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_176 : Nodes.pack (P.drop 176) 23500 24 0 5 0 = vP05_176 :=
  Nodes.suffix (start := 176) (count := 8) qP05_184 pP05_176

private noncomputable def vP05_168 : Nat :=
  fastBlock! P 23500 24 0 5 168 8 vP05_176

private theorem pP05_168 :
    Nodes.pack ((P.drop 168).take 8) 23500 24 0 5 vP05_176 = vP05_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_168 : Nodes.pack (P.drop 168) 23500 24 0 5 0 = vP05_168 :=
  Nodes.suffix (start := 168) (count := 8) qP05_176 pP05_168

private noncomputable def vP05_160 : Nat :=
  fastBlock! P 23500 24 0 5 160 8 vP05_168

private theorem pP05_160 :
    Nodes.pack ((P.drop 160).take 8) 23500 24 0 5 vP05_168 = vP05_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_160 : Nodes.pack (P.drop 160) 23500 24 0 5 0 = vP05_160 :=
  Nodes.suffix (start := 160) (count := 8) qP05_168 pP05_160

private noncomputable def vP05_152 : Nat :=
  fastBlock! P 23500 24 0 5 152 8 vP05_160

private theorem pP05_152 :
    Nodes.pack ((P.drop 152).take 8) 23500 24 0 5 vP05_160 = vP05_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_152 : Nodes.pack (P.drop 152) 23500 24 0 5 0 = vP05_152 :=
  Nodes.suffix (start := 152) (count := 8) qP05_160 pP05_152

private noncomputable def vP05_144 : Nat :=
  fastBlock! P 23500 24 0 5 144 8 vP05_152

private theorem pP05_144 :
    Nodes.pack ((P.drop 144).take 8) 23500 24 0 5 vP05_152 = vP05_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_144 : Nodes.pack (P.drop 144) 23500 24 0 5 0 = vP05_144 :=
  Nodes.suffix (start := 144) (count := 8) qP05_152 pP05_144

private noncomputable def vP05_136 : Nat :=
  fastBlock! P 23500 24 0 5 136 8 vP05_144

private theorem pP05_136 :
    Nodes.pack ((P.drop 136).take 8) 23500 24 0 5 vP05_144 = vP05_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_136 : Nodes.pack (P.drop 136) 23500 24 0 5 0 = vP05_136 :=
  Nodes.suffix (start := 136) (count := 8) qP05_144 pP05_136

private noncomputable def vP05_128 : Nat :=
  fastBlock! P 23500 24 0 5 128 8 vP05_136

private theorem pP05_128 :
    Nodes.pack ((P.drop 128).take 8) 23500 24 0 5 vP05_136 = vP05_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_128 : Nodes.pack (P.drop 128) 23500 24 0 5 0 = vP05_128 :=
  Nodes.suffix (start := 128) (count := 8) qP05_136 pP05_128

private noncomputable def vP05_120 : Nat :=
  fastBlock! P 23500 24 0 5 120 8 vP05_128

private theorem pP05_120 :
    Nodes.pack ((P.drop 120).take 8) 23500 24 0 5 vP05_128 = vP05_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_120 : Nodes.pack (P.drop 120) 23500 24 0 5 0 = vP05_120 :=
  Nodes.suffix (start := 120) (count := 8) qP05_128 pP05_120

private noncomputable def vP05_112 : Nat :=
  fastBlock! P 23500 24 0 5 112 8 vP05_120

private theorem pP05_112 :
    Nodes.pack ((P.drop 112).take 8) 23500 24 0 5 vP05_120 = vP05_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_112 : Nodes.pack (P.drop 112) 23500 24 0 5 0 = vP05_112 :=
  Nodes.suffix (start := 112) (count := 8) qP05_120 pP05_112

private noncomputable def vP05_104 : Nat :=
  fastBlock! P 23500 24 0 5 104 8 vP05_112

private theorem pP05_104 :
    Nodes.pack ((P.drop 104).take 8) 23500 24 0 5 vP05_112 = vP05_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_104 : Nodes.pack (P.drop 104) 23500 24 0 5 0 = vP05_104 :=
  Nodes.suffix (start := 104) (count := 8) qP05_112 pP05_104

private noncomputable def vP05_96 : Nat :=
  fastBlock! P 23500 24 0 5 96 8 vP05_104

private theorem pP05_96 :
    Nodes.pack ((P.drop 96).take 8) 23500 24 0 5 vP05_104 = vP05_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_96 : Nodes.pack (P.drop 96) 23500 24 0 5 0 = vP05_96 :=
  Nodes.suffix (start := 96) (count := 8) qP05_104 pP05_96

private noncomputable def vP05_88 : Nat :=
  fastBlock! P 23500 24 0 5 88 8 vP05_96

private theorem pP05_88 :
    Nodes.pack ((P.drop 88).take 8) 23500 24 0 5 vP05_96 = vP05_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_88 : Nodes.pack (P.drop 88) 23500 24 0 5 0 = vP05_88 :=
  Nodes.suffix (start := 88) (count := 8) qP05_96 pP05_88

private noncomputable def vP05_80 : Nat :=
  fastBlock! P 23500 24 0 5 80 8 vP05_88

private theorem pP05_80 :
    Nodes.pack ((P.drop 80).take 8) 23500 24 0 5 vP05_88 = vP05_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_80 : Nodes.pack (P.drop 80) 23500 24 0 5 0 = vP05_80 :=
  Nodes.suffix (start := 80) (count := 8) qP05_88 pP05_80

private noncomputable def vP05_72 : Nat :=
  fastBlock! P 23500 24 0 5 72 8 vP05_80

private theorem pP05_72 :
    Nodes.pack ((P.drop 72).take 8) 23500 24 0 5 vP05_80 = vP05_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_72 : Nodes.pack (P.drop 72) 23500 24 0 5 0 = vP05_72 :=
  Nodes.suffix (start := 72) (count := 8) qP05_80 pP05_72

private noncomputable def vP05_64 : Nat :=
  fastBlock! P 23500 24 0 5 64 8 vP05_72

private theorem pP05_64 :
    Nodes.pack ((P.drop 64).take 8) 23500 24 0 5 vP05_72 = vP05_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_64 : Nodes.pack (P.drop 64) 23500 24 0 5 0 = vP05_64 :=
  Nodes.suffix (start := 64) (count := 8) qP05_72 pP05_64

private noncomputable def vP05_56 : Nat :=
  fastBlock! P 23500 24 0 5 56 8 vP05_64

private theorem pP05_56 :
    Nodes.pack ((P.drop 56).take 8) 23500 24 0 5 vP05_64 = vP05_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_56 : Nodes.pack (P.drop 56) 23500 24 0 5 0 = vP05_56 :=
  Nodes.suffix (start := 56) (count := 8) qP05_64 pP05_56

private noncomputable def vP05_48 : Nat :=
  fastBlock! P 23500 24 0 5 48 8 vP05_56

private theorem pP05_48 :
    Nodes.pack ((P.drop 48).take 8) 23500 24 0 5 vP05_56 = vP05_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_48 : Nodes.pack (P.drop 48) 23500 24 0 5 0 = vP05_48 :=
  Nodes.suffix (start := 48) (count := 8) qP05_56 pP05_48

private noncomputable def vP05_40 : Nat :=
  fastBlock! P 23500 24 0 5 40 8 vP05_48

private theorem pP05_40 :
    Nodes.pack ((P.drop 40).take 8) 23500 24 0 5 vP05_48 = vP05_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_40 : Nodes.pack (P.drop 40) 23500 24 0 5 0 = vP05_40 :=
  Nodes.suffix (start := 40) (count := 8) qP05_48 pP05_40

private noncomputable def vP05_32 : Nat :=
  fastBlock! P 23500 24 0 5 32 8 vP05_40

private theorem pP05_32 :
    Nodes.pack ((P.drop 32).take 8) 23500 24 0 5 vP05_40 = vP05_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_32 : Nodes.pack (P.drop 32) 23500 24 0 5 0 = vP05_32 :=
  Nodes.suffix (start := 32) (count := 8) qP05_40 pP05_32

private noncomputable def vP05_24 : Nat :=
  fastBlock! P 23500 24 0 5 24 8 vP05_32

private theorem pP05_24 :
    Nodes.pack ((P.drop 24).take 8) 23500 24 0 5 vP05_32 = vP05_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_24 : Nodes.pack (P.drop 24) 23500 24 0 5 0 = vP05_24 :=
  Nodes.suffix (start := 24) (count := 8) qP05_32 pP05_24

private noncomputable def vP05_16 : Nat :=
  fastBlock! P 23500 24 0 5 16 8 vP05_24

private theorem pP05_16 :
    Nodes.pack ((P.drop 16).take 8) 23500 24 0 5 vP05_24 = vP05_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_16 : Nodes.pack (P.drop 16) 23500 24 0 5 0 = vP05_16 :=
  Nodes.suffix (start := 16) (count := 8) qP05_24 pP05_16

private noncomputable def vP05_8 : Nat :=
  fastBlock! P 23500 24 0 5 8 8 vP05_16

private theorem pP05_8 :
    Nodes.pack ((P.drop 8).take 8) 23500 24 0 5 vP05_16 = vP05_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_8 : Nodes.pack (P.drop 8) 23500 24 0 5 0 = vP05_8 :=
  Nodes.suffix (start := 8) (count := 8) qP05_16 pP05_8

private noncomputable def vP05_0 : Nat :=
  fastBlock! P 23500 24 0 5 0 8 vP05_8

private theorem pP05_0 :
    Nodes.pack (P.take 8) 23500 24 0 5 vP05_8 = vP05_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_0 : Nodes.pack P 23500 24 0 5 0 = vP05_0 :=
  Nodes.first (count := 8) qP05_8 pP05_0

private noncomputable def vQ05_232 : Nat :=
  fastBlock! Q 23500 24 0 5 232 1 0

private theorem qQ05_232 : Nodes.pack (Q.drop 232) 23500 24 0 5 0 = vQ05_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ05_224 : Nat :=
  fastBlock! Q 23500 24 0 5 224 8 vQ05_232

private theorem pQ05_224 :
    Nodes.pack ((Q.drop 224).take 8) 23500 24 0 5 vQ05_232 = vQ05_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_224 : Nodes.pack (Q.drop 224) 23500 24 0 5 0 = vQ05_224 :=
  Nodes.suffix (start := 224) (count := 8) qQ05_232 pQ05_224

private noncomputable def vQ05_216 : Nat :=
  fastBlock! Q 23500 24 0 5 216 8 vQ05_224

private theorem pQ05_216 :
    Nodes.pack ((Q.drop 216).take 8) 23500 24 0 5 vQ05_224 = vQ05_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_216 : Nodes.pack (Q.drop 216) 23500 24 0 5 0 = vQ05_216 :=
  Nodes.suffix (start := 216) (count := 8) qQ05_224 pQ05_216

private noncomputable def vQ05_208 : Nat :=
  fastBlock! Q 23500 24 0 5 208 8 vQ05_216

private theorem pQ05_208 :
    Nodes.pack ((Q.drop 208).take 8) 23500 24 0 5 vQ05_216 = vQ05_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_208 : Nodes.pack (Q.drop 208) 23500 24 0 5 0 = vQ05_208 :=
  Nodes.suffix (start := 208) (count := 8) qQ05_216 pQ05_208

private noncomputable def vQ05_200 : Nat :=
  fastBlock! Q 23500 24 0 5 200 8 vQ05_208

private theorem pQ05_200 :
    Nodes.pack ((Q.drop 200).take 8) 23500 24 0 5 vQ05_208 = vQ05_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_200 : Nodes.pack (Q.drop 200) 23500 24 0 5 0 = vQ05_200 :=
  Nodes.suffix (start := 200) (count := 8) qQ05_208 pQ05_200

private noncomputable def vQ05_192 : Nat :=
  fastBlock! Q 23500 24 0 5 192 8 vQ05_200

private theorem pQ05_192 :
    Nodes.pack ((Q.drop 192).take 8) 23500 24 0 5 vQ05_200 = vQ05_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_192 : Nodes.pack (Q.drop 192) 23500 24 0 5 0 = vQ05_192 :=
  Nodes.suffix (start := 192) (count := 8) qQ05_200 pQ05_192

private noncomputable def vQ05_184 : Nat :=
  fastBlock! Q 23500 24 0 5 184 8 vQ05_192

private theorem pQ05_184 :
    Nodes.pack ((Q.drop 184).take 8) 23500 24 0 5 vQ05_192 = vQ05_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_184 : Nodes.pack (Q.drop 184) 23500 24 0 5 0 = vQ05_184 :=
  Nodes.suffix (start := 184) (count := 8) qQ05_192 pQ05_184

private noncomputable def vQ05_176 : Nat :=
  fastBlock! Q 23500 24 0 5 176 8 vQ05_184

private theorem pQ05_176 :
    Nodes.pack ((Q.drop 176).take 8) 23500 24 0 5 vQ05_184 = vQ05_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_176 : Nodes.pack (Q.drop 176) 23500 24 0 5 0 = vQ05_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ05_184 pQ05_176

private noncomputable def vQ05_168 : Nat :=
  fastBlock! Q 23500 24 0 5 168 8 vQ05_176

private theorem pQ05_168 :
    Nodes.pack ((Q.drop 168).take 8) 23500 24 0 5 vQ05_176 = vQ05_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_168 : Nodes.pack (Q.drop 168) 23500 24 0 5 0 = vQ05_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ05_176 pQ05_168

private noncomputable def vQ05_160 : Nat :=
  fastBlock! Q 23500 24 0 5 160 8 vQ05_168

private theorem pQ05_160 :
    Nodes.pack ((Q.drop 160).take 8) 23500 24 0 5 vQ05_168 = vQ05_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_160 : Nodes.pack (Q.drop 160) 23500 24 0 5 0 = vQ05_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ05_168 pQ05_160

private noncomputable def vQ05_152 : Nat :=
  fastBlock! Q 23500 24 0 5 152 8 vQ05_160

private theorem pQ05_152 :
    Nodes.pack ((Q.drop 152).take 8) 23500 24 0 5 vQ05_160 = vQ05_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_152 : Nodes.pack (Q.drop 152) 23500 24 0 5 0 = vQ05_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ05_160 pQ05_152

private noncomputable def vQ05_144 : Nat :=
  fastBlock! Q 23500 24 0 5 144 8 vQ05_152

private theorem pQ05_144 :
    Nodes.pack ((Q.drop 144).take 8) 23500 24 0 5 vQ05_152 = vQ05_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_144 : Nodes.pack (Q.drop 144) 23500 24 0 5 0 = vQ05_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ05_152 pQ05_144

private noncomputable def vQ05_136 : Nat :=
  fastBlock! Q 23500 24 0 5 136 8 vQ05_144

private theorem pQ05_136 :
    Nodes.pack ((Q.drop 136).take 8) 23500 24 0 5 vQ05_144 = vQ05_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_136 : Nodes.pack (Q.drop 136) 23500 24 0 5 0 = vQ05_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ05_144 pQ05_136

private noncomputable def vQ05_128 : Nat :=
  fastBlock! Q 23500 24 0 5 128 8 vQ05_136

private theorem pQ05_128 :
    Nodes.pack ((Q.drop 128).take 8) 23500 24 0 5 vQ05_136 = vQ05_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_128 : Nodes.pack (Q.drop 128) 23500 24 0 5 0 = vQ05_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ05_136 pQ05_128

private noncomputable def vQ05_120 : Nat :=
  fastBlock! Q 23500 24 0 5 120 8 vQ05_128

private theorem pQ05_120 :
    Nodes.pack ((Q.drop 120).take 8) 23500 24 0 5 vQ05_128 = vQ05_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_120 : Nodes.pack (Q.drop 120) 23500 24 0 5 0 = vQ05_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ05_128 pQ05_120

private noncomputable def vQ05_112 : Nat :=
  fastBlock! Q 23500 24 0 5 112 8 vQ05_120

private theorem pQ05_112 :
    Nodes.pack ((Q.drop 112).take 8) 23500 24 0 5 vQ05_120 = vQ05_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_112 : Nodes.pack (Q.drop 112) 23500 24 0 5 0 = vQ05_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ05_120 pQ05_112

private noncomputable def vQ05_104 : Nat :=
  fastBlock! Q 23500 24 0 5 104 8 vQ05_112

private theorem pQ05_104 :
    Nodes.pack ((Q.drop 104).take 8) 23500 24 0 5 vQ05_112 = vQ05_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_104 : Nodes.pack (Q.drop 104) 23500 24 0 5 0 = vQ05_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ05_112 pQ05_104

private noncomputable def vQ05_96 : Nat :=
  fastBlock! Q 23500 24 0 5 96 8 vQ05_104

private theorem pQ05_96 :
    Nodes.pack ((Q.drop 96).take 8) 23500 24 0 5 vQ05_104 = vQ05_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_96 : Nodes.pack (Q.drop 96) 23500 24 0 5 0 = vQ05_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ05_104 pQ05_96

private noncomputable def vQ05_88 : Nat :=
  fastBlock! Q 23500 24 0 5 88 8 vQ05_96

private theorem pQ05_88 :
    Nodes.pack ((Q.drop 88).take 8) 23500 24 0 5 vQ05_96 = vQ05_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_88 : Nodes.pack (Q.drop 88) 23500 24 0 5 0 = vQ05_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ05_96 pQ05_88

private noncomputable def vQ05_80 : Nat :=
  fastBlock! Q 23500 24 0 5 80 8 vQ05_88

private theorem pQ05_80 :
    Nodes.pack ((Q.drop 80).take 8) 23500 24 0 5 vQ05_88 = vQ05_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_80 : Nodes.pack (Q.drop 80) 23500 24 0 5 0 = vQ05_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ05_88 pQ05_80

private noncomputable def vQ05_72 : Nat :=
  fastBlock! Q 23500 24 0 5 72 8 vQ05_80

private theorem pQ05_72 :
    Nodes.pack ((Q.drop 72).take 8) 23500 24 0 5 vQ05_80 = vQ05_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_72 : Nodes.pack (Q.drop 72) 23500 24 0 5 0 = vQ05_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ05_80 pQ05_72

private noncomputable def vQ05_64 : Nat :=
  fastBlock! Q 23500 24 0 5 64 8 vQ05_72

private theorem pQ05_64 :
    Nodes.pack ((Q.drop 64).take 8) 23500 24 0 5 vQ05_72 = vQ05_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_64 : Nodes.pack (Q.drop 64) 23500 24 0 5 0 = vQ05_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ05_72 pQ05_64

private noncomputable def vQ05_56 : Nat :=
  fastBlock! Q 23500 24 0 5 56 8 vQ05_64

private theorem pQ05_56 :
    Nodes.pack ((Q.drop 56).take 8) 23500 24 0 5 vQ05_64 = vQ05_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_56 : Nodes.pack (Q.drop 56) 23500 24 0 5 0 = vQ05_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ05_64 pQ05_56

private noncomputable def vQ05_48 : Nat :=
  fastBlock! Q 23500 24 0 5 48 8 vQ05_56

private theorem pQ05_48 :
    Nodes.pack ((Q.drop 48).take 8) 23500 24 0 5 vQ05_56 = vQ05_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_48 : Nodes.pack (Q.drop 48) 23500 24 0 5 0 = vQ05_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ05_56 pQ05_48

private noncomputable def vQ05_40 : Nat :=
  fastBlock! Q 23500 24 0 5 40 8 vQ05_48

private theorem pQ05_40 :
    Nodes.pack ((Q.drop 40).take 8) 23500 24 0 5 vQ05_48 = vQ05_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_40 : Nodes.pack (Q.drop 40) 23500 24 0 5 0 = vQ05_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ05_48 pQ05_40

private noncomputable def vQ05_32 : Nat :=
  fastBlock! Q 23500 24 0 5 32 8 vQ05_40

private theorem pQ05_32 :
    Nodes.pack ((Q.drop 32).take 8) 23500 24 0 5 vQ05_40 = vQ05_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_32 : Nodes.pack (Q.drop 32) 23500 24 0 5 0 = vQ05_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ05_40 pQ05_32

private noncomputable def vQ05_24 : Nat :=
  fastBlock! Q 23500 24 0 5 24 8 vQ05_32

private theorem pQ05_24 :
    Nodes.pack ((Q.drop 24).take 8) 23500 24 0 5 vQ05_32 = vQ05_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_24 : Nodes.pack (Q.drop 24) 23500 24 0 5 0 = vQ05_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ05_32 pQ05_24

private noncomputable def vQ05_16 : Nat :=
  fastBlock! Q 23500 24 0 5 16 8 vQ05_24

private theorem pQ05_16 :
    Nodes.pack ((Q.drop 16).take 8) 23500 24 0 5 vQ05_24 = vQ05_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_16 : Nodes.pack (Q.drop 16) 23500 24 0 5 0 = vQ05_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ05_24 pQ05_16

private noncomputable def vQ05_8 : Nat :=
  fastBlock! Q 23500 24 0 5 8 8 vQ05_16

private theorem pQ05_8 :
    Nodes.pack ((Q.drop 8).take 8) 23500 24 0 5 vQ05_16 = vQ05_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_8 : Nodes.pack (Q.drop 8) 23500 24 0 5 0 = vQ05_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ05_16 pQ05_8

private noncomputable def vQ05_0 : Nat :=
  fastBlock! Q 23500 24 0 5 0 8 vQ05_8

private theorem pQ05_0 :
    Nodes.pack (Q.take 8) 23500 24 0 5 vQ05_8 = vQ05_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_0 : Nodes.pack Q 23500 24 0 5 0 = vQ05_0 :=
  Nodes.first (count := 8) qQ05_8 pQ05_0

theorem verifyB05 : Nodes.widePack P 23500 24 0 5 0 = Nodes.widePack Q 23500 24 0 5 0 := by
  exact (Nodes.widePack_eq P 23500 24 0 5 0).trans
    (qP05_0.trans ((show vP05_0 = vQ05_0 from rfl).trans
      (qQ05_0.symm.trans (Nodes.widePack_eq Q 23500 24 0 5 0).symm)))

private noncomputable def vP06_228 : Nat :=
  fastBlock! P 23500 13 0 6 228 5 0

private theorem qP06_228 : Nodes.pack (P.drop 228) 23500 13 0 6 0 = vP06_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP06_216 : Nat :=
  fastBlock! P 23500 13 0 6 216 12 vP06_228

private theorem pP06_216 :
    Nodes.pack ((P.drop 216).take 12) 23500 13 0 6 vP06_228 = vP06_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_216 : Nodes.pack (P.drop 216) 23500 13 0 6 0 = vP06_216 :=
  Nodes.suffix (start := 216) (count := 12) qP06_228 pP06_216

private noncomputable def vP06_204 : Nat :=
  fastBlock! P 23500 13 0 6 204 12 vP06_216

private theorem pP06_204 :
    Nodes.pack ((P.drop 204).take 12) 23500 13 0 6 vP06_216 = vP06_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_204 : Nodes.pack (P.drop 204) 23500 13 0 6 0 = vP06_204 :=
  Nodes.suffix (start := 204) (count := 12) qP06_216 pP06_204

private noncomputable def vP06_192 : Nat :=
  fastBlock! P 23500 13 0 6 192 12 vP06_204

private theorem pP06_192 :
    Nodes.pack ((P.drop 192).take 12) 23500 13 0 6 vP06_204 = vP06_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_192 : Nodes.pack (P.drop 192) 23500 13 0 6 0 = vP06_192 :=
  Nodes.suffix (start := 192) (count := 12) qP06_204 pP06_192

private noncomputable def vP06_180 : Nat :=
  fastBlock! P 23500 13 0 6 180 12 vP06_192

private theorem pP06_180 :
    Nodes.pack ((P.drop 180).take 12) 23500 13 0 6 vP06_192 = vP06_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_180 : Nodes.pack (P.drop 180) 23500 13 0 6 0 = vP06_180 :=
  Nodes.suffix (start := 180) (count := 12) qP06_192 pP06_180

private noncomputable def vP06_168 : Nat :=
  fastBlock! P 23500 13 0 6 168 12 vP06_180

private theorem pP06_168 :
    Nodes.pack ((P.drop 168).take 12) 23500 13 0 6 vP06_180 = vP06_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_168 : Nodes.pack (P.drop 168) 23500 13 0 6 0 = vP06_168 :=
  Nodes.suffix (start := 168) (count := 12) qP06_180 pP06_168

private noncomputable def vP06_156 : Nat :=
  fastBlock! P 23500 13 0 6 156 12 vP06_168

private theorem pP06_156 :
    Nodes.pack ((P.drop 156).take 12) 23500 13 0 6 vP06_168 = vP06_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_156 : Nodes.pack (P.drop 156) 23500 13 0 6 0 = vP06_156 :=
  Nodes.suffix (start := 156) (count := 12) qP06_168 pP06_156

private noncomputable def vP06_144 : Nat :=
  fastBlock! P 23500 13 0 6 144 12 vP06_156

private theorem pP06_144 :
    Nodes.pack ((P.drop 144).take 12) 23500 13 0 6 vP06_156 = vP06_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_144 : Nodes.pack (P.drop 144) 23500 13 0 6 0 = vP06_144 :=
  Nodes.suffix (start := 144) (count := 12) qP06_156 pP06_144

private noncomputable def vP06_132 : Nat :=
  fastBlock! P 23500 13 0 6 132 12 vP06_144

private theorem pP06_132 :
    Nodes.pack ((P.drop 132).take 12) 23500 13 0 6 vP06_144 = vP06_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_132 : Nodes.pack (P.drop 132) 23500 13 0 6 0 = vP06_132 :=
  Nodes.suffix (start := 132) (count := 12) qP06_144 pP06_132

private noncomputable def vP06_120 : Nat :=
  fastBlock! P 23500 13 0 6 120 12 vP06_132

private theorem pP06_120 :
    Nodes.pack ((P.drop 120).take 12) 23500 13 0 6 vP06_132 = vP06_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_120 : Nodes.pack (P.drop 120) 23500 13 0 6 0 = vP06_120 :=
  Nodes.suffix (start := 120) (count := 12) qP06_132 pP06_120

private noncomputable def vP06_108 : Nat :=
  fastBlock! P 23500 13 0 6 108 12 vP06_120

private theorem pP06_108 :
    Nodes.pack ((P.drop 108).take 12) 23500 13 0 6 vP06_120 = vP06_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_108 : Nodes.pack (P.drop 108) 23500 13 0 6 0 = vP06_108 :=
  Nodes.suffix (start := 108) (count := 12) qP06_120 pP06_108

private noncomputable def vP06_96 : Nat :=
  fastBlock! P 23500 13 0 6 96 12 vP06_108

private theorem pP06_96 :
    Nodes.pack ((P.drop 96).take 12) 23500 13 0 6 vP06_108 = vP06_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_96 : Nodes.pack (P.drop 96) 23500 13 0 6 0 = vP06_96 :=
  Nodes.suffix (start := 96) (count := 12) qP06_108 pP06_96

private noncomputable def vP06_84 : Nat :=
  fastBlock! P 23500 13 0 6 84 12 vP06_96

private theorem pP06_84 :
    Nodes.pack ((P.drop 84).take 12) 23500 13 0 6 vP06_96 = vP06_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_84 : Nodes.pack (P.drop 84) 23500 13 0 6 0 = vP06_84 :=
  Nodes.suffix (start := 84) (count := 12) qP06_96 pP06_84

private noncomputable def vP06_72 : Nat :=
  fastBlock! P 23500 13 0 6 72 12 vP06_84

private theorem pP06_72 :
    Nodes.pack ((P.drop 72).take 12) 23500 13 0 6 vP06_84 = vP06_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_72 : Nodes.pack (P.drop 72) 23500 13 0 6 0 = vP06_72 :=
  Nodes.suffix (start := 72) (count := 12) qP06_84 pP06_72

private noncomputable def vP06_60 : Nat :=
  fastBlock! P 23500 13 0 6 60 12 vP06_72

private theorem pP06_60 :
    Nodes.pack ((P.drop 60).take 12) 23500 13 0 6 vP06_72 = vP06_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_60 : Nodes.pack (P.drop 60) 23500 13 0 6 0 = vP06_60 :=
  Nodes.suffix (start := 60) (count := 12) qP06_72 pP06_60

private noncomputable def vP06_48 : Nat :=
  fastBlock! P 23500 13 0 6 48 12 vP06_60

private theorem pP06_48 :
    Nodes.pack ((P.drop 48).take 12) 23500 13 0 6 vP06_60 = vP06_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_48 : Nodes.pack (P.drop 48) 23500 13 0 6 0 = vP06_48 :=
  Nodes.suffix (start := 48) (count := 12) qP06_60 pP06_48

private noncomputable def vP06_36 : Nat :=
  fastBlock! P 23500 13 0 6 36 12 vP06_48

private theorem pP06_36 :
    Nodes.pack ((P.drop 36).take 12) 23500 13 0 6 vP06_48 = vP06_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_36 : Nodes.pack (P.drop 36) 23500 13 0 6 0 = vP06_36 :=
  Nodes.suffix (start := 36) (count := 12) qP06_48 pP06_36

private noncomputable def vP06_24 : Nat :=
  fastBlock! P 23500 13 0 6 24 12 vP06_36

private theorem pP06_24 :
    Nodes.pack ((P.drop 24).take 12) 23500 13 0 6 vP06_36 = vP06_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_24 : Nodes.pack (P.drop 24) 23500 13 0 6 0 = vP06_24 :=
  Nodes.suffix (start := 24) (count := 12) qP06_36 pP06_24

private noncomputable def vP06_12 : Nat :=
  fastBlock! P 23500 13 0 6 12 12 vP06_24

private theorem pP06_12 :
    Nodes.pack ((P.drop 12).take 12) 23500 13 0 6 vP06_24 = vP06_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_12 : Nodes.pack (P.drop 12) 23500 13 0 6 0 = vP06_12 :=
  Nodes.suffix (start := 12) (count := 12) qP06_24 pP06_12

private noncomputable def vP06_0 : Nat :=
  fastBlock! P 23500 13 0 6 0 12 vP06_12

private theorem pP06_0 :
    Nodes.pack (P.take 12) 23500 13 0 6 vP06_12 = vP06_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP06_0 : Nodes.pack P 23500 13 0 6 0 = vP06_0 :=
  Nodes.first (count := 12) qP06_12 pP06_0

private noncomputable def vQ06_228 : Nat :=
  fastBlock! Q 23500 13 0 6 228 5 0

private theorem qQ06_228 : Nodes.pack (Q.drop 228) 23500 13 0 6 0 = vQ06_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ06_216 : Nat :=
  fastBlock! Q 23500 13 0 6 216 12 vQ06_228

private theorem pQ06_216 :
    Nodes.pack ((Q.drop 216).take 12) 23500 13 0 6 vQ06_228 = vQ06_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_216 : Nodes.pack (Q.drop 216) 23500 13 0 6 0 = vQ06_216 :=
  Nodes.suffix (start := 216) (count := 12) qQ06_228 pQ06_216

private noncomputable def vQ06_204 : Nat :=
  fastBlock! Q 23500 13 0 6 204 12 vQ06_216

private theorem pQ06_204 :
    Nodes.pack ((Q.drop 204).take 12) 23500 13 0 6 vQ06_216 = vQ06_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_204 : Nodes.pack (Q.drop 204) 23500 13 0 6 0 = vQ06_204 :=
  Nodes.suffix (start := 204) (count := 12) qQ06_216 pQ06_204

private noncomputable def vQ06_192 : Nat :=
  fastBlock! Q 23500 13 0 6 192 12 vQ06_204

private theorem pQ06_192 :
    Nodes.pack ((Q.drop 192).take 12) 23500 13 0 6 vQ06_204 = vQ06_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_192 : Nodes.pack (Q.drop 192) 23500 13 0 6 0 = vQ06_192 :=
  Nodes.suffix (start := 192) (count := 12) qQ06_204 pQ06_192

private noncomputable def vQ06_180 : Nat :=
  fastBlock! Q 23500 13 0 6 180 12 vQ06_192

private theorem pQ06_180 :
    Nodes.pack ((Q.drop 180).take 12) 23500 13 0 6 vQ06_192 = vQ06_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_180 : Nodes.pack (Q.drop 180) 23500 13 0 6 0 = vQ06_180 :=
  Nodes.suffix (start := 180) (count := 12) qQ06_192 pQ06_180

private noncomputable def vQ06_168 : Nat :=
  fastBlock! Q 23500 13 0 6 168 12 vQ06_180

private theorem pQ06_168 :
    Nodes.pack ((Q.drop 168).take 12) 23500 13 0 6 vQ06_180 = vQ06_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_168 : Nodes.pack (Q.drop 168) 23500 13 0 6 0 = vQ06_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ06_180 pQ06_168

private noncomputable def vQ06_156 : Nat :=
  fastBlock! Q 23500 13 0 6 156 12 vQ06_168

private theorem pQ06_156 :
    Nodes.pack ((Q.drop 156).take 12) 23500 13 0 6 vQ06_168 = vQ06_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_156 : Nodes.pack (Q.drop 156) 23500 13 0 6 0 = vQ06_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ06_168 pQ06_156

private noncomputable def vQ06_144 : Nat :=
  fastBlock! Q 23500 13 0 6 144 12 vQ06_156

private theorem pQ06_144 :
    Nodes.pack ((Q.drop 144).take 12) 23500 13 0 6 vQ06_156 = vQ06_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_144 : Nodes.pack (Q.drop 144) 23500 13 0 6 0 = vQ06_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ06_156 pQ06_144

private noncomputable def vQ06_132 : Nat :=
  fastBlock! Q 23500 13 0 6 132 12 vQ06_144

private theorem pQ06_132 :
    Nodes.pack ((Q.drop 132).take 12) 23500 13 0 6 vQ06_144 = vQ06_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_132 : Nodes.pack (Q.drop 132) 23500 13 0 6 0 = vQ06_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ06_144 pQ06_132

private noncomputable def vQ06_120 : Nat :=
  fastBlock! Q 23500 13 0 6 120 12 vQ06_132

private theorem pQ06_120 :
    Nodes.pack ((Q.drop 120).take 12) 23500 13 0 6 vQ06_132 = vQ06_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_120 : Nodes.pack (Q.drop 120) 23500 13 0 6 0 = vQ06_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ06_132 pQ06_120

private noncomputable def vQ06_108 : Nat :=
  fastBlock! Q 23500 13 0 6 108 12 vQ06_120

private theorem pQ06_108 :
    Nodes.pack ((Q.drop 108).take 12) 23500 13 0 6 vQ06_120 = vQ06_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_108 : Nodes.pack (Q.drop 108) 23500 13 0 6 0 = vQ06_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ06_120 pQ06_108

private noncomputable def vQ06_96 : Nat :=
  fastBlock! Q 23500 13 0 6 96 12 vQ06_108

private theorem pQ06_96 :
    Nodes.pack ((Q.drop 96).take 12) 23500 13 0 6 vQ06_108 = vQ06_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_96 : Nodes.pack (Q.drop 96) 23500 13 0 6 0 = vQ06_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ06_108 pQ06_96

private noncomputable def vQ06_84 : Nat :=
  fastBlock! Q 23500 13 0 6 84 12 vQ06_96

private theorem pQ06_84 :
    Nodes.pack ((Q.drop 84).take 12) 23500 13 0 6 vQ06_96 = vQ06_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_84 : Nodes.pack (Q.drop 84) 23500 13 0 6 0 = vQ06_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ06_96 pQ06_84

private noncomputable def vQ06_72 : Nat :=
  fastBlock! Q 23500 13 0 6 72 12 vQ06_84

private theorem pQ06_72 :
    Nodes.pack ((Q.drop 72).take 12) 23500 13 0 6 vQ06_84 = vQ06_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_72 : Nodes.pack (Q.drop 72) 23500 13 0 6 0 = vQ06_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ06_84 pQ06_72

private noncomputable def vQ06_60 : Nat :=
  fastBlock! Q 23500 13 0 6 60 12 vQ06_72

private theorem pQ06_60 :
    Nodes.pack ((Q.drop 60).take 12) 23500 13 0 6 vQ06_72 = vQ06_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_60 : Nodes.pack (Q.drop 60) 23500 13 0 6 0 = vQ06_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ06_72 pQ06_60

private noncomputable def vQ06_48 : Nat :=
  fastBlock! Q 23500 13 0 6 48 12 vQ06_60

private theorem pQ06_48 :
    Nodes.pack ((Q.drop 48).take 12) 23500 13 0 6 vQ06_60 = vQ06_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_48 : Nodes.pack (Q.drop 48) 23500 13 0 6 0 = vQ06_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ06_60 pQ06_48

private noncomputable def vQ06_36 : Nat :=
  fastBlock! Q 23500 13 0 6 36 12 vQ06_48

private theorem pQ06_36 :
    Nodes.pack ((Q.drop 36).take 12) 23500 13 0 6 vQ06_48 = vQ06_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_36 : Nodes.pack (Q.drop 36) 23500 13 0 6 0 = vQ06_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ06_48 pQ06_36

private noncomputable def vQ06_24 : Nat :=
  fastBlock! Q 23500 13 0 6 24 12 vQ06_36

private theorem pQ06_24 :
    Nodes.pack ((Q.drop 24).take 12) 23500 13 0 6 vQ06_36 = vQ06_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_24 : Nodes.pack (Q.drop 24) 23500 13 0 6 0 = vQ06_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ06_36 pQ06_24

private noncomputable def vQ06_12 : Nat :=
  fastBlock! Q 23500 13 0 6 12 12 vQ06_24

private theorem pQ06_12 :
    Nodes.pack ((Q.drop 12).take 12) 23500 13 0 6 vQ06_24 = vQ06_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_12 : Nodes.pack (Q.drop 12) 23500 13 0 6 0 = vQ06_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ06_24 pQ06_12

private noncomputable def vQ06_0 : Nat :=
  fastBlock! Q 23500 13 0 6 0 12 vQ06_12

private theorem pQ06_0 :
    Nodes.pack (Q.take 12) 23500 13 0 6 vQ06_12 = vQ06_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ06_0 : Nodes.pack Q 23500 13 0 6 0 = vQ06_0 :=
  Nodes.first (count := 12) qQ06_12 pQ06_0

theorem verifyB06 : Nodes.widePack P 23500 13 0 6 0 = Nodes.widePack Q 23500 13 0 6 0 := by
  exact (Nodes.widePack_eq P 23500 13 0 6 0).trans
    (qP06_0.trans ((show vP06_0 = vQ06_0 from rfl).trans
      (qQ06_0.symm.trans (Nodes.widePack_eq Q 23500 13 0 6 0).symm)))

private noncomputable def vP07_228 : Nat :=
  fastBlock! P 23500 5 0 7 228 5 0

private theorem qP07_228 : Nodes.pack (P.drop 228) 23500 5 0 7 0 = vP07_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP07_216 : Nat :=
  fastBlock! P 23500 5 0 7 216 12 vP07_228

private theorem pP07_216 :
    Nodes.pack ((P.drop 216).take 12) 23500 5 0 7 vP07_228 = vP07_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_216 : Nodes.pack (P.drop 216) 23500 5 0 7 0 = vP07_216 :=
  Nodes.suffix (start := 216) (count := 12) qP07_228 pP07_216

private noncomputable def vP07_204 : Nat :=
  fastBlock! P 23500 5 0 7 204 12 vP07_216

private theorem pP07_204 :
    Nodes.pack ((P.drop 204).take 12) 23500 5 0 7 vP07_216 = vP07_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_204 : Nodes.pack (P.drop 204) 23500 5 0 7 0 = vP07_204 :=
  Nodes.suffix (start := 204) (count := 12) qP07_216 pP07_204

private noncomputable def vP07_192 : Nat :=
  fastBlock! P 23500 5 0 7 192 12 vP07_204

private theorem pP07_192 :
    Nodes.pack ((P.drop 192).take 12) 23500 5 0 7 vP07_204 = vP07_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_192 : Nodes.pack (P.drop 192) 23500 5 0 7 0 = vP07_192 :=
  Nodes.suffix (start := 192) (count := 12) qP07_204 pP07_192

private noncomputable def vP07_180 : Nat :=
  fastBlock! P 23500 5 0 7 180 12 vP07_192

private theorem pP07_180 :
    Nodes.pack ((P.drop 180).take 12) 23500 5 0 7 vP07_192 = vP07_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_180 : Nodes.pack (P.drop 180) 23500 5 0 7 0 = vP07_180 :=
  Nodes.suffix (start := 180) (count := 12) qP07_192 pP07_180

private noncomputable def vP07_168 : Nat :=
  fastBlock! P 23500 5 0 7 168 12 vP07_180

private theorem pP07_168 :
    Nodes.pack ((P.drop 168).take 12) 23500 5 0 7 vP07_180 = vP07_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_168 : Nodes.pack (P.drop 168) 23500 5 0 7 0 = vP07_168 :=
  Nodes.suffix (start := 168) (count := 12) qP07_180 pP07_168

private noncomputable def vP07_156 : Nat :=
  fastBlock! P 23500 5 0 7 156 12 vP07_168

private theorem pP07_156 :
    Nodes.pack ((P.drop 156).take 12) 23500 5 0 7 vP07_168 = vP07_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_156 : Nodes.pack (P.drop 156) 23500 5 0 7 0 = vP07_156 :=
  Nodes.suffix (start := 156) (count := 12) qP07_168 pP07_156

private noncomputable def vP07_144 : Nat :=
  fastBlock! P 23500 5 0 7 144 12 vP07_156

private theorem pP07_144 :
    Nodes.pack ((P.drop 144).take 12) 23500 5 0 7 vP07_156 = vP07_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_144 : Nodes.pack (P.drop 144) 23500 5 0 7 0 = vP07_144 :=
  Nodes.suffix (start := 144) (count := 12) qP07_156 pP07_144

private noncomputable def vP07_132 : Nat :=
  fastBlock! P 23500 5 0 7 132 12 vP07_144

private theorem pP07_132 :
    Nodes.pack ((P.drop 132).take 12) 23500 5 0 7 vP07_144 = vP07_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_132 : Nodes.pack (P.drop 132) 23500 5 0 7 0 = vP07_132 :=
  Nodes.suffix (start := 132) (count := 12) qP07_144 pP07_132

private noncomputable def vP07_120 : Nat :=
  fastBlock! P 23500 5 0 7 120 12 vP07_132

private theorem pP07_120 :
    Nodes.pack ((P.drop 120).take 12) 23500 5 0 7 vP07_132 = vP07_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_120 : Nodes.pack (P.drop 120) 23500 5 0 7 0 = vP07_120 :=
  Nodes.suffix (start := 120) (count := 12) qP07_132 pP07_120

private noncomputable def vP07_108 : Nat :=
  fastBlock! P 23500 5 0 7 108 12 vP07_120

private theorem pP07_108 :
    Nodes.pack ((P.drop 108).take 12) 23500 5 0 7 vP07_120 = vP07_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_108 : Nodes.pack (P.drop 108) 23500 5 0 7 0 = vP07_108 :=
  Nodes.suffix (start := 108) (count := 12) qP07_120 pP07_108

private noncomputable def vP07_96 : Nat :=
  fastBlock! P 23500 5 0 7 96 12 vP07_108

private theorem pP07_96 :
    Nodes.pack ((P.drop 96).take 12) 23500 5 0 7 vP07_108 = vP07_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_96 : Nodes.pack (P.drop 96) 23500 5 0 7 0 = vP07_96 :=
  Nodes.suffix (start := 96) (count := 12) qP07_108 pP07_96

private noncomputable def vP07_84 : Nat :=
  fastBlock! P 23500 5 0 7 84 12 vP07_96

private theorem pP07_84 :
    Nodes.pack ((P.drop 84).take 12) 23500 5 0 7 vP07_96 = vP07_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_84 : Nodes.pack (P.drop 84) 23500 5 0 7 0 = vP07_84 :=
  Nodes.suffix (start := 84) (count := 12) qP07_96 pP07_84

private noncomputable def vP07_72 : Nat :=
  fastBlock! P 23500 5 0 7 72 12 vP07_84

private theorem pP07_72 :
    Nodes.pack ((P.drop 72).take 12) 23500 5 0 7 vP07_84 = vP07_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_72 : Nodes.pack (P.drop 72) 23500 5 0 7 0 = vP07_72 :=
  Nodes.suffix (start := 72) (count := 12) qP07_84 pP07_72

private noncomputable def vP07_60 : Nat :=
  fastBlock! P 23500 5 0 7 60 12 vP07_72

private theorem pP07_60 :
    Nodes.pack ((P.drop 60).take 12) 23500 5 0 7 vP07_72 = vP07_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_60 : Nodes.pack (P.drop 60) 23500 5 0 7 0 = vP07_60 :=
  Nodes.suffix (start := 60) (count := 12) qP07_72 pP07_60

private noncomputable def vP07_48 : Nat :=
  fastBlock! P 23500 5 0 7 48 12 vP07_60

private theorem pP07_48 :
    Nodes.pack ((P.drop 48).take 12) 23500 5 0 7 vP07_60 = vP07_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_48 : Nodes.pack (P.drop 48) 23500 5 0 7 0 = vP07_48 :=
  Nodes.suffix (start := 48) (count := 12) qP07_60 pP07_48

private noncomputable def vP07_36 : Nat :=
  fastBlock! P 23500 5 0 7 36 12 vP07_48

private theorem pP07_36 :
    Nodes.pack ((P.drop 36).take 12) 23500 5 0 7 vP07_48 = vP07_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_36 : Nodes.pack (P.drop 36) 23500 5 0 7 0 = vP07_36 :=
  Nodes.suffix (start := 36) (count := 12) qP07_48 pP07_36

private noncomputable def vP07_24 : Nat :=
  fastBlock! P 23500 5 0 7 24 12 vP07_36

private theorem pP07_24 :
    Nodes.pack ((P.drop 24).take 12) 23500 5 0 7 vP07_36 = vP07_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_24 : Nodes.pack (P.drop 24) 23500 5 0 7 0 = vP07_24 :=
  Nodes.suffix (start := 24) (count := 12) qP07_36 pP07_24

private noncomputable def vP07_12 : Nat :=
  fastBlock! P 23500 5 0 7 12 12 vP07_24

private theorem pP07_12 :
    Nodes.pack ((P.drop 12).take 12) 23500 5 0 7 vP07_24 = vP07_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_12 : Nodes.pack (P.drop 12) 23500 5 0 7 0 = vP07_12 :=
  Nodes.suffix (start := 12) (count := 12) qP07_24 pP07_12

private noncomputable def vP07_0 : Nat :=
  fastBlock! P 23500 5 0 7 0 12 vP07_12

private theorem pP07_0 :
    Nodes.pack (P.take 12) 23500 5 0 7 vP07_12 = vP07_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP07_0 : Nodes.pack P 23500 5 0 7 0 = vP07_0 :=
  Nodes.first (count := 12) qP07_12 pP07_0

private noncomputable def vQ07_228 : Nat :=
  fastBlock! Q 23500 5 0 7 228 5 0

private theorem qQ07_228 : Nodes.pack (Q.drop 228) 23500 5 0 7 0 = vQ07_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ07_216 : Nat :=
  fastBlock! Q 23500 5 0 7 216 12 vQ07_228

private theorem pQ07_216 :
    Nodes.pack ((Q.drop 216).take 12) 23500 5 0 7 vQ07_228 = vQ07_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_216 : Nodes.pack (Q.drop 216) 23500 5 0 7 0 = vQ07_216 :=
  Nodes.suffix (start := 216) (count := 12) qQ07_228 pQ07_216

private noncomputable def vQ07_204 : Nat :=
  fastBlock! Q 23500 5 0 7 204 12 vQ07_216

private theorem pQ07_204 :
    Nodes.pack ((Q.drop 204).take 12) 23500 5 0 7 vQ07_216 = vQ07_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_204 : Nodes.pack (Q.drop 204) 23500 5 0 7 0 = vQ07_204 :=
  Nodes.suffix (start := 204) (count := 12) qQ07_216 pQ07_204

private noncomputable def vQ07_192 : Nat :=
  fastBlock! Q 23500 5 0 7 192 12 vQ07_204

private theorem pQ07_192 :
    Nodes.pack ((Q.drop 192).take 12) 23500 5 0 7 vQ07_204 = vQ07_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_192 : Nodes.pack (Q.drop 192) 23500 5 0 7 0 = vQ07_192 :=
  Nodes.suffix (start := 192) (count := 12) qQ07_204 pQ07_192

private noncomputable def vQ07_180 : Nat :=
  fastBlock! Q 23500 5 0 7 180 12 vQ07_192

private theorem pQ07_180 :
    Nodes.pack ((Q.drop 180).take 12) 23500 5 0 7 vQ07_192 = vQ07_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_180 : Nodes.pack (Q.drop 180) 23500 5 0 7 0 = vQ07_180 :=
  Nodes.suffix (start := 180) (count := 12) qQ07_192 pQ07_180

private noncomputable def vQ07_168 : Nat :=
  fastBlock! Q 23500 5 0 7 168 12 vQ07_180

private theorem pQ07_168 :
    Nodes.pack ((Q.drop 168).take 12) 23500 5 0 7 vQ07_180 = vQ07_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_168 : Nodes.pack (Q.drop 168) 23500 5 0 7 0 = vQ07_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ07_180 pQ07_168

private noncomputable def vQ07_156 : Nat :=
  fastBlock! Q 23500 5 0 7 156 12 vQ07_168

private theorem pQ07_156 :
    Nodes.pack ((Q.drop 156).take 12) 23500 5 0 7 vQ07_168 = vQ07_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_156 : Nodes.pack (Q.drop 156) 23500 5 0 7 0 = vQ07_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ07_168 pQ07_156

private noncomputable def vQ07_144 : Nat :=
  fastBlock! Q 23500 5 0 7 144 12 vQ07_156

private theorem pQ07_144 :
    Nodes.pack ((Q.drop 144).take 12) 23500 5 0 7 vQ07_156 = vQ07_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_144 : Nodes.pack (Q.drop 144) 23500 5 0 7 0 = vQ07_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ07_156 pQ07_144

private noncomputable def vQ07_132 : Nat :=
  fastBlock! Q 23500 5 0 7 132 12 vQ07_144

private theorem pQ07_132 :
    Nodes.pack ((Q.drop 132).take 12) 23500 5 0 7 vQ07_144 = vQ07_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_132 : Nodes.pack (Q.drop 132) 23500 5 0 7 0 = vQ07_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ07_144 pQ07_132

private noncomputable def vQ07_120 : Nat :=
  fastBlock! Q 23500 5 0 7 120 12 vQ07_132

private theorem pQ07_120 :
    Nodes.pack ((Q.drop 120).take 12) 23500 5 0 7 vQ07_132 = vQ07_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_120 : Nodes.pack (Q.drop 120) 23500 5 0 7 0 = vQ07_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ07_132 pQ07_120

private noncomputable def vQ07_108 : Nat :=
  fastBlock! Q 23500 5 0 7 108 12 vQ07_120

private theorem pQ07_108 :
    Nodes.pack ((Q.drop 108).take 12) 23500 5 0 7 vQ07_120 = vQ07_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_108 : Nodes.pack (Q.drop 108) 23500 5 0 7 0 = vQ07_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ07_120 pQ07_108

private noncomputable def vQ07_96 : Nat :=
  fastBlock! Q 23500 5 0 7 96 12 vQ07_108

private theorem pQ07_96 :
    Nodes.pack ((Q.drop 96).take 12) 23500 5 0 7 vQ07_108 = vQ07_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_96 : Nodes.pack (Q.drop 96) 23500 5 0 7 0 = vQ07_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ07_108 pQ07_96

private noncomputable def vQ07_84 : Nat :=
  fastBlock! Q 23500 5 0 7 84 12 vQ07_96

private theorem pQ07_84 :
    Nodes.pack ((Q.drop 84).take 12) 23500 5 0 7 vQ07_96 = vQ07_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_84 : Nodes.pack (Q.drop 84) 23500 5 0 7 0 = vQ07_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ07_96 pQ07_84

private noncomputable def vQ07_72 : Nat :=
  fastBlock! Q 23500 5 0 7 72 12 vQ07_84

private theorem pQ07_72 :
    Nodes.pack ((Q.drop 72).take 12) 23500 5 0 7 vQ07_84 = vQ07_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_72 : Nodes.pack (Q.drop 72) 23500 5 0 7 0 = vQ07_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ07_84 pQ07_72

private noncomputable def vQ07_60 : Nat :=
  fastBlock! Q 23500 5 0 7 60 12 vQ07_72

private theorem pQ07_60 :
    Nodes.pack ((Q.drop 60).take 12) 23500 5 0 7 vQ07_72 = vQ07_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_60 : Nodes.pack (Q.drop 60) 23500 5 0 7 0 = vQ07_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ07_72 pQ07_60

private noncomputable def vQ07_48 : Nat :=
  fastBlock! Q 23500 5 0 7 48 12 vQ07_60

private theorem pQ07_48 :
    Nodes.pack ((Q.drop 48).take 12) 23500 5 0 7 vQ07_60 = vQ07_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_48 : Nodes.pack (Q.drop 48) 23500 5 0 7 0 = vQ07_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ07_60 pQ07_48

private noncomputable def vQ07_36 : Nat :=
  fastBlock! Q 23500 5 0 7 36 12 vQ07_48

private theorem pQ07_36 :
    Nodes.pack ((Q.drop 36).take 12) 23500 5 0 7 vQ07_48 = vQ07_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_36 : Nodes.pack (Q.drop 36) 23500 5 0 7 0 = vQ07_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ07_48 pQ07_36

private noncomputable def vQ07_24 : Nat :=
  fastBlock! Q 23500 5 0 7 24 12 vQ07_36

private theorem pQ07_24 :
    Nodes.pack ((Q.drop 24).take 12) 23500 5 0 7 vQ07_36 = vQ07_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_24 : Nodes.pack (Q.drop 24) 23500 5 0 7 0 = vQ07_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ07_36 pQ07_24

private noncomputable def vQ07_12 : Nat :=
  fastBlock! Q 23500 5 0 7 12 12 vQ07_24

private theorem pQ07_12 :
    Nodes.pack ((Q.drop 12).take 12) 23500 5 0 7 vQ07_24 = vQ07_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_12 : Nodes.pack (Q.drop 12) 23500 5 0 7 0 = vQ07_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ07_24 pQ07_12

private noncomputable def vQ07_0 : Nat :=
  fastBlock! Q 23500 5 0 7 0 12 vQ07_12

private theorem pQ07_0 :
    Nodes.pack (Q.take 12) 23500 5 0 7 vQ07_12 = vQ07_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ07_0 : Nodes.pack Q 23500 5 0 7 0 = vQ07_0 :=
  Nodes.first (count := 12) qQ07_12 pQ07_0

theorem verifyB07 : Nodes.widePack P 23500 5 0 7 0 = Nodes.widePack Q 23500 5 0 7 0 := by
  exact (Nodes.widePack_eq P 23500 5 0 7 0).trans
    (qP07_0.trans ((show vP07_0 = vQ07_0 from rfl).trans
      (qQ07_0.symm.trans (Nodes.widePack_eq Q 23500 5 0 7 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
