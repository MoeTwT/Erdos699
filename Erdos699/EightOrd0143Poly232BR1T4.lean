module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Taylor check at (1, 4) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP14_232 : Nat :=
  fastBlock! P 23500 37 1 4 232 1 0

private theorem qP14_232 : Nodes.pack (P.drop 232) 23500 37 1 4 0 = vP14_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP14_224 : Nat :=
  fastBlock! P 23500 37 1 4 224 8 vP14_232

private theorem pP14_224 :
    Nodes.pack ((P.drop 224).take 8) 23500 37 1 4 vP14_232 = vP14_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_224 : Nodes.pack (P.drop 224) 23500 37 1 4 0 = vP14_224 :=
  Nodes.suffix (start := 224) (count := 8) qP14_232 pP14_224

private noncomputable def vP14_216 : Nat :=
  fastBlock! P 23500 37 1 4 216 8 vP14_224

private theorem pP14_216 :
    Nodes.pack ((P.drop 216).take 8) 23500 37 1 4 vP14_224 = vP14_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_216 : Nodes.pack (P.drop 216) 23500 37 1 4 0 = vP14_216 :=
  Nodes.suffix (start := 216) (count := 8) qP14_224 pP14_216

private noncomputable def vP14_208 : Nat :=
  fastBlock! P 23500 37 1 4 208 8 vP14_216

private theorem pP14_208 :
    Nodes.pack ((P.drop 208).take 8) 23500 37 1 4 vP14_216 = vP14_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_208 : Nodes.pack (P.drop 208) 23500 37 1 4 0 = vP14_208 :=
  Nodes.suffix (start := 208) (count := 8) qP14_216 pP14_208

private noncomputable def vP14_200 : Nat :=
  fastBlock! P 23500 37 1 4 200 8 vP14_208

private theorem pP14_200 :
    Nodes.pack ((P.drop 200).take 8) 23500 37 1 4 vP14_208 = vP14_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_200 : Nodes.pack (P.drop 200) 23500 37 1 4 0 = vP14_200 :=
  Nodes.suffix (start := 200) (count := 8) qP14_208 pP14_200

private noncomputable def vP14_192 : Nat :=
  fastBlock! P 23500 37 1 4 192 8 vP14_200

private theorem pP14_192 :
    Nodes.pack ((P.drop 192).take 8) 23500 37 1 4 vP14_200 = vP14_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_192 : Nodes.pack (P.drop 192) 23500 37 1 4 0 = vP14_192 :=
  Nodes.suffix (start := 192) (count := 8) qP14_200 pP14_192

private noncomputable def vP14_184 : Nat :=
  fastBlock! P 23500 37 1 4 184 8 vP14_192

private theorem pP14_184 :
    Nodes.pack ((P.drop 184).take 8) 23500 37 1 4 vP14_192 = vP14_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_184 : Nodes.pack (P.drop 184) 23500 37 1 4 0 = vP14_184 :=
  Nodes.suffix (start := 184) (count := 8) qP14_192 pP14_184

private noncomputable def vP14_176 : Nat :=
  fastBlock! P 23500 37 1 4 176 8 vP14_184

private theorem pP14_176 :
    Nodes.pack ((P.drop 176).take 8) 23500 37 1 4 vP14_184 = vP14_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_176 : Nodes.pack (P.drop 176) 23500 37 1 4 0 = vP14_176 :=
  Nodes.suffix (start := 176) (count := 8) qP14_184 pP14_176

private noncomputable def vP14_168 : Nat :=
  fastBlock! P 23500 37 1 4 168 8 vP14_176

private theorem pP14_168 :
    Nodes.pack ((P.drop 168).take 8) 23500 37 1 4 vP14_176 = vP14_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_168 : Nodes.pack (P.drop 168) 23500 37 1 4 0 = vP14_168 :=
  Nodes.suffix (start := 168) (count := 8) qP14_176 pP14_168

private noncomputable def vP14_160 : Nat :=
  fastBlock! P 23500 37 1 4 160 8 vP14_168

private theorem pP14_160 :
    Nodes.pack ((P.drop 160).take 8) 23500 37 1 4 vP14_168 = vP14_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_160 : Nodes.pack (P.drop 160) 23500 37 1 4 0 = vP14_160 :=
  Nodes.suffix (start := 160) (count := 8) qP14_168 pP14_160

private noncomputable def vP14_152 : Nat :=
  fastBlock! P 23500 37 1 4 152 8 vP14_160

private theorem pP14_152 :
    Nodes.pack ((P.drop 152).take 8) 23500 37 1 4 vP14_160 = vP14_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_152 : Nodes.pack (P.drop 152) 23500 37 1 4 0 = vP14_152 :=
  Nodes.suffix (start := 152) (count := 8) qP14_160 pP14_152

private noncomputable def vP14_144 : Nat :=
  fastBlock! P 23500 37 1 4 144 8 vP14_152

private theorem pP14_144 :
    Nodes.pack ((P.drop 144).take 8) 23500 37 1 4 vP14_152 = vP14_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_144 : Nodes.pack (P.drop 144) 23500 37 1 4 0 = vP14_144 :=
  Nodes.suffix (start := 144) (count := 8) qP14_152 pP14_144

private noncomputable def vP14_136 : Nat :=
  fastBlock! P 23500 37 1 4 136 8 vP14_144

private theorem pP14_136 :
    Nodes.pack ((P.drop 136).take 8) 23500 37 1 4 vP14_144 = vP14_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_136 : Nodes.pack (P.drop 136) 23500 37 1 4 0 = vP14_136 :=
  Nodes.suffix (start := 136) (count := 8) qP14_144 pP14_136

private noncomputable def vP14_128 : Nat :=
  fastBlock! P 23500 37 1 4 128 8 vP14_136

private theorem pP14_128 :
    Nodes.pack ((P.drop 128).take 8) 23500 37 1 4 vP14_136 = vP14_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_128 : Nodes.pack (P.drop 128) 23500 37 1 4 0 = vP14_128 :=
  Nodes.suffix (start := 128) (count := 8) qP14_136 pP14_128

private noncomputable def vP14_120 : Nat :=
  fastBlock! P 23500 37 1 4 120 8 vP14_128

private theorem pP14_120 :
    Nodes.pack ((P.drop 120).take 8) 23500 37 1 4 vP14_128 = vP14_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_120 : Nodes.pack (P.drop 120) 23500 37 1 4 0 = vP14_120 :=
  Nodes.suffix (start := 120) (count := 8) qP14_128 pP14_120

private noncomputable def vP14_112 : Nat :=
  fastBlock! P 23500 37 1 4 112 8 vP14_120

private theorem pP14_112 :
    Nodes.pack ((P.drop 112).take 8) 23500 37 1 4 vP14_120 = vP14_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_112 : Nodes.pack (P.drop 112) 23500 37 1 4 0 = vP14_112 :=
  Nodes.suffix (start := 112) (count := 8) qP14_120 pP14_112

private noncomputable def vP14_104 : Nat :=
  fastBlock! P 23500 37 1 4 104 8 vP14_112

private theorem pP14_104 :
    Nodes.pack ((P.drop 104).take 8) 23500 37 1 4 vP14_112 = vP14_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_104 : Nodes.pack (P.drop 104) 23500 37 1 4 0 = vP14_104 :=
  Nodes.suffix (start := 104) (count := 8) qP14_112 pP14_104

private noncomputable def vP14_96 : Nat :=
  fastBlock! P 23500 37 1 4 96 8 vP14_104

private theorem pP14_96 :
    Nodes.pack ((P.drop 96).take 8) 23500 37 1 4 vP14_104 = vP14_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_96 : Nodes.pack (P.drop 96) 23500 37 1 4 0 = vP14_96 :=
  Nodes.suffix (start := 96) (count := 8) qP14_104 pP14_96

private noncomputable def vP14_88 : Nat :=
  fastBlock! P 23500 37 1 4 88 8 vP14_96

private theorem pP14_88 :
    Nodes.pack ((P.drop 88).take 8) 23500 37 1 4 vP14_96 = vP14_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_88 : Nodes.pack (P.drop 88) 23500 37 1 4 0 = vP14_88 :=
  Nodes.suffix (start := 88) (count := 8) qP14_96 pP14_88

private noncomputable def vP14_80 : Nat :=
  fastBlock! P 23500 37 1 4 80 8 vP14_88

private theorem pP14_80 :
    Nodes.pack ((P.drop 80).take 8) 23500 37 1 4 vP14_88 = vP14_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_80 : Nodes.pack (P.drop 80) 23500 37 1 4 0 = vP14_80 :=
  Nodes.suffix (start := 80) (count := 8) qP14_88 pP14_80

private noncomputable def vP14_72 : Nat :=
  fastBlock! P 23500 37 1 4 72 8 vP14_80

private theorem pP14_72 :
    Nodes.pack ((P.drop 72).take 8) 23500 37 1 4 vP14_80 = vP14_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_72 : Nodes.pack (P.drop 72) 23500 37 1 4 0 = vP14_72 :=
  Nodes.suffix (start := 72) (count := 8) qP14_80 pP14_72

private noncomputable def vP14_64 : Nat :=
  fastBlock! P 23500 37 1 4 64 8 vP14_72

private theorem pP14_64 :
    Nodes.pack ((P.drop 64).take 8) 23500 37 1 4 vP14_72 = vP14_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_64 : Nodes.pack (P.drop 64) 23500 37 1 4 0 = vP14_64 :=
  Nodes.suffix (start := 64) (count := 8) qP14_72 pP14_64

private noncomputable def vP14_56 : Nat :=
  fastBlock! P 23500 37 1 4 56 8 vP14_64

private theorem pP14_56 :
    Nodes.pack ((P.drop 56).take 8) 23500 37 1 4 vP14_64 = vP14_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_56 : Nodes.pack (P.drop 56) 23500 37 1 4 0 = vP14_56 :=
  Nodes.suffix (start := 56) (count := 8) qP14_64 pP14_56

private noncomputable def vP14_48 : Nat :=
  fastBlock! P 23500 37 1 4 48 8 vP14_56

private theorem pP14_48 :
    Nodes.pack ((P.drop 48).take 8) 23500 37 1 4 vP14_56 = vP14_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_48 : Nodes.pack (P.drop 48) 23500 37 1 4 0 = vP14_48 :=
  Nodes.suffix (start := 48) (count := 8) qP14_56 pP14_48

private noncomputable def vP14_40 : Nat :=
  fastBlock! P 23500 37 1 4 40 8 vP14_48

private theorem pP14_40 :
    Nodes.pack ((P.drop 40).take 8) 23500 37 1 4 vP14_48 = vP14_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_40 : Nodes.pack (P.drop 40) 23500 37 1 4 0 = vP14_40 :=
  Nodes.suffix (start := 40) (count := 8) qP14_48 pP14_40

private noncomputable def vP14_32 : Nat :=
  fastBlock! P 23500 37 1 4 32 8 vP14_40

private theorem pP14_32 :
    Nodes.pack ((P.drop 32).take 8) 23500 37 1 4 vP14_40 = vP14_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_32 : Nodes.pack (P.drop 32) 23500 37 1 4 0 = vP14_32 :=
  Nodes.suffix (start := 32) (count := 8) qP14_40 pP14_32

private noncomputable def vP14_24 : Nat :=
  fastBlock! P 23500 37 1 4 24 8 vP14_32

private theorem pP14_24 :
    Nodes.pack ((P.drop 24).take 8) 23500 37 1 4 vP14_32 = vP14_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_24 : Nodes.pack (P.drop 24) 23500 37 1 4 0 = vP14_24 :=
  Nodes.suffix (start := 24) (count := 8) qP14_32 pP14_24

private noncomputable def vP14_16 : Nat :=
  fastBlock! P 23500 37 1 4 16 8 vP14_24

private theorem pP14_16 :
    Nodes.pack ((P.drop 16).take 8) 23500 37 1 4 vP14_24 = vP14_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_16 : Nodes.pack (P.drop 16) 23500 37 1 4 0 = vP14_16 :=
  Nodes.suffix (start := 16) (count := 8) qP14_24 pP14_16

private noncomputable def vP14_8 : Nat :=
  fastBlock! P 23500 37 1 4 8 8 vP14_16

private theorem pP14_8 :
    Nodes.pack ((P.drop 8).take 8) 23500 37 1 4 vP14_16 = vP14_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_8 : Nodes.pack (P.drop 8) 23500 37 1 4 0 = vP14_8 :=
  Nodes.suffix (start := 8) (count := 8) qP14_16 pP14_8

private noncomputable def vP14_0 : Nat :=
  fastBlock! P 23500 37 1 4 0 8 vP14_8

private theorem pP14_0 :
    Nodes.pack (P.take 8) 23500 37 1 4 vP14_8 = vP14_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP14_0 : Nodes.pack P 23500 37 1 4 0 = vP14_0 :=
  Nodes.first (count := 8) qP14_8 pP14_0

private noncomputable def vQ14_232 : Nat :=
  fastBlock! Q 23500 37 1 4 232 1 0

private theorem qQ14_232 : Nodes.pack (Q.drop 232) 23500 37 1 4 0 = vQ14_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ14_224 : Nat :=
  fastBlock! Q 23500 37 1 4 224 8 vQ14_232

private theorem pQ14_224 :
    Nodes.pack ((Q.drop 224).take 8) 23500 37 1 4 vQ14_232 = vQ14_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_224 : Nodes.pack (Q.drop 224) 23500 37 1 4 0 = vQ14_224 :=
  Nodes.suffix (start := 224) (count := 8) qQ14_232 pQ14_224

private noncomputable def vQ14_216 : Nat :=
  fastBlock! Q 23500 37 1 4 216 8 vQ14_224

private theorem pQ14_216 :
    Nodes.pack ((Q.drop 216).take 8) 23500 37 1 4 vQ14_224 = vQ14_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_216 : Nodes.pack (Q.drop 216) 23500 37 1 4 0 = vQ14_216 :=
  Nodes.suffix (start := 216) (count := 8) qQ14_224 pQ14_216

private noncomputable def vQ14_208 : Nat :=
  fastBlock! Q 23500 37 1 4 208 8 vQ14_216

private theorem pQ14_208 :
    Nodes.pack ((Q.drop 208).take 8) 23500 37 1 4 vQ14_216 = vQ14_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_208 : Nodes.pack (Q.drop 208) 23500 37 1 4 0 = vQ14_208 :=
  Nodes.suffix (start := 208) (count := 8) qQ14_216 pQ14_208

private noncomputable def vQ14_200 : Nat :=
  fastBlock! Q 23500 37 1 4 200 8 vQ14_208

private theorem pQ14_200 :
    Nodes.pack ((Q.drop 200).take 8) 23500 37 1 4 vQ14_208 = vQ14_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_200 : Nodes.pack (Q.drop 200) 23500 37 1 4 0 = vQ14_200 :=
  Nodes.suffix (start := 200) (count := 8) qQ14_208 pQ14_200

private noncomputable def vQ14_192 : Nat :=
  fastBlock! Q 23500 37 1 4 192 8 vQ14_200

private theorem pQ14_192 :
    Nodes.pack ((Q.drop 192).take 8) 23500 37 1 4 vQ14_200 = vQ14_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_192 : Nodes.pack (Q.drop 192) 23500 37 1 4 0 = vQ14_192 :=
  Nodes.suffix (start := 192) (count := 8) qQ14_200 pQ14_192

private noncomputable def vQ14_184 : Nat :=
  fastBlock! Q 23500 37 1 4 184 8 vQ14_192

private theorem pQ14_184 :
    Nodes.pack ((Q.drop 184).take 8) 23500 37 1 4 vQ14_192 = vQ14_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_184 : Nodes.pack (Q.drop 184) 23500 37 1 4 0 = vQ14_184 :=
  Nodes.suffix (start := 184) (count := 8) qQ14_192 pQ14_184

private noncomputable def vQ14_176 : Nat :=
  fastBlock! Q 23500 37 1 4 176 8 vQ14_184

private theorem pQ14_176 :
    Nodes.pack ((Q.drop 176).take 8) 23500 37 1 4 vQ14_184 = vQ14_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_176 : Nodes.pack (Q.drop 176) 23500 37 1 4 0 = vQ14_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ14_184 pQ14_176

private noncomputable def vQ14_168 : Nat :=
  fastBlock! Q 23500 37 1 4 168 8 vQ14_176

private theorem pQ14_168 :
    Nodes.pack ((Q.drop 168).take 8) 23500 37 1 4 vQ14_176 = vQ14_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_168 : Nodes.pack (Q.drop 168) 23500 37 1 4 0 = vQ14_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ14_176 pQ14_168

private noncomputable def vQ14_160 : Nat :=
  fastBlock! Q 23500 37 1 4 160 8 vQ14_168

private theorem pQ14_160 :
    Nodes.pack ((Q.drop 160).take 8) 23500 37 1 4 vQ14_168 = vQ14_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_160 : Nodes.pack (Q.drop 160) 23500 37 1 4 0 = vQ14_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ14_168 pQ14_160

private noncomputable def vQ14_152 : Nat :=
  fastBlock! Q 23500 37 1 4 152 8 vQ14_160

private theorem pQ14_152 :
    Nodes.pack ((Q.drop 152).take 8) 23500 37 1 4 vQ14_160 = vQ14_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_152 : Nodes.pack (Q.drop 152) 23500 37 1 4 0 = vQ14_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ14_160 pQ14_152

private noncomputable def vQ14_144 : Nat :=
  fastBlock! Q 23500 37 1 4 144 8 vQ14_152

private theorem pQ14_144 :
    Nodes.pack ((Q.drop 144).take 8) 23500 37 1 4 vQ14_152 = vQ14_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_144 : Nodes.pack (Q.drop 144) 23500 37 1 4 0 = vQ14_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ14_152 pQ14_144

private noncomputable def vQ14_136 : Nat :=
  fastBlock! Q 23500 37 1 4 136 8 vQ14_144

private theorem pQ14_136 :
    Nodes.pack ((Q.drop 136).take 8) 23500 37 1 4 vQ14_144 = vQ14_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_136 : Nodes.pack (Q.drop 136) 23500 37 1 4 0 = vQ14_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ14_144 pQ14_136

private noncomputable def vQ14_128 : Nat :=
  fastBlock! Q 23500 37 1 4 128 8 vQ14_136

private theorem pQ14_128 :
    Nodes.pack ((Q.drop 128).take 8) 23500 37 1 4 vQ14_136 = vQ14_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_128 : Nodes.pack (Q.drop 128) 23500 37 1 4 0 = vQ14_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ14_136 pQ14_128

private noncomputable def vQ14_120 : Nat :=
  fastBlock! Q 23500 37 1 4 120 8 vQ14_128

private theorem pQ14_120 :
    Nodes.pack ((Q.drop 120).take 8) 23500 37 1 4 vQ14_128 = vQ14_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_120 : Nodes.pack (Q.drop 120) 23500 37 1 4 0 = vQ14_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ14_128 pQ14_120

private noncomputable def vQ14_112 : Nat :=
  fastBlock! Q 23500 37 1 4 112 8 vQ14_120

private theorem pQ14_112 :
    Nodes.pack ((Q.drop 112).take 8) 23500 37 1 4 vQ14_120 = vQ14_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_112 : Nodes.pack (Q.drop 112) 23500 37 1 4 0 = vQ14_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ14_120 pQ14_112

private noncomputable def vQ14_104 : Nat :=
  fastBlock! Q 23500 37 1 4 104 8 vQ14_112

private theorem pQ14_104 :
    Nodes.pack ((Q.drop 104).take 8) 23500 37 1 4 vQ14_112 = vQ14_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_104 : Nodes.pack (Q.drop 104) 23500 37 1 4 0 = vQ14_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ14_112 pQ14_104

private noncomputable def vQ14_96 : Nat :=
  fastBlock! Q 23500 37 1 4 96 8 vQ14_104

private theorem pQ14_96 :
    Nodes.pack ((Q.drop 96).take 8) 23500 37 1 4 vQ14_104 = vQ14_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_96 : Nodes.pack (Q.drop 96) 23500 37 1 4 0 = vQ14_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ14_104 pQ14_96

private noncomputable def vQ14_88 : Nat :=
  fastBlock! Q 23500 37 1 4 88 8 vQ14_96

private theorem pQ14_88 :
    Nodes.pack ((Q.drop 88).take 8) 23500 37 1 4 vQ14_96 = vQ14_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_88 : Nodes.pack (Q.drop 88) 23500 37 1 4 0 = vQ14_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ14_96 pQ14_88

private noncomputable def vQ14_80 : Nat :=
  fastBlock! Q 23500 37 1 4 80 8 vQ14_88

private theorem pQ14_80 :
    Nodes.pack ((Q.drop 80).take 8) 23500 37 1 4 vQ14_88 = vQ14_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_80 : Nodes.pack (Q.drop 80) 23500 37 1 4 0 = vQ14_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ14_88 pQ14_80

private noncomputable def vQ14_72 : Nat :=
  fastBlock! Q 23500 37 1 4 72 8 vQ14_80

private theorem pQ14_72 :
    Nodes.pack ((Q.drop 72).take 8) 23500 37 1 4 vQ14_80 = vQ14_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_72 : Nodes.pack (Q.drop 72) 23500 37 1 4 0 = vQ14_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ14_80 pQ14_72

private noncomputable def vQ14_64 : Nat :=
  fastBlock! Q 23500 37 1 4 64 8 vQ14_72

private theorem pQ14_64 :
    Nodes.pack ((Q.drop 64).take 8) 23500 37 1 4 vQ14_72 = vQ14_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_64 : Nodes.pack (Q.drop 64) 23500 37 1 4 0 = vQ14_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ14_72 pQ14_64

private noncomputable def vQ14_56 : Nat :=
  fastBlock! Q 23500 37 1 4 56 8 vQ14_64

private theorem pQ14_56 :
    Nodes.pack ((Q.drop 56).take 8) 23500 37 1 4 vQ14_64 = vQ14_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_56 : Nodes.pack (Q.drop 56) 23500 37 1 4 0 = vQ14_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ14_64 pQ14_56

private noncomputable def vQ14_48 : Nat :=
  fastBlock! Q 23500 37 1 4 48 8 vQ14_56

private theorem pQ14_48 :
    Nodes.pack ((Q.drop 48).take 8) 23500 37 1 4 vQ14_56 = vQ14_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_48 : Nodes.pack (Q.drop 48) 23500 37 1 4 0 = vQ14_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ14_56 pQ14_48

private noncomputable def vQ14_40 : Nat :=
  fastBlock! Q 23500 37 1 4 40 8 vQ14_48

private theorem pQ14_40 :
    Nodes.pack ((Q.drop 40).take 8) 23500 37 1 4 vQ14_48 = vQ14_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_40 : Nodes.pack (Q.drop 40) 23500 37 1 4 0 = vQ14_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ14_48 pQ14_40

private noncomputable def vQ14_32 : Nat :=
  fastBlock! Q 23500 37 1 4 32 8 vQ14_40

private theorem pQ14_32 :
    Nodes.pack ((Q.drop 32).take 8) 23500 37 1 4 vQ14_40 = vQ14_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_32 : Nodes.pack (Q.drop 32) 23500 37 1 4 0 = vQ14_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ14_40 pQ14_32

private noncomputable def vQ14_24 : Nat :=
  fastBlock! Q 23500 37 1 4 24 8 vQ14_32

private theorem pQ14_24 :
    Nodes.pack ((Q.drop 24).take 8) 23500 37 1 4 vQ14_32 = vQ14_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_24 : Nodes.pack (Q.drop 24) 23500 37 1 4 0 = vQ14_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ14_32 pQ14_24

private noncomputable def vQ14_16 : Nat :=
  fastBlock! Q 23500 37 1 4 16 8 vQ14_24

private theorem pQ14_16 :
    Nodes.pack ((Q.drop 16).take 8) 23500 37 1 4 vQ14_24 = vQ14_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_16 : Nodes.pack (Q.drop 16) 23500 37 1 4 0 = vQ14_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ14_24 pQ14_16

private noncomputable def vQ14_8 : Nat :=
  fastBlock! Q 23500 37 1 4 8 8 vQ14_16

private theorem pQ14_8 :
    Nodes.pack ((Q.drop 8).take 8) 23500 37 1 4 vQ14_16 = vQ14_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_8 : Nodes.pack (Q.drop 8) 23500 37 1 4 0 = vQ14_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ14_16 pQ14_8

private noncomputable def vQ14_0 : Nat :=
  fastBlock! Q 23500 37 1 4 0 8 vQ14_8

private theorem pQ14_0 :
    Nodes.pack (Q.take 8) 23500 37 1 4 vQ14_8 = vQ14_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ14_0 : Nodes.pack Q 23500 37 1 4 0 = vQ14_0 :=
  Nodes.first (count := 8) qQ14_8 pQ14_0

theorem verifyB14 : Nodes.widePack P 23500 37 1 4 0 = Nodes.widePack Q 23500 37 1 4 0 := by
  exact (Nodes.widePack_eq P 23500 37 1 4 0).trans
    (qP14_0.trans ((show vP14_0 = vQ14_0 from rfl).trans
      (qQ14_0.symm.trans (Nodes.widePack_eq Q 23500 37 1 4 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
