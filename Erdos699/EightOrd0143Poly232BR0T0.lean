module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Taylor check at (0, 0) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP00_232 : Nat :=
  fastBlock! P 23500 39 0 0 232 1 0

private theorem qP00_232 : Nodes.pack (P.drop 232) 23500 39 0 0 0 = vP00_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP00_224 : Nat :=
  fastBlock! P 23500 39 0 0 224 8 vP00_232

private theorem pP00_224 :
    Nodes.pack ((P.drop 224).take 8) 23500 39 0 0 vP00_232 = vP00_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_224 : Nodes.pack (P.drop 224) 23500 39 0 0 0 = vP00_224 :=
  Nodes.suffix (start := 224) (count := 8) qP00_232 pP00_224

private noncomputable def vP00_216 : Nat :=
  fastBlock! P 23500 39 0 0 216 8 vP00_224

private theorem pP00_216 :
    Nodes.pack ((P.drop 216).take 8) 23500 39 0 0 vP00_224 = vP00_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_216 : Nodes.pack (P.drop 216) 23500 39 0 0 0 = vP00_216 :=
  Nodes.suffix (start := 216) (count := 8) qP00_224 pP00_216

private noncomputable def vP00_208 : Nat :=
  fastBlock! P 23500 39 0 0 208 8 vP00_216

private theorem pP00_208 :
    Nodes.pack ((P.drop 208).take 8) 23500 39 0 0 vP00_216 = vP00_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_208 : Nodes.pack (P.drop 208) 23500 39 0 0 0 = vP00_208 :=
  Nodes.suffix (start := 208) (count := 8) qP00_216 pP00_208

private noncomputable def vP00_200 : Nat :=
  fastBlock! P 23500 39 0 0 200 8 vP00_208

private theorem pP00_200 :
    Nodes.pack ((P.drop 200).take 8) 23500 39 0 0 vP00_208 = vP00_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_200 : Nodes.pack (P.drop 200) 23500 39 0 0 0 = vP00_200 :=
  Nodes.suffix (start := 200) (count := 8) qP00_208 pP00_200

private noncomputable def vP00_192 : Nat :=
  fastBlock! P 23500 39 0 0 192 8 vP00_200

private theorem pP00_192 :
    Nodes.pack ((P.drop 192).take 8) 23500 39 0 0 vP00_200 = vP00_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_192 : Nodes.pack (P.drop 192) 23500 39 0 0 0 = vP00_192 :=
  Nodes.suffix (start := 192) (count := 8) qP00_200 pP00_192

private noncomputable def vP00_184 : Nat :=
  fastBlock! P 23500 39 0 0 184 8 vP00_192

private theorem pP00_184 :
    Nodes.pack ((P.drop 184).take 8) 23500 39 0 0 vP00_192 = vP00_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_184 : Nodes.pack (P.drop 184) 23500 39 0 0 0 = vP00_184 :=
  Nodes.suffix (start := 184) (count := 8) qP00_192 pP00_184

private noncomputable def vP00_176 : Nat :=
  fastBlock! P 23500 39 0 0 176 8 vP00_184

private theorem pP00_176 :
    Nodes.pack ((P.drop 176).take 8) 23500 39 0 0 vP00_184 = vP00_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_176 : Nodes.pack (P.drop 176) 23500 39 0 0 0 = vP00_176 :=
  Nodes.suffix (start := 176) (count := 8) qP00_184 pP00_176

private noncomputable def vP00_168 : Nat :=
  fastBlock! P 23500 39 0 0 168 8 vP00_176

private theorem pP00_168 :
    Nodes.pack ((P.drop 168).take 8) 23500 39 0 0 vP00_176 = vP00_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_168 : Nodes.pack (P.drop 168) 23500 39 0 0 0 = vP00_168 :=
  Nodes.suffix (start := 168) (count := 8) qP00_176 pP00_168

private noncomputable def vP00_160 : Nat :=
  fastBlock! P 23500 39 0 0 160 8 vP00_168

private theorem pP00_160 :
    Nodes.pack ((P.drop 160).take 8) 23500 39 0 0 vP00_168 = vP00_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_160 : Nodes.pack (P.drop 160) 23500 39 0 0 0 = vP00_160 :=
  Nodes.suffix (start := 160) (count := 8) qP00_168 pP00_160

private noncomputable def vP00_152 : Nat :=
  fastBlock! P 23500 39 0 0 152 8 vP00_160

private theorem pP00_152 :
    Nodes.pack ((P.drop 152).take 8) 23500 39 0 0 vP00_160 = vP00_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_152 : Nodes.pack (P.drop 152) 23500 39 0 0 0 = vP00_152 :=
  Nodes.suffix (start := 152) (count := 8) qP00_160 pP00_152

private noncomputable def vP00_144 : Nat :=
  fastBlock! P 23500 39 0 0 144 8 vP00_152

private theorem pP00_144 :
    Nodes.pack ((P.drop 144).take 8) 23500 39 0 0 vP00_152 = vP00_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_144 : Nodes.pack (P.drop 144) 23500 39 0 0 0 = vP00_144 :=
  Nodes.suffix (start := 144) (count := 8) qP00_152 pP00_144

private noncomputable def vP00_136 : Nat :=
  fastBlock! P 23500 39 0 0 136 8 vP00_144

private theorem pP00_136 :
    Nodes.pack ((P.drop 136).take 8) 23500 39 0 0 vP00_144 = vP00_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_136 : Nodes.pack (P.drop 136) 23500 39 0 0 0 = vP00_136 :=
  Nodes.suffix (start := 136) (count := 8) qP00_144 pP00_136

private noncomputable def vP00_128 : Nat :=
  fastBlock! P 23500 39 0 0 128 8 vP00_136

private theorem pP00_128 :
    Nodes.pack ((P.drop 128).take 8) 23500 39 0 0 vP00_136 = vP00_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_128 : Nodes.pack (P.drop 128) 23500 39 0 0 0 = vP00_128 :=
  Nodes.suffix (start := 128) (count := 8) qP00_136 pP00_128

private noncomputable def vP00_120 : Nat :=
  fastBlock! P 23500 39 0 0 120 8 vP00_128

private theorem pP00_120 :
    Nodes.pack ((P.drop 120).take 8) 23500 39 0 0 vP00_128 = vP00_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_120 : Nodes.pack (P.drop 120) 23500 39 0 0 0 = vP00_120 :=
  Nodes.suffix (start := 120) (count := 8) qP00_128 pP00_120

private noncomputable def vP00_112 : Nat :=
  fastBlock! P 23500 39 0 0 112 8 vP00_120

private theorem pP00_112 :
    Nodes.pack ((P.drop 112).take 8) 23500 39 0 0 vP00_120 = vP00_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_112 : Nodes.pack (P.drop 112) 23500 39 0 0 0 = vP00_112 :=
  Nodes.suffix (start := 112) (count := 8) qP00_120 pP00_112

private noncomputable def vP00_104 : Nat :=
  fastBlock! P 23500 39 0 0 104 8 vP00_112

private theorem pP00_104 :
    Nodes.pack ((P.drop 104).take 8) 23500 39 0 0 vP00_112 = vP00_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_104 : Nodes.pack (P.drop 104) 23500 39 0 0 0 = vP00_104 :=
  Nodes.suffix (start := 104) (count := 8) qP00_112 pP00_104

private noncomputable def vP00_96 : Nat :=
  fastBlock! P 23500 39 0 0 96 8 vP00_104

private theorem pP00_96 :
    Nodes.pack ((P.drop 96).take 8) 23500 39 0 0 vP00_104 = vP00_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_96 : Nodes.pack (P.drop 96) 23500 39 0 0 0 = vP00_96 :=
  Nodes.suffix (start := 96) (count := 8) qP00_104 pP00_96

private noncomputable def vP00_88 : Nat :=
  fastBlock! P 23500 39 0 0 88 8 vP00_96

private theorem pP00_88 :
    Nodes.pack ((P.drop 88).take 8) 23500 39 0 0 vP00_96 = vP00_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_88 : Nodes.pack (P.drop 88) 23500 39 0 0 0 = vP00_88 :=
  Nodes.suffix (start := 88) (count := 8) qP00_96 pP00_88

private noncomputable def vP00_80 : Nat :=
  fastBlock! P 23500 39 0 0 80 8 vP00_88

private theorem pP00_80 :
    Nodes.pack ((P.drop 80).take 8) 23500 39 0 0 vP00_88 = vP00_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_80 : Nodes.pack (P.drop 80) 23500 39 0 0 0 = vP00_80 :=
  Nodes.suffix (start := 80) (count := 8) qP00_88 pP00_80

private noncomputable def vP00_72 : Nat :=
  fastBlock! P 23500 39 0 0 72 8 vP00_80

private theorem pP00_72 :
    Nodes.pack ((P.drop 72).take 8) 23500 39 0 0 vP00_80 = vP00_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_72 : Nodes.pack (P.drop 72) 23500 39 0 0 0 = vP00_72 :=
  Nodes.suffix (start := 72) (count := 8) qP00_80 pP00_72

private noncomputable def vP00_64 : Nat :=
  fastBlock! P 23500 39 0 0 64 8 vP00_72

private theorem pP00_64 :
    Nodes.pack ((P.drop 64).take 8) 23500 39 0 0 vP00_72 = vP00_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_64 : Nodes.pack (P.drop 64) 23500 39 0 0 0 = vP00_64 :=
  Nodes.suffix (start := 64) (count := 8) qP00_72 pP00_64

private noncomputable def vP00_56 : Nat :=
  fastBlock! P 23500 39 0 0 56 8 vP00_64

private theorem pP00_56 :
    Nodes.pack ((P.drop 56).take 8) 23500 39 0 0 vP00_64 = vP00_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_56 : Nodes.pack (P.drop 56) 23500 39 0 0 0 = vP00_56 :=
  Nodes.suffix (start := 56) (count := 8) qP00_64 pP00_56

private noncomputable def vP00_48 : Nat :=
  fastBlock! P 23500 39 0 0 48 8 vP00_56

private theorem pP00_48 :
    Nodes.pack ((P.drop 48).take 8) 23500 39 0 0 vP00_56 = vP00_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_48 : Nodes.pack (P.drop 48) 23500 39 0 0 0 = vP00_48 :=
  Nodes.suffix (start := 48) (count := 8) qP00_56 pP00_48

private noncomputable def vP00_40 : Nat :=
  fastBlock! P 23500 39 0 0 40 8 vP00_48

private theorem pP00_40 :
    Nodes.pack ((P.drop 40).take 8) 23500 39 0 0 vP00_48 = vP00_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_40 : Nodes.pack (P.drop 40) 23500 39 0 0 0 = vP00_40 :=
  Nodes.suffix (start := 40) (count := 8) qP00_48 pP00_40

private noncomputable def vP00_32 : Nat :=
  fastBlock! P 23500 39 0 0 32 8 vP00_40

private theorem pP00_32 :
    Nodes.pack ((P.drop 32).take 8) 23500 39 0 0 vP00_40 = vP00_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_32 : Nodes.pack (P.drop 32) 23500 39 0 0 0 = vP00_32 :=
  Nodes.suffix (start := 32) (count := 8) qP00_40 pP00_32

private noncomputable def vP00_24 : Nat :=
  fastBlock! P 23500 39 0 0 24 8 vP00_32

private theorem pP00_24 :
    Nodes.pack ((P.drop 24).take 8) 23500 39 0 0 vP00_32 = vP00_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_24 : Nodes.pack (P.drop 24) 23500 39 0 0 0 = vP00_24 :=
  Nodes.suffix (start := 24) (count := 8) qP00_32 pP00_24

private noncomputable def vP00_16 : Nat :=
  fastBlock! P 23500 39 0 0 16 8 vP00_24

private theorem pP00_16 :
    Nodes.pack ((P.drop 16).take 8) 23500 39 0 0 vP00_24 = vP00_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_16 : Nodes.pack (P.drop 16) 23500 39 0 0 0 = vP00_16 :=
  Nodes.suffix (start := 16) (count := 8) qP00_24 pP00_16

private noncomputable def vP00_8 : Nat :=
  fastBlock! P 23500 39 0 0 8 8 vP00_16

private theorem pP00_8 :
    Nodes.pack ((P.drop 8).take 8) 23500 39 0 0 vP00_16 = vP00_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_8 : Nodes.pack (P.drop 8) 23500 39 0 0 0 = vP00_8 :=
  Nodes.suffix (start := 8) (count := 8) qP00_16 pP00_8

private noncomputable def vP00_0 : Nat :=
  fastBlock! P 23500 39 0 0 0 8 vP00_8

private theorem pP00_0 :
    Nodes.pack (P.take 8) 23500 39 0 0 vP00_8 = vP00_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP00_0 : Nodes.pack P 23500 39 0 0 0 = vP00_0 :=
  Nodes.first (count := 8) qP00_8 pP00_0

private noncomputable def vQ00_232 : Nat :=
  fastBlock! Q 23500 39 0 0 232 1 0

private theorem qQ00_232 : Nodes.pack (Q.drop 232) 23500 39 0 0 0 = vQ00_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ00_224 : Nat :=
  fastBlock! Q 23500 39 0 0 224 8 vQ00_232

private theorem pQ00_224 :
    Nodes.pack ((Q.drop 224).take 8) 23500 39 0 0 vQ00_232 = vQ00_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_224 : Nodes.pack (Q.drop 224) 23500 39 0 0 0 = vQ00_224 :=
  Nodes.suffix (start := 224) (count := 8) qQ00_232 pQ00_224

private noncomputable def vQ00_216 : Nat :=
  fastBlock! Q 23500 39 0 0 216 8 vQ00_224

private theorem pQ00_216 :
    Nodes.pack ((Q.drop 216).take 8) 23500 39 0 0 vQ00_224 = vQ00_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_216 : Nodes.pack (Q.drop 216) 23500 39 0 0 0 = vQ00_216 :=
  Nodes.suffix (start := 216) (count := 8) qQ00_224 pQ00_216

private noncomputable def vQ00_208 : Nat :=
  fastBlock! Q 23500 39 0 0 208 8 vQ00_216

private theorem pQ00_208 :
    Nodes.pack ((Q.drop 208).take 8) 23500 39 0 0 vQ00_216 = vQ00_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_208 : Nodes.pack (Q.drop 208) 23500 39 0 0 0 = vQ00_208 :=
  Nodes.suffix (start := 208) (count := 8) qQ00_216 pQ00_208

private noncomputable def vQ00_200 : Nat :=
  fastBlock! Q 23500 39 0 0 200 8 vQ00_208

private theorem pQ00_200 :
    Nodes.pack ((Q.drop 200).take 8) 23500 39 0 0 vQ00_208 = vQ00_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_200 : Nodes.pack (Q.drop 200) 23500 39 0 0 0 = vQ00_200 :=
  Nodes.suffix (start := 200) (count := 8) qQ00_208 pQ00_200

private noncomputable def vQ00_192 : Nat :=
  fastBlock! Q 23500 39 0 0 192 8 vQ00_200

private theorem pQ00_192 :
    Nodes.pack ((Q.drop 192).take 8) 23500 39 0 0 vQ00_200 = vQ00_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_192 : Nodes.pack (Q.drop 192) 23500 39 0 0 0 = vQ00_192 :=
  Nodes.suffix (start := 192) (count := 8) qQ00_200 pQ00_192

private noncomputable def vQ00_184 : Nat :=
  fastBlock! Q 23500 39 0 0 184 8 vQ00_192

private theorem pQ00_184 :
    Nodes.pack ((Q.drop 184).take 8) 23500 39 0 0 vQ00_192 = vQ00_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_184 : Nodes.pack (Q.drop 184) 23500 39 0 0 0 = vQ00_184 :=
  Nodes.suffix (start := 184) (count := 8) qQ00_192 pQ00_184

private noncomputable def vQ00_176 : Nat :=
  fastBlock! Q 23500 39 0 0 176 8 vQ00_184

private theorem pQ00_176 :
    Nodes.pack ((Q.drop 176).take 8) 23500 39 0 0 vQ00_184 = vQ00_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_176 : Nodes.pack (Q.drop 176) 23500 39 0 0 0 = vQ00_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ00_184 pQ00_176

private noncomputable def vQ00_168 : Nat :=
  fastBlock! Q 23500 39 0 0 168 8 vQ00_176

private theorem pQ00_168 :
    Nodes.pack ((Q.drop 168).take 8) 23500 39 0 0 vQ00_176 = vQ00_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_168 : Nodes.pack (Q.drop 168) 23500 39 0 0 0 = vQ00_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ00_176 pQ00_168

private noncomputable def vQ00_160 : Nat :=
  fastBlock! Q 23500 39 0 0 160 8 vQ00_168

private theorem pQ00_160 :
    Nodes.pack ((Q.drop 160).take 8) 23500 39 0 0 vQ00_168 = vQ00_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_160 : Nodes.pack (Q.drop 160) 23500 39 0 0 0 = vQ00_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ00_168 pQ00_160

private noncomputable def vQ00_152 : Nat :=
  fastBlock! Q 23500 39 0 0 152 8 vQ00_160

private theorem pQ00_152 :
    Nodes.pack ((Q.drop 152).take 8) 23500 39 0 0 vQ00_160 = vQ00_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_152 : Nodes.pack (Q.drop 152) 23500 39 0 0 0 = vQ00_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ00_160 pQ00_152

private noncomputable def vQ00_144 : Nat :=
  fastBlock! Q 23500 39 0 0 144 8 vQ00_152

private theorem pQ00_144 :
    Nodes.pack ((Q.drop 144).take 8) 23500 39 0 0 vQ00_152 = vQ00_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_144 : Nodes.pack (Q.drop 144) 23500 39 0 0 0 = vQ00_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ00_152 pQ00_144

private noncomputable def vQ00_136 : Nat :=
  fastBlock! Q 23500 39 0 0 136 8 vQ00_144

private theorem pQ00_136 :
    Nodes.pack ((Q.drop 136).take 8) 23500 39 0 0 vQ00_144 = vQ00_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_136 : Nodes.pack (Q.drop 136) 23500 39 0 0 0 = vQ00_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ00_144 pQ00_136

private noncomputable def vQ00_128 : Nat :=
  fastBlock! Q 23500 39 0 0 128 8 vQ00_136

private theorem pQ00_128 :
    Nodes.pack ((Q.drop 128).take 8) 23500 39 0 0 vQ00_136 = vQ00_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_128 : Nodes.pack (Q.drop 128) 23500 39 0 0 0 = vQ00_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ00_136 pQ00_128

private noncomputable def vQ00_120 : Nat :=
  fastBlock! Q 23500 39 0 0 120 8 vQ00_128

private theorem pQ00_120 :
    Nodes.pack ((Q.drop 120).take 8) 23500 39 0 0 vQ00_128 = vQ00_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_120 : Nodes.pack (Q.drop 120) 23500 39 0 0 0 = vQ00_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ00_128 pQ00_120

private noncomputable def vQ00_112 : Nat :=
  fastBlock! Q 23500 39 0 0 112 8 vQ00_120

private theorem pQ00_112 :
    Nodes.pack ((Q.drop 112).take 8) 23500 39 0 0 vQ00_120 = vQ00_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_112 : Nodes.pack (Q.drop 112) 23500 39 0 0 0 = vQ00_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ00_120 pQ00_112

private noncomputable def vQ00_104 : Nat :=
  fastBlock! Q 23500 39 0 0 104 8 vQ00_112

private theorem pQ00_104 :
    Nodes.pack ((Q.drop 104).take 8) 23500 39 0 0 vQ00_112 = vQ00_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_104 : Nodes.pack (Q.drop 104) 23500 39 0 0 0 = vQ00_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ00_112 pQ00_104

private noncomputable def vQ00_96 : Nat :=
  fastBlock! Q 23500 39 0 0 96 8 vQ00_104

private theorem pQ00_96 :
    Nodes.pack ((Q.drop 96).take 8) 23500 39 0 0 vQ00_104 = vQ00_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_96 : Nodes.pack (Q.drop 96) 23500 39 0 0 0 = vQ00_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ00_104 pQ00_96

private noncomputable def vQ00_88 : Nat :=
  fastBlock! Q 23500 39 0 0 88 8 vQ00_96

private theorem pQ00_88 :
    Nodes.pack ((Q.drop 88).take 8) 23500 39 0 0 vQ00_96 = vQ00_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_88 : Nodes.pack (Q.drop 88) 23500 39 0 0 0 = vQ00_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ00_96 pQ00_88

private noncomputable def vQ00_80 : Nat :=
  fastBlock! Q 23500 39 0 0 80 8 vQ00_88

private theorem pQ00_80 :
    Nodes.pack ((Q.drop 80).take 8) 23500 39 0 0 vQ00_88 = vQ00_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_80 : Nodes.pack (Q.drop 80) 23500 39 0 0 0 = vQ00_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ00_88 pQ00_80

private noncomputable def vQ00_72 : Nat :=
  fastBlock! Q 23500 39 0 0 72 8 vQ00_80

private theorem pQ00_72 :
    Nodes.pack ((Q.drop 72).take 8) 23500 39 0 0 vQ00_80 = vQ00_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_72 : Nodes.pack (Q.drop 72) 23500 39 0 0 0 = vQ00_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ00_80 pQ00_72

private noncomputable def vQ00_64 : Nat :=
  fastBlock! Q 23500 39 0 0 64 8 vQ00_72

private theorem pQ00_64 :
    Nodes.pack ((Q.drop 64).take 8) 23500 39 0 0 vQ00_72 = vQ00_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_64 : Nodes.pack (Q.drop 64) 23500 39 0 0 0 = vQ00_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ00_72 pQ00_64

private noncomputable def vQ00_56 : Nat :=
  fastBlock! Q 23500 39 0 0 56 8 vQ00_64

private theorem pQ00_56 :
    Nodes.pack ((Q.drop 56).take 8) 23500 39 0 0 vQ00_64 = vQ00_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_56 : Nodes.pack (Q.drop 56) 23500 39 0 0 0 = vQ00_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ00_64 pQ00_56

private noncomputable def vQ00_48 : Nat :=
  fastBlock! Q 23500 39 0 0 48 8 vQ00_56

private theorem pQ00_48 :
    Nodes.pack ((Q.drop 48).take 8) 23500 39 0 0 vQ00_56 = vQ00_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_48 : Nodes.pack (Q.drop 48) 23500 39 0 0 0 = vQ00_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ00_56 pQ00_48

private noncomputable def vQ00_40 : Nat :=
  fastBlock! Q 23500 39 0 0 40 8 vQ00_48

private theorem pQ00_40 :
    Nodes.pack ((Q.drop 40).take 8) 23500 39 0 0 vQ00_48 = vQ00_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_40 : Nodes.pack (Q.drop 40) 23500 39 0 0 0 = vQ00_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ00_48 pQ00_40

private noncomputable def vQ00_32 : Nat :=
  fastBlock! Q 23500 39 0 0 32 8 vQ00_40

private theorem pQ00_32 :
    Nodes.pack ((Q.drop 32).take 8) 23500 39 0 0 vQ00_40 = vQ00_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_32 : Nodes.pack (Q.drop 32) 23500 39 0 0 0 = vQ00_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ00_40 pQ00_32

private noncomputable def vQ00_24 : Nat :=
  fastBlock! Q 23500 39 0 0 24 8 vQ00_32

private theorem pQ00_24 :
    Nodes.pack ((Q.drop 24).take 8) 23500 39 0 0 vQ00_32 = vQ00_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_24 : Nodes.pack (Q.drop 24) 23500 39 0 0 0 = vQ00_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ00_32 pQ00_24

private noncomputable def vQ00_16 : Nat :=
  fastBlock! Q 23500 39 0 0 16 8 vQ00_24

private theorem pQ00_16 :
    Nodes.pack ((Q.drop 16).take 8) 23500 39 0 0 vQ00_24 = vQ00_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_16 : Nodes.pack (Q.drop 16) 23500 39 0 0 0 = vQ00_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ00_24 pQ00_16

private noncomputable def vQ00_8 : Nat :=
  fastBlock! Q 23500 39 0 0 8 8 vQ00_16

private theorem pQ00_8 :
    Nodes.pack ((Q.drop 8).take 8) 23500 39 0 0 vQ00_16 = vQ00_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_8 : Nodes.pack (Q.drop 8) 23500 39 0 0 0 = vQ00_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ00_16 pQ00_8

private noncomputable def vQ00_0 : Nat :=
  fastBlock! Q 23500 39 0 0 0 8 vQ00_8

private theorem pQ00_0 :
    Nodes.pack (Q.take 8) 23500 39 0 0 vQ00_8 = vQ00_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ00_0 : Nodes.pack Q 23500 39 0 0 0 = vQ00_0 :=
  Nodes.first (count := 8) qQ00_8 pQ00_0

theorem verifyB00 : Nodes.widePack P 23500 39 0 0 0 = Nodes.widePack Q 23500 39 0 0 0 := by
  exact (Nodes.widePack_eq P 23500 39 0 0 0).trans
    (qP00_0.trans ((show vP00_0 = vQ00_0 from rfl).trans
      (qQ00_0.symm.trans (Nodes.widePack_eq Q 23500 39 0 0 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
