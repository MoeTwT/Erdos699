module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Taylor check at (2, 4) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP24_232 : Nat :=
  fastBlock! P 23500 41 2 4 232 1 0

private theorem qP24_232 : Nodes.pack (P.drop 232) 23500 41 2 4 0 = vP24_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP24_224 : Nat :=
  fastBlock! P 23500 41 2 4 224 8 vP24_232

private theorem pP24_224 :
    Nodes.pack ((P.drop 224).take 8) 23500 41 2 4 vP24_232 = vP24_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_224 : Nodes.pack (P.drop 224) 23500 41 2 4 0 = vP24_224 :=
  Nodes.suffix (start := 224) (count := 8) qP24_232 pP24_224

private noncomputable def vP24_216 : Nat :=
  fastBlock! P 23500 41 2 4 216 8 vP24_224

private theorem pP24_216 :
    Nodes.pack ((P.drop 216).take 8) 23500 41 2 4 vP24_224 = vP24_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_216 : Nodes.pack (P.drop 216) 23500 41 2 4 0 = vP24_216 :=
  Nodes.suffix (start := 216) (count := 8) qP24_224 pP24_216

private noncomputable def vP24_208 : Nat :=
  fastBlock! P 23500 41 2 4 208 8 vP24_216

private theorem pP24_208 :
    Nodes.pack ((P.drop 208).take 8) 23500 41 2 4 vP24_216 = vP24_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_208 : Nodes.pack (P.drop 208) 23500 41 2 4 0 = vP24_208 :=
  Nodes.suffix (start := 208) (count := 8) qP24_216 pP24_208

private noncomputable def vP24_200 : Nat :=
  fastBlock! P 23500 41 2 4 200 8 vP24_208

private theorem pP24_200 :
    Nodes.pack ((P.drop 200).take 8) 23500 41 2 4 vP24_208 = vP24_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_200 : Nodes.pack (P.drop 200) 23500 41 2 4 0 = vP24_200 :=
  Nodes.suffix (start := 200) (count := 8) qP24_208 pP24_200

private noncomputable def vP24_192 : Nat :=
  fastBlock! P 23500 41 2 4 192 8 vP24_200

private theorem pP24_192 :
    Nodes.pack ((P.drop 192).take 8) 23500 41 2 4 vP24_200 = vP24_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_192 : Nodes.pack (P.drop 192) 23500 41 2 4 0 = vP24_192 :=
  Nodes.suffix (start := 192) (count := 8) qP24_200 pP24_192

private noncomputable def vP24_184 : Nat :=
  fastBlock! P 23500 41 2 4 184 8 vP24_192

private theorem pP24_184 :
    Nodes.pack ((P.drop 184).take 8) 23500 41 2 4 vP24_192 = vP24_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_184 : Nodes.pack (P.drop 184) 23500 41 2 4 0 = vP24_184 :=
  Nodes.suffix (start := 184) (count := 8) qP24_192 pP24_184

private noncomputable def vP24_176 : Nat :=
  fastBlock! P 23500 41 2 4 176 8 vP24_184

private theorem pP24_176 :
    Nodes.pack ((P.drop 176).take 8) 23500 41 2 4 vP24_184 = vP24_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_176 : Nodes.pack (P.drop 176) 23500 41 2 4 0 = vP24_176 :=
  Nodes.suffix (start := 176) (count := 8) qP24_184 pP24_176

private noncomputable def vP24_168 : Nat :=
  fastBlock! P 23500 41 2 4 168 8 vP24_176

private theorem pP24_168 :
    Nodes.pack ((P.drop 168).take 8) 23500 41 2 4 vP24_176 = vP24_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_168 : Nodes.pack (P.drop 168) 23500 41 2 4 0 = vP24_168 :=
  Nodes.suffix (start := 168) (count := 8) qP24_176 pP24_168

private noncomputable def vP24_160 : Nat :=
  fastBlock! P 23500 41 2 4 160 8 vP24_168

private theorem pP24_160 :
    Nodes.pack ((P.drop 160).take 8) 23500 41 2 4 vP24_168 = vP24_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_160 : Nodes.pack (P.drop 160) 23500 41 2 4 0 = vP24_160 :=
  Nodes.suffix (start := 160) (count := 8) qP24_168 pP24_160

private noncomputable def vP24_152 : Nat :=
  fastBlock! P 23500 41 2 4 152 8 vP24_160

private theorem pP24_152 :
    Nodes.pack ((P.drop 152).take 8) 23500 41 2 4 vP24_160 = vP24_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_152 : Nodes.pack (P.drop 152) 23500 41 2 4 0 = vP24_152 :=
  Nodes.suffix (start := 152) (count := 8) qP24_160 pP24_152

private noncomputable def vP24_144 : Nat :=
  fastBlock! P 23500 41 2 4 144 8 vP24_152

private theorem pP24_144 :
    Nodes.pack ((P.drop 144).take 8) 23500 41 2 4 vP24_152 = vP24_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_144 : Nodes.pack (P.drop 144) 23500 41 2 4 0 = vP24_144 :=
  Nodes.suffix (start := 144) (count := 8) qP24_152 pP24_144

private noncomputable def vP24_136 : Nat :=
  fastBlock! P 23500 41 2 4 136 8 vP24_144

private theorem pP24_136 :
    Nodes.pack ((P.drop 136).take 8) 23500 41 2 4 vP24_144 = vP24_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_136 : Nodes.pack (P.drop 136) 23500 41 2 4 0 = vP24_136 :=
  Nodes.suffix (start := 136) (count := 8) qP24_144 pP24_136

private noncomputable def vP24_128 : Nat :=
  fastBlock! P 23500 41 2 4 128 8 vP24_136

private theorem pP24_128 :
    Nodes.pack ((P.drop 128).take 8) 23500 41 2 4 vP24_136 = vP24_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_128 : Nodes.pack (P.drop 128) 23500 41 2 4 0 = vP24_128 :=
  Nodes.suffix (start := 128) (count := 8) qP24_136 pP24_128

private noncomputable def vP24_120 : Nat :=
  fastBlock! P 23500 41 2 4 120 8 vP24_128

private theorem pP24_120 :
    Nodes.pack ((P.drop 120).take 8) 23500 41 2 4 vP24_128 = vP24_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_120 : Nodes.pack (P.drop 120) 23500 41 2 4 0 = vP24_120 :=
  Nodes.suffix (start := 120) (count := 8) qP24_128 pP24_120

private noncomputable def vP24_112 : Nat :=
  fastBlock! P 23500 41 2 4 112 8 vP24_120

private theorem pP24_112 :
    Nodes.pack ((P.drop 112).take 8) 23500 41 2 4 vP24_120 = vP24_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_112 : Nodes.pack (P.drop 112) 23500 41 2 4 0 = vP24_112 :=
  Nodes.suffix (start := 112) (count := 8) qP24_120 pP24_112

private noncomputable def vP24_104 : Nat :=
  fastBlock! P 23500 41 2 4 104 8 vP24_112

private theorem pP24_104 :
    Nodes.pack ((P.drop 104).take 8) 23500 41 2 4 vP24_112 = vP24_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_104 : Nodes.pack (P.drop 104) 23500 41 2 4 0 = vP24_104 :=
  Nodes.suffix (start := 104) (count := 8) qP24_112 pP24_104

private noncomputable def vP24_96 : Nat :=
  fastBlock! P 23500 41 2 4 96 8 vP24_104

private theorem pP24_96 :
    Nodes.pack ((P.drop 96).take 8) 23500 41 2 4 vP24_104 = vP24_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_96 : Nodes.pack (P.drop 96) 23500 41 2 4 0 = vP24_96 :=
  Nodes.suffix (start := 96) (count := 8) qP24_104 pP24_96

private noncomputable def vP24_88 : Nat :=
  fastBlock! P 23500 41 2 4 88 8 vP24_96

private theorem pP24_88 :
    Nodes.pack ((P.drop 88).take 8) 23500 41 2 4 vP24_96 = vP24_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_88 : Nodes.pack (P.drop 88) 23500 41 2 4 0 = vP24_88 :=
  Nodes.suffix (start := 88) (count := 8) qP24_96 pP24_88

private noncomputable def vP24_80 : Nat :=
  fastBlock! P 23500 41 2 4 80 8 vP24_88

private theorem pP24_80 :
    Nodes.pack ((P.drop 80).take 8) 23500 41 2 4 vP24_88 = vP24_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_80 : Nodes.pack (P.drop 80) 23500 41 2 4 0 = vP24_80 :=
  Nodes.suffix (start := 80) (count := 8) qP24_88 pP24_80

private noncomputable def vP24_72 : Nat :=
  fastBlock! P 23500 41 2 4 72 8 vP24_80

private theorem pP24_72 :
    Nodes.pack ((P.drop 72).take 8) 23500 41 2 4 vP24_80 = vP24_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_72 : Nodes.pack (P.drop 72) 23500 41 2 4 0 = vP24_72 :=
  Nodes.suffix (start := 72) (count := 8) qP24_80 pP24_72

private noncomputable def vP24_64 : Nat :=
  fastBlock! P 23500 41 2 4 64 8 vP24_72

private theorem pP24_64 :
    Nodes.pack ((P.drop 64).take 8) 23500 41 2 4 vP24_72 = vP24_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_64 : Nodes.pack (P.drop 64) 23500 41 2 4 0 = vP24_64 :=
  Nodes.suffix (start := 64) (count := 8) qP24_72 pP24_64

private noncomputable def vP24_56 : Nat :=
  fastBlock! P 23500 41 2 4 56 8 vP24_64

private theorem pP24_56 :
    Nodes.pack ((P.drop 56).take 8) 23500 41 2 4 vP24_64 = vP24_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_56 : Nodes.pack (P.drop 56) 23500 41 2 4 0 = vP24_56 :=
  Nodes.suffix (start := 56) (count := 8) qP24_64 pP24_56

private noncomputable def vP24_48 : Nat :=
  fastBlock! P 23500 41 2 4 48 8 vP24_56

private theorem pP24_48 :
    Nodes.pack ((P.drop 48).take 8) 23500 41 2 4 vP24_56 = vP24_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_48 : Nodes.pack (P.drop 48) 23500 41 2 4 0 = vP24_48 :=
  Nodes.suffix (start := 48) (count := 8) qP24_56 pP24_48

private noncomputable def vP24_40 : Nat :=
  fastBlock! P 23500 41 2 4 40 8 vP24_48

private theorem pP24_40 :
    Nodes.pack ((P.drop 40).take 8) 23500 41 2 4 vP24_48 = vP24_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_40 : Nodes.pack (P.drop 40) 23500 41 2 4 0 = vP24_40 :=
  Nodes.suffix (start := 40) (count := 8) qP24_48 pP24_40

private noncomputable def vP24_32 : Nat :=
  fastBlock! P 23500 41 2 4 32 8 vP24_40

private theorem pP24_32 :
    Nodes.pack ((P.drop 32).take 8) 23500 41 2 4 vP24_40 = vP24_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_32 : Nodes.pack (P.drop 32) 23500 41 2 4 0 = vP24_32 :=
  Nodes.suffix (start := 32) (count := 8) qP24_40 pP24_32

private noncomputable def vP24_24 : Nat :=
  fastBlock! P 23500 41 2 4 24 8 vP24_32

private theorem pP24_24 :
    Nodes.pack ((P.drop 24).take 8) 23500 41 2 4 vP24_32 = vP24_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_24 : Nodes.pack (P.drop 24) 23500 41 2 4 0 = vP24_24 :=
  Nodes.suffix (start := 24) (count := 8) qP24_32 pP24_24

private noncomputable def vP24_16 : Nat :=
  fastBlock! P 23500 41 2 4 16 8 vP24_24

private theorem pP24_16 :
    Nodes.pack ((P.drop 16).take 8) 23500 41 2 4 vP24_24 = vP24_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_16 : Nodes.pack (P.drop 16) 23500 41 2 4 0 = vP24_16 :=
  Nodes.suffix (start := 16) (count := 8) qP24_24 pP24_16

private noncomputable def vP24_8 : Nat :=
  fastBlock! P 23500 41 2 4 8 8 vP24_16

private theorem pP24_8 :
    Nodes.pack ((P.drop 8).take 8) 23500 41 2 4 vP24_16 = vP24_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_8 : Nodes.pack (P.drop 8) 23500 41 2 4 0 = vP24_8 :=
  Nodes.suffix (start := 8) (count := 8) qP24_16 pP24_8

private noncomputable def vP24_0 : Nat :=
  fastBlock! P 23500 41 2 4 0 8 vP24_8

private theorem pP24_0 :
    Nodes.pack (P.take 8) 23500 41 2 4 vP24_8 = vP24_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_0 : Nodes.pack P 23500 41 2 4 0 = vP24_0 :=
  Nodes.first (count := 8) qP24_8 pP24_0

private noncomputable def vQ24_232 : Nat :=
  fastBlock! Q 23500 41 2 4 232 1 0

private theorem qQ24_232 : Nodes.pack (Q.drop 232) 23500 41 2 4 0 = vQ24_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ24_224 : Nat :=
  fastBlock! Q 23500 41 2 4 224 8 vQ24_232

private theorem pQ24_224 :
    Nodes.pack ((Q.drop 224).take 8) 23500 41 2 4 vQ24_232 = vQ24_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_224 : Nodes.pack (Q.drop 224) 23500 41 2 4 0 = vQ24_224 :=
  Nodes.suffix (start := 224) (count := 8) qQ24_232 pQ24_224

private noncomputable def vQ24_216 : Nat :=
  fastBlock! Q 23500 41 2 4 216 8 vQ24_224

private theorem pQ24_216 :
    Nodes.pack ((Q.drop 216).take 8) 23500 41 2 4 vQ24_224 = vQ24_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_216 : Nodes.pack (Q.drop 216) 23500 41 2 4 0 = vQ24_216 :=
  Nodes.suffix (start := 216) (count := 8) qQ24_224 pQ24_216

private noncomputable def vQ24_208 : Nat :=
  fastBlock! Q 23500 41 2 4 208 8 vQ24_216

private theorem pQ24_208 :
    Nodes.pack ((Q.drop 208).take 8) 23500 41 2 4 vQ24_216 = vQ24_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_208 : Nodes.pack (Q.drop 208) 23500 41 2 4 0 = vQ24_208 :=
  Nodes.suffix (start := 208) (count := 8) qQ24_216 pQ24_208

private noncomputable def vQ24_200 : Nat :=
  fastBlock! Q 23500 41 2 4 200 8 vQ24_208

private theorem pQ24_200 :
    Nodes.pack ((Q.drop 200).take 8) 23500 41 2 4 vQ24_208 = vQ24_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_200 : Nodes.pack (Q.drop 200) 23500 41 2 4 0 = vQ24_200 :=
  Nodes.suffix (start := 200) (count := 8) qQ24_208 pQ24_200

private noncomputable def vQ24_192 : Nat :=
  fastBlock! Q 23500 41 2 4 192 8 vQ24_200

private theorem pQ24_192 :
    Nodes.pack ((Q.drop 192).take 8) 23500 41 2 4 vQ24_200 = vQ24_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_192 : Nodes.pack (Q.drop 192) 23500 41 2 4 0 = vQ24_192 :=
  Nodes.suffix (start := 192) (count := 8) qQ24_200 pQ24_192

private noncomputable def vQ24_184 : Nat :=
  fastBlock! Q 23500 41 2 4 184 8 vQ24_192

private theorem pQ24_184 :
    Nodes.pack ((Q.drop 184).take 8) 23500 41 2 4 vQ24_192 = vQ24_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_184 : Nodes.pack (Q.drop 184) 23500 41 2 4 0 = vQ24_184 :=
  Nodes.suffix (start := 184) (count := 8) qQ24_192 pQ24_184

private noncomputable def vQ24_176 : Nat :=
  fastBlock! Q 23500 41 2 4 176 8 vQ24_184

private theorem pQ24_176 :
    Nodes.pack ((Q.drop 176).take 8) 23500 41 2 4 vQ24_184 = vQ24_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_176 : Nodes.pack (Q.drop 176) 23500 41 2 4 0 = vQ24_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ24_184 pQ24_176

private noncomputable def vQ24_168 : Nat :=
  fastBlock! Q 23500 41 2 4 168 8 vQ24_176

private theorem pQ24_168 :
    Nodes.pack ((Q.drop 168).take 8) 23500 41 2 4 vQ24_176 = vQ24_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_168 : Nodes.pack (Q.drop 168) 23500 41 2 4 0 = vQ24_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ24_176 pQ24_168

private noncomputable def vQ24_160 : Nat :=
  fastBlock! Q 23500 41 2 4 160 8 vQ24_168

private theorem pQ24_160 :
    Nodes.pack ((Q.drop 160).take 8) 23500 41 2 4 vQ24_168 = vQ24_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_160 : Nodes.pack (Q.drop 160) 23500 41 2 4 0 = vQ24_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ24_168 pQ24_160

private noncomputable def vQ24_152 : Nat :=
  fastBlock! Q 23500 41 2 4 152 8 vQ24_160

private theorem pQ24_152 :
    Nodes.pack ((Q.drop 152).take 8) 23500 41 2 4 vQ24_160 = vQ24_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_152 : Nodes.pack (Q.drop 152) 23500 41 2 4 0 = vQ24_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ24_160 pQ24_152

private noncomputable def vQ24_144 : Nat :=
  fastBlock! Q 23500 41 2 4 144 8 vQ24_152

private theorem pQ24_144 :
    Nodes.pack ((Q.drop 144).take 8) 23500 41 2 4 vQ24_152 = vQ24_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_144 : Nodes.pack (Q.drop 144) 23500 41 2 4 0 = vQ24_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ24_152 pQ24_144

private noncomputable def vQ24_136 : Nat :=
  fastBlock! Q 23500 41 2 4 136 8 vQ24_144

private theorem pQ24_136 :
    Nodes.pack ((Q.drop 136).take 8) 23500 41 2 4 vQ24_144 = vQ24_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_136 : Nodes.pack (Q.drop 136) 23500 41 2 4 0 = vQ24_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ24_144 pQ24_136

private noncomputable def vQ24_128 : Nat :=
  fastBlock! Q 23500 41 2 4 128 8 vQ24_136

private theorem pQ24_128 :
    Nodes.pack ((Q.drop 128).take 8) 23500 41 2 4 vQ24_136 = vQ24_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_128 : Nodes.pack (Q.drop 128) 23500 41 2 4 0 = vQ24_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ24_136 pQ24_128

private noncomputable def vQ24_120 : Nat :=
  fastBlock! Q 23500 41 2 4 120 8 vQ24_128

private theorem pQ24_120 :
    Nodes.pack ((Q.drop 120).take 8) 23500 41 2 4 vQ24_128 = vQ24_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_120 : Nodes.pack (Q.drop 120) 23500 41 2 4 0 = vQ24_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ24_128 pQ24_120

private noncomputable def vQ24_112 : Nat :=
  fastBlock! Q 23500 41 2 4 112 8 vQ24_120

private theorem pQ24_112 :
    Nodes.pack ((Q.drop 112).take 8) 23500 41 2 4 vQ24_120 = vQ24_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_112 : Nodes.pack (Q.drop 112) 23500 41 2 4 0 = vQ24_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ24_120 pQ24_112

private noncomputable def vQ24_104 : Nat :=
  fastBlock! Q 23500 41 2 4 104 8 vQ24_112

private theorem pQ24_104 :
    Nodes.pack ((Q.drop 104).take 8) 23500 41 2 4 vQ24_112 = vQ24_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_104 : Nodes.pack (Q.drop 104) 23500 41 2 4 0 = vQ24_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ24_112 pQ24_104

private noncomputable def vQ24_96 : Nat :=
  fastBlock! Q 23500 41 2 4 96 8 vQ24_104

private theorem pQ24_96 :
    Nodes.pack ((Q.drop 96).take 8) 23500 41 2 4 vQ24_104 = vQ24_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_96 : Nodes.pack (Q.drop 96) 23500 41 2 4 0 = vQ24_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ24_104 pQ24_96

private noncomputable def vQ24_88 : Nat :=
  fastBlock! Q 23500 41 2 4 88 8 vQ24_96

private theorem pQ24_88 :
    Nodes.pack ((Q.drop 88).take 8) 23500 41 2 4 vQ24_96 = vQ24_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_88 : Nodes.pack (Q.drop 88) 23500 41 2 4 0 = vQ24_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ24_96 pQ24_88

private noncomputable def vQ24_80 : Nat :=
  fastBlock! Q 23500 41 2 4 80 8 vQ24_88

private theorem pQ24_80 :
    Nodes.pack ((Q.drop 80).take 8) 23500 41 2 4 vQ24_88 = vQ24_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_80 : Nodes.pack (Q.drop 80) 23500 41 2 4 0 = vQ24_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ24_88 pQ24_80

private noncomputable def vQ24_72 : Nat :=
  fastBlock! Q 23500 41 2 4 72 8 vQ24_80

private theorem pQ24_72 :
    Nodes.pack ((Q.drop 72).take 8) 23500 41 2 4 vQ24_80 = vQ24_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_72 : Nodes.pack (Q.drop 72) 23500 41 2 4 0 = vQ24_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ24_80 pQ24_72

private noncomputable def vQ24_64 : Nat :=
  fastBlock! Q 23500 41 2 4 64 8 vQ24_72

private theorem pQ24_64 :
    Nodes.pack ((Q.drop 64).take 8) 23500 41 2 4 vQ24_72 = vQ24_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_64 : Nodes.pack (Q.drop 64) 23500 41 2 4 0 = vQ24_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ24_72 pQ24_64

private noncomputable def vQ24_56 : Nat :=
  fastBlock! Q 23500 41 2 4 56 8 vQ24_64

private theorem pQ24_56 :
    Nodes.pack ((Q.drop 56).take 8) 23500 41 2 4 vQ24_64 = vQ24_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_56 : Nodes.pack (Q.drop 56) 23500 41 2 4 0 = vQ24_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ24_64 pQ24_56

private noncomputable def vQ24_48 : Nat :=
  fastBlock! Q 23500 41 2 4 48 8 vQ24_56

private theorem pQ24_48 :
    Nodes.pack ((Q.drop 48).take 8) 23500 41 2 4 vQ24_56 = vQ24_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_48 : Nodes.pack (Q.drop 48) 23500 41 2 4 0 = vQ24_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ24_56 pQ24_48

private noncomputable def vQ24_40 : Nat :=
  fastBlock! Q 23500 41 2 4 40 8 vQ24_48

private theorem pQ24_40 :
    Nodes.pack ((Q.drop 40).take 8) 23500 41 2 4 vQ24_48 = vQ24_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_40 : Nodes.pack (Q.drop 40) 23500 41 2 4 0 = vQ24_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ24_48 pQ24_40

private noncomputable def vQ24_32 : Nat :=
  fastBlock! Q 23500 41 2 4 32 8 vQ24_40

private theorem pQ24_32 :
    Nodes.pack ((Q.drop 32).take 8) 23500 41 2 4 vQ24_40 = vQ24_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_32 : Nodes.pack (Q.drop 32) 23500 41 2 4 0 = vQ24_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ24_40 pQ24_32

private noncomputable def vQ24_24 : Nat :=
  fastBlock! Q 23500 41 2 4 24 8 vQ24_32

private theorem pQ24_24 :
    Nodes.pack ((Q.drop 24).take 8) 23500 41 2 4 vQ24_32 = vQ24_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_24 : Nodes.pack (Q.drop 24) 23500 41 2 4 0 = vQ24_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ24_32 pQ24_24

private noncomputable def vQ24_16 : Nat :=
  fastBlock! Q 23500 41 2 4 16 8 vQ24_24

private theorem pQ24_16 :
    Nodes.pack ((Q.drop 16).take 8) 23500 41 2 4 vQ24_24 = vQ24_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_16 : Nodes.pack (Q.drop 16) 23500 41 2 4 0 = vQ24_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ24_24 pQ24_16

private noncomputable def vQ24_8 : Nat :=
  fastBlock! Q 23500 41 2 4 8 8 vQ24_16

private theorem pQ24_8 :
    Nodes.pack ((Q.drop 8).take 8) 23500 41 2 4 vQ24_16 = vQ24_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_8 : Nodes.pack (Q.drop 8) 23500 41 2 4 0 = vQ24_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ24_16 pQ24_8

private noncomputable def vQ24_0 : Nat :=
  fastBlock! Q 23500 41 2 4 0 8 vQ24_8

private theorem pQ24_0 :
    Nodes.pack (Q.take 8) 23500 41 2 4 vQ24_8 = vQ24_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_0 : Nodes.pack Q 23500 41 2 4 0 = vQ24_0 :=
  Nodes.first (count := 8) qQ24_8 pQ24_0

theorem verifyB24 : Nodes.widePack P 23500 41 2 4 0 = Nodes.widePack Q 23500 41 2 4 0 := by
  exact (Nodes.widePack_eq P 23500 41 2 4 0).trans
    (qP24_0.trans ((show vP24_0 = vQ24_0 from rfl).trans
      (qQ24_0.symm.trans (Nodes.widePack_eq Q 23500 41 2 4 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
