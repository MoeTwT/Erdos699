module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Taylor check at (0, 1) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP01_232 : Nat :=
  fastBlock! P 23500 38 0 1 232 1 0

private theorem qP01_232 : Nodes.pack (P.drop 232) 23500 38 0 1 0 = vP01_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP01_224 : Nat :=
  fastBlock! P 23500 38 0 1 224 8 vP01_232

private theorem pP01_224 :
    Nodes.pack ((P.drop 224).take 8) 23500 38 0 1 vP01_232 = vP01_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_224 : Nodes.pack (P.drop 224) 23500 38 0 1 0 = vP01_224 :=
  Nodes.suffix (start := 224) (count := 8) qP01_232 pP01_224

private noncomputable def vP01_216 : Nat :=
  fastBlock! P 23500 38 0 1 216 8 vP01_224

private theorem pP01_216 :
    Nodes.pack ((P.drop 216).take 8) 23500 38 0 1 vP01_224 = vP01_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_216 : Nodes.pack (P.drop 216) 23500 38 0 1 0 = vP01_216 :=
  Nodes.suffix (start := 216) (count := 8) qP01_224 pP01_216

private noncomputable def vP01_208 : Nat :=
  fastBlock! P 23500 38 0 1 208 8 vP01_216

private theorem pP01_208 :
    Nodes.pack ((P.drop 208).take 8) 23500 38 0 1 vP01_216 = vP01_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_208 : Nodes.pack (P.drop 208) 23500 38 0 1 0 = vP01_208 :=
  Nodes.suffix (start := 208) (count := 8) qP01_216 pP01_208

private noncomputable def vP01_200 : Nat :=
  fastBlock! P 23500 38 0 1 200 8 vP01_208

private theorem pP01_200 :
    Nodes.pack ((P.drop 200).take 8) 23500 38 0 1 vP01_208 = vP01_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_200 : Nodes.pack (P.drop 200) 23500 38 0 1 0 = vP01_200 :=
  Nodes.suffix (start := 200) (count := 8) qP01_208 pP01_200

private noncomputable def vP01_192 : Nat :=
  fastBlock! P 23500 38 0 1 192 8 vP01_200

private theorem pP01_192 :
    Nodes.pack ((P.drop 192).take 8) 23500 38 0 1 vP01_200 = vP01_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_192 : Nodes.pack (P.drop 192) 23500 38 0 1 0 = vP01_192 :=
  Nodes.suffix (start := 192) (count := 8) qP01_200 pP01_192

private noncomputable def vP01_184 : Nat :=
  fastBlock! P 23500 38 0 1 184 8 vP01_192

private theorem pP01_184 :
    Nodes.pack ((P.drop 184).take 8) 23500 38 0 1 vP01_192 = vP01_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_184 : Nodes.pack (P.drop 184) 23500 38 0 1 0 = vP01_184 :=
  Nodes.suffix (start := 184) (count := 8) qP01_192 pP01_184

private noncomputable def vP01_176 : Nat :=
  fastBlock! P 23500 38 0 1 176 8 vP01_184

private theorem pP01_176 :
    Nodes.pack ((P.drop 176).take 8) 23500 38 0 1 vP01_184 = vP01_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_176 : Nodes.pack (P.drop 176) 23500 38 0 1 0 = vP01_176 :=
  Nodes.suffix (start := 176) (count := 8) qP01_184 pP01_176

private noncomputable def vP01_168 : Nat :=
  fastBlock! P 23500 38 0 1 168 8 vP01_176

private theorem pP01_168 :
    Nodes.pack ((P.drop 168).take 8) 23500 38 0 1 vP01_176 = vP01_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_168 : Nodes.pack (P.drop 168) 23500 38 0 1 0 = vP01_168 :=
  Nodes.suffix (start := 168) (count := 8) qP01_176 pP01_168

private noncomputable def vP01_160 : Nat :=
  fastBlock! P 23500 38 0 1 160 8 vP01_168

private theorem pP01_160 :
    Nodes.pack ((P.drop 160).take 8) 23500 38 0 1 vP01_168 = vP01_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_160 : Nodes.pack (P.drop 160) 23500 38 0 1 0 = vP01_160 :=
  Nodes.suffix (start := 160) (count := 8) qP01_168 pP01_160

private noncomputable def vP01_152 : Nat :=
  fastBlock! P 23500 38 0 1 152 8 vP01_160

private theorem pP01_152 :
    Nodes.pack ((P.drop 152).take 8) 23500 38 0 1 vP01_160 = vP01_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_152 : Nodes.pack (P.drop 152) 23500 38 0 1 0 = vP01_152 :=
  Nodes.suffix (start := 152) (count := 8) qP01_160 pP01_152

private noncomputable def vP01_144 : Nat :=
  fastBlock! P 23500 38 0 1 144 8 vP01_152

private theorem pP01_144 :
    Nodes.pack ((P.drop 144).take 8) 23500 38 0 1 vP01_152 = vP01_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_144 : Nodes.pack (P.drop 144) 23500 38 0 1 0 = vP01_144 :=
  Nodes.suffix (start := 144) (count := 8) qP01_152 pP01_144

private noncomputable def vP01_136 : Nat :=
  fastBlock! P 23500 38 0 1 136 8 vP01_144

private theorem pP01_136 :
    Nodes.pack ((P.drop 136).take 8) 23500 38 0 1 vP01_144 = vP01_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_136 : Nodes.pack (P.drop 136) 23500 38 0 1 0 = vP01_136 :=
  Nodes.suffix (start := 136) (count := 8) qP01_144 pP01_136

private noncomputable def vP01_128 : Nat :=
  fastBlock! P 23500 38 0 1 128 8 vP01_136

private theorem pP01_128 :
    Nodes.pack ((P.drop 128).take 8) 23500 38 0 1 vP01_136 = vP01_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_128 : Nodes.pack (P.drop 128) 23500 38 0 1 0 = vP01_128 :=
  Nodes.suffix (start := 128) (count := 8) qP01_136 pP01_128

private noncomputable def vP01_120 : Nat :=
  fastBlock! P 23500 38 0 1 120 8 vP01_128

private theorem pP01_120 :
    Nodes.pack ((P.drop 120).take 8) 23500 38 0 1 vP01_128 = vP01_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_120 : Nodes.pack (P.drop 120) 23500 38 0 1 0 = vP01_120 :=
  Nodes.suffix (start := 120) (count := 8) qP01_128 pP01_120

private noncomputable def vP01_112 : Nat :=
  fastBlock! P 23500 38 0 1 112 8 vP01_120

private theorem pP01_112 :
    Nodes.pack ((P.drop 112).take 8) 23500 38 0 1 vP01_120 = vP01_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_112 : Nodes.pack (P.drop 112) 23500 38 0 1 0 = vP01_112 :=
  Nodes.suffix (start := 112) (count := 8) qP01_120 pP01_112

private noncomputable def vP01_104 : Nat :=
  fastBlock! P 23500 38 0 1 104 8 vP01_112

private theorem pP01_104 :
    Nodes.pack ((P.drop 104).take 8) 23500 38 0 1 vP01_112 = vP01_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_104 : Nodes.pack (P.drop 104) 23500 38 0 1 0 = vP01_104 :=
  Nodes.suffix (start := 104) (count := 8) qP01_112 pP01_104

private noncomputable def vP01_96 : Nat :=
  fastBlock! P 23500 38 0 1 96 8 vP01_104

private theorem pP01_96 :
    Nodes.pack ((P.drop 96).take 8) 23500 38 0 1 vP01_104 = vP01_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_96 : Nodes.pack (P.drop 96) 23500 38 0 1 0 = vP01_96 :=
  Nodes.suffix (start := 96) (count := 8) qP01_104 pP01_96

private noncomputable def vP01_88 : Nat :=
  fastBlock! P 23500 38 0 1 88 8 vP01_96

private theorem pP01_88 :
    Nodes.pack ((P.drop 88).take 8) 23500 38 0 1 vP01_96 = vP01_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_88 : Nodes.pack (P.drop 88) 23500 38 0 1 0 = vP01_88 :=
  Nodes.suffix (start := 88) (count := 8) qP01_96 pP01_88

private noncomputable def vP01_80 : Nat :=
  fastBlock! P 23500 38 0 1 80 8 vP01_88

private theorem pP01_80 :
    Nodes.pack ((P.drop 80).take 8) 23500 38 0 1 vP01_88 = vP01_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_80 : Nodes.pack (P.drop 80) 23500 38 0 1 0 = vP01_80 :=
  Nodes.suffix (start := 80) (count := 8) qP01_88 pP01_80

private noncomputable def vP01_72 : Nat :=
  fastBlock! P 23500 38 0 1 72 8 vP01_80

private theorem pP01_72 :
    Nodes.pack ((P.drop 72).take 8) 23500 38 0 1 vP01_80 = vP01_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_72 : Nodes.pack (P.drop 72) 23500 38 0 1 0 = vP01_72 :=
  Nodes.suffix (start := 72) (count := 8) qP01_80 pP01_72

private noncomputable def vP01_64 : Nat :=
  fastBlock! P 23500 38 0 1 64 8 vP01_72

private theorem pP01_64 :
    Nodes.pack ((P.drop 64).take 8) 23500 38 0 1 vP01_72 = vP01_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_64 : Nodes.pack (P.drop 64) 23500 38 0 1 0 = vP01_64 :=
  Nodes.suffix (start := 64) (count := 8) qP01_72 pP01_64

private noncomputable def vP01_56 : Nat :=
  fastBlock! P 23500 38 0 1 56 8 vP01_64

private theorem pP01_56 :
    Nodes.pack ((P.drop 56).take 8) 23500 38 0 1 vP01_64 = vP01_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_56 : Nodes.pack (P.drop 56) 23500 38 0 1 0 = vP01_56 :=
  Nodes.suffix (start := 56) (count := 8) qP01_64 pP01_56

private noncomputable def vP01_48 : Nat :=
  fastBlock! P 23500 38 0 1 48 8 vP01_56

private theorem pP01_48 :
    Nodes.pack ((P.drop 48).take 8) 23500 38 0 1 vP01_56 = vP01_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_48 : Nodes.pack (P.drop 48) 23500 38 0 1 0 = vP01_48 :=
  Nodes.suffix (start := 48) (count := 8) qP01_56 pP01_48

private noncomputable def vP01_40 : Nat :=
  fastBlock! P 23500 38 0 1 40 8 vP01_48

private theorem pP01_40 :
    Nodes.pack ((P.drop 40).take 8) 23500 38 0 1 vP01_48 = vP01_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_40 : Nodes.pack (P.drop 40) 23500 38 0 1 0 = vP01_40 :=
  Nodes.suffix (start := 40) (count := 8) qP01_48 pP01_40

private noncomputable def vP01_32 : Nat :=
  fastBlock! P 23500 38 0 1 32 8 vP01_40

private theorem pP01_32 :
    Nodes.pack ((P.drop 32).take 8) 23500 38 0 1 vP01_40 = vP01_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_32 : Nodes.pack (P.drop 32) 23500 38 0 1 0 = vP01_32 :=
  Nodes.suffix (start := 32) (count := 8) qP01_40 pP01_32

private noncomputable def vP01_24 : Nat :=
  fastBlock! P 23500 38 0 1 24 8 vP01_32

private theorem pP01_24 :
    Nodes.pack ((P.drop 24).take 8) 23500 38 0 1 vP01_32 = vP01_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_24 : Nodes.pack (P.drop 24) 23500 38 0 1 0 = vP01_24 :=
  Nodes.suffix (start := 24) (count := 8) qP01_32 pP01_24

private noncomputable def vP01_16 : Nat :=
  fastBlock! P 23500 38 0 1 16 8 vP01_24

private theorem pP01_16 :
    Nodes.pack ((P.drop 16).take 8) 23500 38 0 1 vP01_24 = vP01_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_16 : Nodes.pack (P.drop 16) 23500 38 0 1 0 = vP01_16 :=
  Nodes.suffix (start := 16) (count := 8) qP01_24 pP01_16

private noncomputable def vP01_8 : Nat :=
  fastBlock! P 23500 38 0 1 8 8 vP01_16

private theorem pP01_8 :
    Nodes.pack ((P.drop 8).take 8) 23500 38 0 1 vP01_16 = vP01_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_8 : Nodes.pack (P.drop 8) 23500 38 0 1 0 = vP01_8 :=
  Nodes.suffix (start := 8) (count := 8) qP01_16 pP01_8

private noncomputable def vP01_0 : Nat :=
  fastBlock! P 23500 38 0 1 0 8 vP01_8

private theorem pP01_0 :
    Nodes.pack (P.take 8) 23500 38 0 1 vP01_8 = vP01_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP01_0 : Nodes.pack P 23500 38 0 1 0 = vP01_0 :=
  Nodes.first (count := 8) qP01_8 pP01_0

private noncomputable def vQ01_232 : Nat :=
  fastBlock! Q 23500 38 0 1 232 1 0

private theorem qQ01_232 : Nodes.pack (Q.drop 232) 23500 38 0 1 0 = vQ01_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ01_224 : Nat :=
  fastBlock! Q 23500 38 0 1 224 8 vQ01_232

private theorem pQ01_224 :
    Nodes.pack ((Q.drop 224).take 8) 23500 38 0 1 vQ01_232 = vQ01_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_224 : Nodes.pack (Q.drop 224) 23500 38 0 1 0 = vQ01_224 :=
  Nodes.suffix (start := 224) (count := 8) qQ01_232 pQ01_224

private noncomputable def vQ01_216 : Nat :=
  fastBlock! Q 23500 38 0 1 216 8 vQ01_224

private theorem pQ01_216 :
    Nodes.pack ((Q.drop 216).take 8) 23500 38 0 1 vQ01_224 = vQ01_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_216 : Nodes.pack (Q.drop 216) 23500 38 0 1 0 = vQ01_216 :=
  Nodes.suffix (start := 216) (count := 8) qQ01_224 pQ01_216

private noncomputable def vQ01_208 : Nat :=
  fastBlock! Q 23500 38 0 1 208 8 vQ01_216

private theorem pQ01_208 :
    Nodes.pack ((Q.drop 208).take 8) 23500 38 0 1 vQ01_216 = vQ01_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_208 : Nodes.pack (Q.drop 208) 23500 38 0 1 0 = vQ01_208 :=
  Nodes.suffix (start := 208) (count := 8) qQ01_216 pQ01_208

private noncomputable def vQ01_200 : Nat :=
  fastBlock! Q 23500 38 0 1 200 8 vQ01_208

private theorem pQ01_200 :
    Nodes.pack ((Q.drop 200).take 8) 23500 38 0 1 vQ01_208 = vQ01_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_200 : Nodes.pack (Q.drop 200) 23500 38 0 1 0 = vQ01_200 :=
  Nodes.suffix (start := 200) (count := 8) qQ01_208 pQ01_200

private noncomputable def vQ01_192 : Nat :=
  fastBlock! Q 23500 38 0 1 192 8 vQ01_200

private theorem pQ01_192 :
    Nodes.pack ((Q.drop 192).take 8) 23500 38 0 1 vQ01_200 = vQ01_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_192 : Nodes.pack (Q.drop 192) 23500 38 0 1 0 = vQ01_192 :=
  Nodes.suffix (start := 192) (count := 8) qQ01_200 pQ01_192

private noncomputable def vQ01_184 : Nat :=
  fastBlock! Q 23500 38 0 1 184 8 vQ01_192

private theorem pQ01_184 :
    Nodes.pack ((Q.drop 184).take 8) 23500 38 0 1 vQ01_192 = vQ01_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_184 : Nodes.pack (Q.drop 184) 23500 38 0 1 0 = vQ01_184 :=
  Nodes.suffix (start := 184) (count := 8) qQ01_192 pQ01_184

private noncomputable def vQ01_176 : Nat :=
  fastBlock! Q 23500 38 0 1 176 8 vQ01_184

private theorem pQ01_176 :
    Nodes.pack ((Q.drop 176).take 8) 23500 38 0 1 vQ01_184 = vQ01_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_176 : Nodes.pack (Q.drop 176) 23500 38 0 1 0 = vQ01_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ01_184 pQ01_176

private noncomputable def vQ01_168 : Nat :=
  fastBlock! Q 23500 38 0 1 168 8 vQ01_176

private theorem pQ01_168 :
    Nodes.pack ((Q.drop 168).take 8) 23500 38 0 1 vQ01_176 = vQ01_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_168 : Nodes.pack (Q.drop 168) 23500 38 0 1 0 = vQ01_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ01_176 pQ01_168

private noncomputable def vQ01_160 : Nat :=
  fastBlock! Q 23500 38 0 1 160 8 vQ01_168

private theorem pQ01_160 :
    Nodes.pack ((Q.drop 160).take 8) 23500 38 0 1 vQ01_168 = vQ01_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_160 : Nodes.pack (Q.drop 160) 23500 38 0 1 0 = vQ01_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ01_168 pQ01_160

private noncomputable def vQ01_152 : Nat :=
  fastBlock! Q 23500 38 0 1 152 8 vQ01_160

private theorem pQ01_152 :
    Nodes.pack ((Q.drop 152).take 8) 23500 38 0 1 vQ01_160 = vQ01_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_152 : Nodes.pack (Q.drop 152) 23500 38 0 1 0 = vQ01_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ01_160 pQ01_152

private noncomputable def vQ01_144 : Nat :=
  fastBlock! Q 23500 38 0 1 144 8 vQ01_152

private theorem pQ01_144 :
    Nodes.pack ((Q.drop 144).take 8) 23500 38 0 1 vQ01_152 = vQ01_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_144 : Nodes.pack (Q.drop 144) 23500 38 0 1 0 = vQ01_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ01_152 pQ01_144

private noncomputable def vQ01_136 : Nat :=
  fastBlock! Q 23500 38 0 1 136 8 vQ01_144

private theorem pQ01_136 :
    Nodes.pack ((Q.drop 136).take 8) 23500 38 0 1 vQ01_144 = vQ01_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_136 : Nodes.pack (Q.drop 136) 23500 38 0 1 0 = vQ01_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ01_144 pQ01_136

private noncomputable def vQ01_128 : Nat :=
  fastBlock! Q 23500 38 0 1 128 8 vQ01_136

private theorem pQ01_128 :
    Nodes.pack ((Q.drop 128).take 8) 23500 38 0 1 vQ01_136 = vQ01_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_128 : Nodes.pack (Q.drop 128) 23500 38 0 1 0 = vQ01_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ01_136 pQ01_128

private noncomputable def vQ01_120 : Nat :=
  fastBlock! Q 23500 38 0 1 120 8 vQ01_128

private theorem pQ01_120 :
    Nodes.pack ((Q.drop 120).take 8) 23500 38 0 1 vQ01_128 = vQ01_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_120 : Nodes.pack (Q.drop 120) 23500 38 0 1 0 = vQ01_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ01_128 pQ01_120

private noncomputable def vQ01_112 : Nat :=
  fastBlock! Q 23500 38 0 1 112 8 vQ01_120

private theorem pQ01_112 :
    Nodes.pack ((Q.drop 112).take 8) 23500 38 0 1 vQ01_120 = vQ01_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_112 : Nodes.pack (Q.drop 112) 23500 38 0 1 0 = vQ01_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ01_120 pQ01_112

private noncomputable def vQ01_104 : Nat :=
  fastBlock! Q 23500 38 0 1 104 8 vQ01_112

private theorem pQ01_104 :
    Nodes.pack ((Q.drop 104).take 8) 23500 38 0 1 vQ01_112 = vQ01_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_104 : Nodes.pack (Q.drop 104) 23500 38 0 1 0 = vQ01_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ01_112 pQ01_104

private noncomputable def vQ01_96 : Nat :=
  fastBlock! Q 23500 38 0 1 96 8 vQ01_104

private theorem pQ01_96 :
    Nodes.pack ((Q.drop 96).take 8) 23500 38 0 1 vQ01_104 = vQ01_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_96 : Nodes.pack (Q.drop 96) 23500 38 0 1 0 = vQ01_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ01_104 pQ01_96

private noncomputable def vQ01_88 : Nat :=
  fastBlock! Q 23500 38 0 1 88 8 vQ01_96

private theorem pQ01_88 :
    Nodes.pack ((Q.drop 88).take 8) 23500 38 0 1 vQ01_96 = vQ01_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_88 : Nodes.pack (Q.drop 88) 23500 38 0 1 0 = vQ01_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ01_96 pQ01_88

private noncomputable def vQ01_80 : Nat :=
  fastBlock! Q 23500 38 0 1 80 8 vQ01_88

private theorem pQ01_80 :
    Nodes.pack ((Q.drop 80).take 8) 23500 38 0 1 vQ01_88 = vQ01_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_80 : Nodes.pack (Q.drop 80) 23500 38 0 1 0 = vQ01_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ01_88 pQ01_80

private noncomputable def vQ01_72 : Nat :=
  fastBlock! Q 23500 38 0 1 72 8 vQ01_80

private theorem pQ01_72 :
    Nodes.pack ((Q.drop 72).take 8) 23500 38 0 1 vQ01_80 = vQ01_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_72 : Nodes.pack (Q.drop 72) 23500 38 0 1 0 = vQ01_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ01_80 pQ01_72

private noncomputable def vQ01_64 : Nat :=
  fastBlock! Q 23500 38 0 1 64 8 vQ01_72

private theorem pQ01_64 :
    Nodes.pack ((Q.drop 64).take 8) 23500 38 0 1 vQ01_72 = vQ01_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_64 : Nodes.pack (Q.drop 64) 23500 38 0 1 0 = vQ01_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ01_72 pQ01_64

private noncomputable def vQ01_56 : Nat :=
  fastBlock! Q 23500 38 0 1 56 8 vQ01_64

private theorem pQ01_56 :
    Nodes.pack ((Q.drop 56).take 8) 23500 38 0 1 vQ01_64 = vQ01_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_56 : Nodes.pack (Q.drop 56) 23500 38 0 1 0 = vQ01_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ01_64 pQ01_56

private noncomputable def vQ01_48 : Nat :=
  fastBlock! Q 23500 38 0 1 48 8 vQ01_56

private theorem pQ01_48 :
    Nodes.pack ((Q.drop 48).take 8) 23500 38 0 1 vQ01_56 = vQ01_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_48 : Nodes.pack (Q.drop 48) 23500 38 0 1 0 = vQ01_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ01_56 pQ01_48

private noncomputable def vQ01_40 : Nat :=
  fastBlock! Q 23500 38 0 1 40 8 vQ01_48

private theorem pQ01_40 :
    Nodes.pack ((Q.drop 40).take 8) 23500 38 0 1 vQ01_48 = vQ01_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_40 : Nodes.pack (Q.drop 40) 23500 38 0 1 0 = vQ01_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ01_48 pQ01_40

private noncomputable def vQ01_32 : Nat :=
  fastBlock! Q 23500 38 0 1 32 8 vQ01_40

private theorem pQ01_32 :
    Nodes.pack ((Q.drop 32).take 8) 23500 38 0 1 vQ01_40 = vQ01_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_32 : Nodes.pack (Q.drop 32) 23500 38 0 1 0 = vQ01_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ01_40 pQ01_32

private noncomputable def vQ01_24 : Nat :=
  fastBlock! Q 23500 38 0 1 24 8 vQ01_32

private theorem pQ01_24 :
    Nodes.pack ((Q.drop 24).take 8) 23500 38 0 1 vQ01_32 = vQ01_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_24 : Nodes.pack (Q.drop 24) 23500 38 0 1 0 = vQ01_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ01_32 pQ01_24

private noncomputable def vQ01_16 : Nat :=
  fastBlock! Q 23500 38 0 1 16 8 vQ01_24

private theorem pQ01_16 :
    Nodes.pack ((Q.drop 16).take 8) 23500 38 0 1 vQ01_24 = vQ01_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_16 : Nodes.pack (Q.drop 16) 23500 38 0 1 0 = vQ01_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ01_24 pQ01_16

private noncomputable def vQ01_8 : Nat :=
  fastBlock! Q 23500 38 0 1 8 8 vQ01_16

private theorem pQ01_8 :
    Nodes.pack ((Q.drop 8).take 8) 23500 38 0 1 vQ01_16 = vQ01_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_8 : Nodes.pack (Q.drop 8) 23500 38 0 1 0 = vQ01_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ01_16 pQ01_8

private noncomputable def vQ01_0 : Nat :=
  fastBlock! Q 23500 38 0 1 0 8 vQ01_8

private theorem pQ01_0 :
    Nodes.pack (Q.take 8) 23500 38 0 1 vQ01_8 = vQ01_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ01_0 : Nodes.pack Q 23500 38 0 1 0 = vQ01_0 :=
  Nodes.first (count := 8) qQ01_8 pQ01_0

theorem verifyB01 : Nodes.widePack P 23500 38 0 1 0 = Nodes.widePack Q 23500 38 0 1 0 := by
  exact (Nodes.widePack_eq P 23500 38 0 1 0).trans
    (qP01_0.trans ((show vP01_0 = vQ01_0 from rfl).trans
      (qQ01_0.symm.trans (Nodes.widePack_eq Q 23500 38 0 1 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
