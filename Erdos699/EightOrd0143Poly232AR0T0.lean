module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232AData

/-!
# Taylor check at (0, 0) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL00_232 : Nat :=
  fastBlock! L 23500 39 0 0 232 1 0

private theorem qL00_232 : Nodes.pack (L.drop 232) 23500 39 0 0 0 = vL00_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL00_224 : Nat :=
  fastBlock! L 23500 39 0 0 224 8 vL00_232

private theorem pL00_224 :
    Nodes.pack ((L.drop 224).take 8) 23500 39 0 0 vL00_232 = vL00_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_224 : Nodes.pack (L.drop 224) 23500 39 0 0 0 = vL00_224 :=
  Nodes.suffix (start := 224) (count := 8) qL00_232 pL00_224

private noncomputable def vL00_216 : Nat :=
  fastBlock! L 23500 39 0 0 216 8 vL00_224

private theorem pL00_216 :
    Nodes.pack ((L.drop 216).take 8) 23500 39 0 0 vL00_224 = vL00_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_216 : Nodes.pack (L.drop 216) 23500 39 0 0 0 = vL00_216 :=
  Nodes.suffix (start := 216) (count := 8) qL00_224 pL00_216

private noncomputable def vL00_208 : Nat :=
  fastBlock! L 23500 39 0 0 208 8 vL00_216

private theorem pL00_208 :
    Nodes.pack ((L.drop 208).take 8) 23500 39 0 0 vL00_216 = vL00_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_208 : Nodes.pack (L.drop 208) 23500 39 0 0 0 = vL00_208 :=
  Nodes.suffix (start := 208) (count := 8) qL00_216 pL00_208

private noncomputable def vL00_200 : Nat :=
  fastBlock! L 23500 39 0 0 200 8 vL00_208

private theorem pL00_200 :
    Nodes.pack ((L.drop 200).take 8) 23500 39 0 0 vL00_208 = vL00_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_200 : Nodes.pack (L.drop 200) 23500 39 0 0 0 = vL00_200 :=
  Nodes.suffix (start := 200) (count := 8) qL00_208 pL00_200

private noncomputable def vL00_192 : Nat :=
  fastBlock! L 23500 39 0 0 192 8 vL00_200

private theorem pL00_192 :
    Nodes.pack ((L.drop 192).take 8) 23500 39 0 0 vL00_200 = vL00_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_192 : Nodes.pack (L.drop 192) 23500 39 0 0 0 = vL00_192 :=
  Nodes.suffix (start := 192) (count := 8) qL00_200 pL00_192

private noncomputable def vL00_184 : Nat :=
  fastBlock! L 23500 39 0 0 184 8 vL00_192

private theorem pL00_184 :
    Nodes.pack ((L.drop 184).take 8) 23500 39 0 0 vL00_192 = vL00_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_184 : Nodes.pack (L.drop 184) 23500 39 0 0 0 = vL00_184 :=
  Nodes.suffix (start := 184) (count := 8) qL00_192 pL00_184

private noncomputable def vL00_176 : Nat :=
  fastBlock! L 23500 39 0 0 176 8 vL00_184

private theorem pL00_176 :
    Nodes.pack ((L.drop 176).take 8) 23500 39 0 0 vL00_184 = vL00_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_176 : Nodes.pack (L.drop 176) 23500 39 0 0 0 = vL00_176 :=
  Nodes.suffix (start := 176) (count := 8) qL00_184 pL00_176

private noncomputable def vL00_168 : Nat :=
  fastBlock! L 23500 39 0 0 168 8 vL00_176

private theorem pL00_168 :
    Nodes.pack ((L.drop 168).take 8) 23500 39 0 0 vL00_176 = vL00_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_168 : Nodes.pack (L.drop 168) 23500 39 0 0 0 = vL00_168 :=
  Nodes.suffix (start := 168) (count := 8) qL00_176 pL00_168

private noncomputable def vL00_160 : Nat :=
  fastBlock! L 23500 39 0 0 160 8 vL00_168

private theorem pL00_160 :
    Nodes.pack ((L.drop 160).take 8) 23500 39 0 0 vL00_168 = vL00_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_160 : Nodes.pack (L.drop 160) 23500 39 0 0 0 = vL00_160 :=
  Nodes.suffix (start := 160) (count := 8) qL00_168 pL00_160

private noncomputable def vL00_152 : Nat :=
  fastBlock! L 23500 39 0 0 152 8 vL00_160

private theorem pL00_152 :
    Nodes.pack ((L.drop 152).take 8) 23500 39 0 0 vL00_160 = vL00_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_152 : Nodes.pack (L.drop 152) 23500 39 0 0 0 = vL00_152 :=
  Nodes.suffix (start := 152) (count := 8) qL00_160 pL00_152

private noncomputable def vL00_144 : Nat :=
  fastBlock! L 23500 39 0 0 144 8 vL00_152

private theorem pL00_144 :
    Nodes.pack ((L.drop 144).take 8) 23500 39 0 0 vL00_152 = vL00_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_144 : Nodes.pack (L.drop 144) 23500 39 0 0 0 = vL00_144 :=
  Nodes.suffix (start := 144) (count := 8) qL00_152 pL00_144

private noncomputable def vL00_136 : Nat :=
  fastBlock! L 23500 39 0 0 136 8 vL00_144

private theorem pL00_136 :
    Nodes.pack ((L.drop 136).take 8) 23500 39 0 0 vL00_144 = vL00_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_136 : Nodes.pack (L.drop 136) 23500 39 0 0 0 = vL00_136 :=
  Nodes.suffix (start := 136) (count := 8) qL00_144 pL00_136

private noncomputable def vL00_128 : Nat :=
  fastBlock! L 23500 39 0 0 128 8 vL00_136

private theorem pL00_128 :
    Nodes.pack ((L.drop 128).take 8) 23500 39 0 0 vL00_136 = vL00_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_128 : Nodes.pack (L.drop 128) 23500 39 0 0 0 = vL00_128 :=
  Nodes.suffix (start := 128) (count := 8) qL00_136 pL00_128

private noncomputable def vL00_120 : Nat :=
  fastBlock! L 23500 39 0 0 120 8 vL00_128

private theorem pL00_120 :
    Nodes.pack ((L.drop 120).take 8) 23500 39 0 0 vL00_128 = vL00_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_120 : Nodes.pack (L.drop 120) 23500 39 0 0 0 = vL00_120 :=
  Nodes.suffix (start := 120) (count := 8) qL00_128 pL00_120

private noncomputable def vL00_112 : Nat :=
  fastBlock! L 23500 39 0 0 112 8 vL00_120

private theorem pL00_112 :
    Nodes.pack ((L.drop 112).take 8) 23500 39 0 0 vL00_120 = vL00_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_112 : Nodes.pack (L.drop 112) 23500 39 0 0 0 = vL00_112 :=
  Nodes.suffix (start := 112) (count := 8) qL00_120 pL00_112

private noncomputable def vL00_104 : Nat :=
  fastBlock! L 23500 39 0 0 104 8 vL00_112

private theorem pL00_104 :
    Nodes.pack ((L.drop 104).take 8) 23500 39 0 0 vL00_112 = vL00_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_104 : Nodes.pack (L.drop 104) 23500 39 0 0 0 = vL00_104 :=
  Nodes.suffix (start := 104) (count := 8) qL00_112 pL00_104

private noncomputable def vL00_96 : Nat :=
  fastBlock! L 23500 39 0 0 96 8 vL00_104

private theorem pL00_96 :
    Nodes.pack ((L.drop 96).take 8) 23500 39 0 0 vL00_104 = vL00_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_96 : Nodes.pack (L.drop 96) 23500 39 0 0 0 = vL00_96 :=
  Nodes.suffix (start := 96) (count := 8) qL00_104 pL00_96

private noncomputable def vL00_88 : Nat :=
  fastBlock! L 23500 39 0 0 88 8 vL00_96

private theorem pL00_88 :
    Nodes.pack ((L.drop 88).take 8) 23500 39 0 0 vL00_96 = vL00_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_88 : Nodes.pack (L.drop 88) 23500 39 0 0 0 = vL00_88 :=
  Nodes.suffix (start := 88) (count := 8) qL00_96 pL00_88

private noncomputable def vL00_80 : Nat :=
  fastBlock! L 23500 39 0 0 80 8 vL00_88

private theorem pL00_80 :
    Nodes.pack ((L.drop 80).take 8) 23500 39 0 0 vL00_88 = vL00_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_80 : Nodes.pack (L.drop 80) 23500 39 0 0 0 = vL00_80 :=
  Nodes.suffix (start := 80) (count := 8) qL00_88 pL00_80

private noncomputable def vL00_72 : Nat :=
  fastBlock! L 23500 39 0 0 72 8 vL00_80

private theorem pL00_72 :
    Nodes.pack ((L.drop 72).take 8) 23500 39 0 0 vL00_80 = vL00_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_72 : Nodes.pack (L.drop 72) 23500 39 0 0 0 = vL00_72 :=
  Nodes.suffix (start := 72) (count := 8) qL00_80 pL00_72

private noncomputable def vL00_64 : Nat :=
  fastBlock! L 23500 39 0 0 64 8 vL00_72

private theorem pL00_64 :
    Nodes.pack ((L.drop 64).take 8) 23500 39 0 0 vL00_72 = vL00_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_64 : Nodes.pack (L.drop 64) 23500 39 0 0 0 = vL00_64 :=
  Nodes.suffix (start := 64) (count := 8) qL00_72 pL00_64

private noncomputable def vL00_56 : Nat :=
  fastBlock! L 23500 39 0 0 56 8 vL00_64

private theorem pL00_56 :
    Nodes.pack ((L.drop 56).take 8) 23500 39 0 0 vL00_64 = vL00_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_56 : Nodes.pack (L.drop 56) 23500 39 0 0 0 = vL00_56 :=
  Nodes.suffix (start := 56) (count := 8) qL00_64 pL00_56

private noncomputable def vL00_48 : Nat :=
  fastBlock! L 23500 39 0 0 48 8 vL00_56

private theorem pL00_48 :
    Nodes.pack ((L.drop 48).take 8) 23500 39 0 0 vL00_56 = vL00_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_48 : Nodes.pack (L.drop 48) 23500 39 0 0 0 = vL00_48 :=
  Nodes.suffix (start := 48) (count := 8) qL00_56 pL00_48

private noncomputable def vL00_40 : Nat :=
  fastBlock! L 23500 39 0 0 40 8 vL00_48

private theorem pL00_40 :
    Nodes.pack ((L.drop 40).take 8) 23500 39 0 0 vL00_48 = vL00_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_40 : Nodes.pack (L.drop 40) 23500 39 0 0 0 = vL00_40 :=
  Nodes.suffix (start := 40) (count := 8) qL00_48 pL00_40

private noncomputable def vL00_32 : Nat :=
  fastBlock! L 23500 39 0 0 32 8 vL00_40

private theorem pL00_32 :
    Nodes.pack ((L.drop 32).take 8) 23500 39 0 0 vL00_40 = vL00_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_32 : Nodes.pack (L.drop 32) 23500 39 0 0 0 = vL00_32 :=
  Nodes.suffix (start := 32) (count := 8) qL00_40 pL00_32

private noncomputable def vL00_24 : Nat :=
  fastBlock! L 23500 39 0 0 24 8 vL00_32

private theorem pL00_24 :
    Nodes.pack ((L.drop 24).take 8) 23500 39 0 0 vL00_32 = vL00_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_24 : Nodes.pack (L.drop 24) 23500 39 0 0 0 = vL00_24 :=
  Nodes.suffix (start := 24) (count := 8) qL00_32 pL00_24

private noncomputable def vL00_16 : Nat :=
  fastBlock! L 23500 39 0 0 16 8 vL00_24

private theorem pL00_16 :
    Nodes.pack ((L.drop 16).take 8) 23500 39 0 0 vL00_24 = vL00_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_16 : Nodes.pack (L.drop 16) 23500 39 0 0 0 = vL00_16 :=
  Nodes.suffix (start := 16) (count := 8) qL00_24 pL00_16

private noncomputable def vL00_8 : Nat :=
  fastBlock! L 23500 39 0 0 8 8 vL00_16

private theorem pL00_8 :
    Nodes.pack ((L.drop 8).take 8) 23500 39 0 0 vL00_16 = vL00_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_8 : Nodes.pack (L.drop 8) 23500 39 0 0 0 = vL00_8 :=
  Nodes.suffix (start := 8) (count := 8) qL00_16 pL00_8

private noncomputable def vL00_0 : Nat :=
  fastBlock! L 23500 39 0 0 0 8 vL00_8

private theorem pL00_0 :
    Nodes.pack (L.take 8) 23500 39 0 0 vL00_8 = vL00_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL00_0 : Nodes.pack L 23500 39 0 0 0 = vL00_0 :=
  Nodes.first (count := 8) qL00_8 pL00_0

private noncomputable def vR00_232 : Nat :=
  fastBlock! R 23500 39 0 0 232 1 0

private theorem qR00_232 : Nodes.pack (R.drop 232) 23500 39 0 0 0 = vR00_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR00_224 : Nat :=
  fastBlock! R 23500 39 0 0 224 8 vR00_232

private theorem pR00_224 :
    Nodes.pack ((R.drop 224).take 8) 23500 39 0 0 vR00_232 = vR00_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_224 : Nodes.pack (R.drop 224) 23500 39 0 0 0 = vR00_224 :=
  Nodes.suffix (start := 224) (count := 8) qR00_232 pR00_224

private noncomputable def vR00_216 : Nat :=
  fastBlock! R 23500 39 0 0 216 8 vR00_224

private theorem pR00_216 :
    Nodes.pack ((R.drop 216).take 8) 23500 39 0 0 vR00_224 = vR00_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_216 : Nodes.pack (R.drop 216) 23500 39 0 0 0 = vR00_216 :=
  Nodes.suffix (start := 216) (count := 8) qR00_224 pR00_216

private noncomputable def vR00_208 : Nat :=
  fastBlock! R 23500 39 0 0 208 8 vR00_216

private theorem pR00_208 :
    Nodes.pack ((R.drop 208).take 8) 23500 39 0 0 vR00_216 = vR00_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_208 : Nodes.pack (R.drop 208) 23500 39 0 0 0 = vR00_208 :=
  Nodes.suffix (start := 208) (count := 8) qR00_216 pR00_208

private noncomputable def vR00_200 : Nat :=
  fastBlock! R 23500 39 0 0 200 8 vR00_208

private theorem pR00_200 :
    Nodes.pack ((R.drop 200).take 8) 23500 39 0 0 vR00_208 = vR00_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_200 : Nodes.pack (R.drop 200) 23500 39 0 0 0 = vR00_200 :=
  Nodes.suffix (start := 200) (count := 8) qR00_208 pR00_200

private noncomputable def vR00_192 : Nat :=
  fastBlock! R 23500 39 0 0 192 8 vR00_200

private theorem pR00_192 :
    Nodes.pack ((R.drop 192).take 8) 23500 39 0 0 vR00_200 = vR00_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_192 : Nodes.pack (R.drop 192) 23500 39 0 0 0 = vR00_192 :=
  Nodes.suffix (start := 192) (count := 8) qR00_200 pR00_192

private noncomputable def vR00_184 : Nat :=
  fastBlock! R 23500 39 0 0 184 8 vR00_192

private theorem pR00_184 :
    Nodes.pack ((R.drop 184).take 8) 23500 39 0 0 vR00_192 = vR00_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_184 : Nodes.pack (R.drop 184) 23500 39 0 0 0 = vR00_184 :=
  Nodes.suffix (start := 184) (count := 8) qR00_192 pR00_184

private noncomputable def vR00_176 : Nat :=
  fastBlock! R 23500 39 0 0 176 8 vR00_184

private theorem pR00_176 :
    Nodes.pack ((R.drop 176).take 8) 23500 39 0 0 vR00_184 = vR00_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_176 : Nodes.pack (R.drop 176) 23500 39 0 0 0 = vR00_176 :=
  Nodes.suffix (start := 176) (count := 8) qR00_184 pR00_176

private noncomputable def vR00_168 : Nat :=
  fastBlock! R 23500 39 0 0 168 8 vR00_176

private theorem pR00_168 :
    Nodes.pack ((R.drop 168).take 8) 23500 39 0 0 vR00_176 = vR00_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_168 : Nodes.pack (R.drop 168) 23500 39 0 0 0 = vR00_168 :=
  Nodes.suffix (start := 168) (count := 8) qR00_176 pR00_168

private noncomputable def vR00_160 : Nat :=
  fastBlock! R 23500 39 0 0 160 8 vR00_168

private theorem pR00_160 :
    Nodes.pack ((R.drop 160).take 8) 23500 39 0 0 vR00_168 = vR00_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_160 : Nodes.pack (R.drop 160) 23500 39 0 0 0 = vR00_160 :=
  Nodes.suffix (start := 160) (count := 8) qR00_168 pR00_160

private noncomputable def vR00_152 : Nat :=
  fastBlock! R 23500 39 0 0 152 8 vR00_160

private theorem pR00_152 :
    Nodes.pack ((R.drop 152).take 8) 23500 39 0 0 vR00_160 = vR00_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_152 : Nodes.pack (R.drop 152) 23500 39 0 0 0 = vR00_152 :=
  Nodes.suffix (start := 152) (count := 8) qR00_160 pR00_152

private noncomputable def vR00_144 : Nat :=
  fastBlock! R 23500 39 0 0 144 8 vR00_152

private theorem pR00_144 :
    Nodes.pack ((R.drop 144).take 8) 23500 39 0 0 vR00_152 = vR00_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_144 : Nodes.pack (R.drop 144) 23500 39 0 0 0 = vR00_144 :=
  Nodes.suffix (start := 144) (count := 8) qR00_152 pR00_144

private noncomputable def vR00_136 : Nat :=
  fastBlock! R 23500 39 0 0 136 8 vR00_144

private theorem pR00_136 :
    Nodes.pack ((R.drop 136).take 8) 23500 39 0 0 vR00_144 = vR00_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_136 : Nodes.pack (R.drop 136) 23500 39 0 0 0 = vR00_136 :=
  Nodes.suffix (start := 136) (count := 8) qR00_144 pR00_136

private noncomputable def vR00_128 : Nat :=
  fastBlock! R 23500 39 0 0 128 8 vR00_136

private theorem pR00_128 :
    Nodes.pack ((R.drop 128).take 8) 23500 39 0 0 vR00_136 = vR00_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_128 : Nodes.pack (R.drop 128) 23500 39 0 0 0 = vR00_128 :=
  Nodes.suffix (start := 128) (count := 8) qR00_136 pR00_128

private noncomputable def vR00_120 : Nat :=
  fastBlock! R 23500 39 0 0 120 8 vR00_128

private theorem pR00_120 :
    Nodes.pack ((R.drop 120).take 8) 23500 39 0 0 vR00_128 = vR00_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_120 : Nodes.pack (R.drop 120) 23500 39 0 0 0 = vR00_120 :=
  Nodes.suffix (start := 120) (count := 8) qR00_128 pR00_120

private noncomputable def vR00_112 : Nat :=
  fastBlock! R 23500 39 0 0 112 8 vR00_120

private theorem pR00_112 :
    Nodes.pack ((R.drop 112).take 8) 23500 39 0 0 vR00_120 = vR00_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_112 : Nodes.pack (R.drop 112) 23500 39 0 0 0 = vR00_112 :=
  Nodes.suffix (start := 112) (count := 8) qR00_120 pR00_112

private noncomputable def vR00_104 : Nat :=
  fastBlock! R 23500 39 0 0 104 8 vR00_112

private theorem pR00_104 :
    Nodes.pack ((R.drop 104).take 8) 23500 39 0 0 vR00_112 = vR00_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_104 : Nodes.pack (R.drop 104) 23500 39 0 0 0 = vR00_104 :=
  Nodes.suffix (start := 104) (count := 8) qR00_112 pR00_104

private noncomputable def vR00_96 : Nat :=
  fastBlock! R 23500 39 0 0 96 8 vR00_104

private theorem pR00_96 :
    Nodes.pack ((R.drop 96).take 8) 23500 39 0 0 vR00_104 = vR00_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_96 : Nodes.pack (R.drop 96) 23500 39 0 0 0 = vR00_96 :=
  Nodes.suffix (start := 96) (count := 8) qR00_104 pR00_96

private noncomputable def vR00_88 : Nat :=
  fastBlock! R 23500 39 0 0 88 8 vR00_96

private theorem pR00_88 :
    Nodes.pack ((R.drop 88).take 8) 23500 39 0 0 vR00_96 = vR00_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_88 : Nodes.pack (R.drop 88) 23500 39 0 0 0 = vR00_88 :=
  Nodes.suffix (start := 88) (count := 8) qR00_96 pR00_88

private noncomputable def vR00_80 : Nat :=
  fastBlock! R 23500 39 0 0 80 8 vR00_88

private theorem pR00_80 :
    Nodes.pack ((R.drop 80).take 8) 23500 39 0 0 vR00_88 = vR00_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_80 : Nodes.pack (R.drop 80) 23500 39 0 0 0 = vR00_80 :=
  Nodes.suffix (start := 80) (count := 8) qR00_88 pR00_80

private noncomputable def vR00_72 : Nat :=
  fastBlock! R 23500 39 0 0 72 8 vR00_80

private theorem pR00_72 :
    Nodes.pack ((R.drop 72).take 8) 23500 39 0 0 vR00_80 = vR00_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_72 : Nodes.pack (R.drop 72) 23500 39 0 0 0 = vR00_72 :=
  Nodes.suffix (start := 72) (count := 8) qR00_80 pR00_72

private noncomputable def vR00_64 : Nat :=
  fastBlock! R 23500 39 0 0 64 8 vR00_72

private theorem pR00_64 :
    Nodes.pack ((R.drop 64).take 8) 23500 39 0 0 vR00_72 = vR00_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_64 : Nodes.pack (R.drop 64) 23500 39 0 0 0 = vR00_64 :=
  Nodes.suffix (start := 64) (count := 8) qR00_72 pR00_64

private noncomputable def vR00_56 : Nat :=
  fastBlock! R 23500 39 0 0 56 8 vR00_64

private theorem pR00_56 :
    Nodes.pack ((R.drop 56).take 8) 23500 39 0 0 vR00_64 = vR00_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_56 : Nodes.pack (R.drop 56) 23500 39 0 0 0 = vR00_56 :=
  Nodes.suffix (start := 56) (count := 8) qR00_64 pR00_56

private noncomputable def vR00_48 : Nat :=
  fastBlock! R 23500 39 0 0 48 8 vR00_56

private theorem pR00_48 :
    Nodes.pack ((R.drop 48).take 8) 23500 39 0 0 vR00_56 = vR00_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_48 : Nodes.pack (R.drop 48) 23500 39 0 0 0 = vR00_48 :=
  Nodes.suffix (start := 48) (count := 8) qR00_56 pR00_48

private noncomputable def vR00_40 : Nat :=
  fastBlock! R 23500 39 0 0 40 8 vR00_48

private theorem pR00_40 :
    Nodes.pack ((R.drop 40).take 8) 23500 39 0 0 vR00_48 = vR00_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_40 : Nodes.pack (R.drop 40) 23500 39 0 0 0 = vR00_40 :=
  Nodes.suffix (start := 40) (count := 8) qR00_48 pR00_40

private noncomputable def vR00_32 : Nat :=
  fastBlock! R 23500 39 0 0 32 8 vR00_40

private theorem pR00_32 :
    Nodes.pack ((R.drop 32).take 8) 23500 39 0 0 vR00_40 = vR00_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_32 : Nodes.pack (R.drop 32) 23500 39 0 0 0 = vR00_32 :=
  Nodes.suffix (start := 32) (count := 8) qR00_40 pR00_32

private noncomputable def vR00_24 : Nat :=
  fastBlock! R 23500 39 0 0 24 8 vR00_32

private theorem pR00_24 :
    Nodes.pack ((R.drop 24).take 8) 23500 39 0 0 vR00_32 = vR00_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_24 : Nodes.pack (R.drop 24) 23500 39 0 0 0 = vR00_24 :=
  Nodes.suffix (start := 24) (count := 8) qR00_32 pR00_24

private noncomputable def vR00_16 : Nat :=
  fastBlock! R 23500 39 0 0 16 8 vR00_24

private theorem pR00_16 :
    Nodes.pack ((R.drop 16).take 8) 23500 39 0 0 vR00_24 = vR00_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_16 : Nodes.pack (R.drop 16) 23500 39 0 0 0 = vR00_16 :=
  Nodes.suffix (start := 16) (count := 8) qR00_24 pR00_16

private noncomputable def vR00_8 : Nat :=
  fastBlock! R 23500 39 0 0 8 8 vR00_16

private theorem pR00_8 :
    Nodes.pack ((R.drop 8).take 8) 23500 39 0 0 vR00_16 = vR00_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_8 : Nodes.pack (R.drop 8) 23500 39 0 0 0 = vR00_8 :=
  Nodes.suffix (start := 8) (count := 8) qR00_16 pR00_8

private noncomputable def vR00_0 : Nat :=
  fastBlock! R 23500 39 0 0 0 8 vR00_8

private theorem pR00_0 :
    Nodes.pack (R.take 8) 23500 39 0 0 vR00_8 = vR00_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR00_0 : Nodes.pack R 23500 39 0 0 0 = vR00_0 :=
  Nodes.first (count := 8) qR00_8 pR00_0

theorem verifyA00 : Nodes.widePack L 23500 39 0 0 0 = Nodes.widePack R 23500 39 0 0 0 := by
  exact (Nodes.widePack_eq L 23500 39 0 0 0).trans
    (qL00_0.trans ((show vL00_0 = vR00_0 from rfl).trans
      (qR00_0.symm.trans (Nodes.widePack_eq R 23500 39 0 0 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
