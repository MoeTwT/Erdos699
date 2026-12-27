module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232AData

/-!
# Taylor check at (2, 4) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL24_232 : Nat :=
  fastBlock! L 23500 41 2 4 232 1 0

private theorem qL24_232 : Nodes.pack (L.drop 232) 23500 41 2 4 0 = vL24_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL24_224 : Nat :=
  fastBlock! L 23500 41 2 4 224 8 vL24_232

private theorem pL24_224 :
    Nodes.pack ((L.drop 224).take 8) 23500 41 2 4 vL24_232 = vL24_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_224 : Nodes.pack (L.drop 224) 23500 41 2 4 0 = vL24_224 :=
  Nodes.suffix (start := 224) (count := 8) qL24_232 pL24_224

private noncomputable def vL24_216 : Nat :=
  fastBlock! L 23500 41 2 4 216 8 vL24_224

private theorem pL24_216 :
    Nodes.pack ((L.drop 216).take 8) 23500 41 2 4 vL24_224 = vL24_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_216 : Nodes.pack (L.drop 216) 23500 41 2 4 0 = vL24_216 :=
  Nodes.suffix (start := 216) (count := 8) qL24_224 pL24_216

private noncomputable def vL24_208 : Nat :=
  fastBlock! L 23500 41 2 4 208 8 vL24_216

private theorem pL24_208 :
    Nodes.pack ((L.drop 208).take 8) 23500 41 2 4 vL24_216 = vL24_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_208 : Nodes.pack (L.drop 208) 23500 41 2 4 0 = vL24_208 :=
  Nodes.suffix (start := 208) (count := 8) qL24_216 pL24_208

private noncomputable def vL24_200 : Nat :=
  fastBlock! L 23500 41 2 4 200 8 vL24_208

private theorem pL24_200 :
    Nodes.pack ((L.drop 200).take 8) 23500 41 2 4 vL24_208 = vL24_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_200 : Nodes.pack (L.drop 200) 23500 41 2 4 0 = vL24_200 :=
  Nodes.suffix (start := 200) (count := 8) qL24_208 pL24_200

private noncomputable def vL24_192 : Nat :=
  fastBlock! L 23500 41 2 4 192 8 vL24_200

private theorem pL24_192 :
    Nodes.pack ((L.drop 192).take 8) 23500 41 2 4 vL24_200 = vL24_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_192 : Nodes.pack (L.drop 192) 23500 41 2 4 0 = vL24_192 :=
  Nodes.suffix (start := 192) (count := 8) qL24_200 pL24_192

private noncomputable def vL24_184 : Nat :=
  fastBlock! L 23500 41 2 4 184 8 vL24_192

private theorem pL24_184 :
    Nodes.pack ((L.drop 184).take 8) 23500 41 2 4 vL24_192 = vL24_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_184 : Nodes.pack (L.drop 184) 23500 41 2 4 0 = vL24_184 :=
  Nodes.suffix (start := 184) (count := 8) qL24_192 pL24_184

private noncomputable def vL24_176 : Nat :=
  fastBlock! L 23500 41 2 4 176 8 vL24_184

private theorem pL24_176 :
    Nodes.pack ((L.drop 176).take 8) 23500 41 2 4 vL24_184 = vL24_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_176 : Nodes.pack (L.drop 176) 23500 41 2 4 0 = vL24_176 :=
  Nodes.suffix (start := 176) (count := 8) qL24_184 pL24_176

private noncomputable def vL24_168 : Nat :=
  fastBlock! L 23500 41 2 4 168 8 vL24_176

private theorem pL24_168 :
    Nodes.pack ((L.drop 168).take 8) 23500 41 2 4 vL24_176 = vL24_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_168 : Nodes.pack (L.drop 168) 23500 41 2 4 0 = vL24_168 :=
  Nodes.suffix (start := 168) (count := 8) qL24_176 pL24_168

private noncomputable def vL24_160 : Nat :=
  fastBlock! L 23500 41 2 4 160 8 vL24_168

private theorem pL24_160 :
    Nodes.pack ((L.drop 160).take 8) 23500 41 2 4 vL24_168 = vL24_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_160 : Nodes.pack (L.drop 160) 23500 41 2 4 0 = vL24_160 :=
  Nodes.suffix (start := 160) (count := 8) qL24_168 pL24_160

private noncomputable def vL24_152 : Nat :=
  fastBlock! L 23500 41 2 4 152 8 vL24_160

private theorem pL24_152 :
    Nodes.pack ((L.drop 152).take 8) 23500 41 2 4 vL24_160 = vL24_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_152 : Nodes.pack (L.drop 152) 23500 41 2 4 0 = vL24_152 :=
  Nodes.suffix (start := 152) (count := 8) qL24_160 pL24_152

private noncomputable def vL24_144 : Nat :=
  fastBlock! L 23500 41 2 4 144 8 vL24_152

private theorem pL24_144 :
    Nodes.pack ((L.drop 144).take 8) 23500 41 2 4 vL24_152 = vL24_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_144 : Nodes.pack (L.drop 144) 23500 41 2 4 0 = vL24_144 :=
  Nodes.suffix (start := 144) (count := 8) qL24_152 pL24_144

private noncomputable def vL24_136 : Nat :=
  fastBlock! L 23500 41 2 4 136 8 vL24_144

private theorem pL24_136 :
    Nodes.pack ((L.drop 136).take 8) 23500 41 2 4 vL24_144 = vL24_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_136 : Nodes.pack (L.drop 136) 23500 41 2 4 0 = vL24_136 :=
  Nodes.suffix (start := 136) (count := 8) qL24_144 pL24_136

private noncomputable def vL24_128 : Nat :=
  fastBlock! L 23500 41 2 4 128 8 vL24_136

private theorem pL24_128 :
    Nodes.pack ((L.drop 128).take 8) 23500 41 2 4 vL24_136 = vL24_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_128 : Nodes.pack (L.drop 128) 23500 41 2 4 0 = vL24_128 :=
  Nodes.suffix (start := 128) (count := 8) qL24_136 pL24_128

private noncomputable def vL24_120 : Nat :=
  fastBlock! L 23500 41 2 4 120 8 vL24_128

private theorem pL24_120 :
    Nodes.pack ((L.drop 120).take 8) 23500 41 2 4 vL24_128 = vL24_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_120 : Nodes.pack (L.drop 120) 23500 41 2 4 0 = vL24_120 :=
  Nodes.suffix (start := 120) (count := 8) qL24_128 pL24_120

private noncomputable def vL24_112 : Nat :=
  fastBlock! L 23500 41 2 4 112 8 vL24_120

private theorem pL24_112 :
    Nodes.pack ((L.drop 112).take 8) 23500 41 2 4 vL24_120 = vL24_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_112 : Nodes.pack (L.drop 112) 23500 41 2 4 0 = vL24_112 :=
  Nodes.suffix (start := 112) (count := 8) qL24_120 pL24_112

private noncomputable def vL24_104 : Nat :=
  fastBlock! L 23500 41 2 4 104 8 vL24_112

private theorem pL24_104 :
    Nodes.pack ((L.drop 104).take 8) 23500 41 2 4 vL24_112 = vL24_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_104 : Nodes.pack (L.drop 104) 23500 41 2 4 0 = vL24_104 :=
  Nodes.suffix (start := 104) (count := 8) qL24_112 pL24_104

private noncomputable def vL24_96 : Nat :=
  fastBlock! L 23500 41 2 4 96 8 vL24_104

private theorem pL24_96 :
    Nodes.pack ((L.drop 96).take 8) 23500 41 2 4 vL24_104 = vL24_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_96 : Nodes.pack (L.drop 96) 23500 41 2 4 0 = vL24_96 :=
  Nodes.suffix (start := 96) (count := 8) qL24_104 pL24_96

private noncomputable def vL24_88 : Nat :=
  fastBlock! L 23500 41 2 4 88 8 vL24_96

private theorem pL24_88 :
    Nodes.pack ((L.drop 88).take 8) 23500 41 2 4 vL24_96 = vL24_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_88 : Nodes.pack (L.drop 88) 23500 41 2 4 0 = vL24_88 :=
  Nodes.suffix (start := 88) (count := 8) qL24_96 pL24_88

private noncomputable def vL24_80 : Nat :=
  fastBlock! L 23500 41 2 4 80 8 vL24_88

private theorem pL24_80 :
    Nodes.pack ((L.drop 80).take 8) 23500 41 2 4 vL24_88 = vL24_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_80 : Nodes.pack (L.drop 80) 23500 41 2 4 0 = vL24_80 :=
  Nodes.suffix (start := 80) (count := 8) qL24_88 pL24_80

private noncomputable def vL24_72 : Nat :=
  fastBlock! L 23500 41 2 4 72 8 vL24_80

private theorem pL24_72 :
    Nodes.pack ((L.drop 72).take 8) 23500 41 2 4 vL24_80 = vL24_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_72 : Nodes.pack (L.drop 72) 23500 41 2 4 0 = vL24_72 :=
  Nodes.suffix (start := 72) (count := 8) qL24_80 pL24_72

private noncomputable def vL24_64 : Nat :=
  fastBlock! L 23500 41 2 4 64 8 vL24_72

private theorem pL24_64 :
    Nodes.pack ((L.drop 64).take 8) 23500 41 2 4 vL24_72 = vL24_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_64 : Nodes.pack (L.drop 64) 23500 41 2 4 0 = vL24_64 :=
  Nodes.suffix (start := 64) (count := 8) qL24_72 pL24_64

private noncomputable def vL24_56 : Nat :=
  fastBlock! L 23500 41 2 4 56 8 vL24_64

private theorem pL24_56 :
    Nodes.pack ((L.drop 56).take 8) 23500 41 2 4 vL24_64 = vL24_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_56 : Nodes.pack (L.drop 56) 23500 41 2 4 0 = vL24_56 :=
  Nodes.suffix (start := 56) (count := 8) qL24_64 pL24_56

private noncomputable def vL24_48 : Nat :=
  fastBlock! L 23500 41 2 4 48 8 vL24_56

private theorem pL24_48 :
    Nodes.pack ((L.drop 48).take 8) 23500 41 2 4 vL24_56 = vL24_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_48 : Nodes.pack (L.drop 48) 23500 41 2 4 0 = vL24_48 :=
  Nodes.suffix (start := 48) (count := 8) qL24_56 pL24_48

private noncomputable def vL24_40 : Nat :=
  fastBlock! L 23500 41 2 4 40 8 vL24_48

private theorem pL24_40 :
    Nodes.pack ((L.drop 40).take 8) 23500 41 2 4 vL24_48 = vL24_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_40 : Nodes.pack (L.drop 40) 23500 41 2 4 0 = vL24_40 :=
  Nodes.suffix (start := 40) (count := 8) qL24_48 pL24_40

private noncomputable def vL24_32 : Nat :=
  fastBlock! L 23500 41 2 4 32 8 vL24_40

private theorem pL24_32 :
    Nodes.pack ((L.drop 32).take 8) 23500 41 2 4 vL24_40 = vL24_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_32 : Nodes.pack (L.drop 32) 23500 41 2 4 0 = vL24_32 :=
  Nodes.suffix (start := 32) (count := 8) qL24_40 pL24_32

private noncomputable def vL24_24 : Nat :=
  fastBlock! L 23500 41 2 4 24 8 vL24_32

private theorem pL24_24 :
    Nodes.pack ((L.drop 24).take 8) 23500 41 2 4 vL24_32 = vL24_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_24 : Nodes.pack (L.drop 24) 23500 41 2 4 0 = vL24_24 :=
  Nodes.suffix (start := 24) (count := 8) qL24_32 pL24_24

private noncomputable def vL24_16 : Nat :=
  fastBlock! L 23500 41 2 4 16 8 vL24_24

private theorem pL24_16 :
    Nodes.pack ((L.drop 16).take 8) 23500 41 2 4 vL24_24 = vL24_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_16 : Nodes.pack (L.drop 16) 23500 41 2 4 0 = vL24_16 :=
  Nodes.suffix (start := 16) (count := 8) qL24_24 pL24_16

private noncomputable def vL24_8 : Nat :=
  fastBlock! L 23500 41 2 4 8 8 vL24_16

private theorem pL24_8 :
    Nodes.pack ((L.drop 8).take 8) 23500 41 2 4 vL24_16 = vL24_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_8 : Nodes.pack (L.drop 8) 23500 41 2 4 0 = vL24_8 :=
  Nodes.suffix (start := 8) (count := 8) qL24_16 pL24_8

private noncomputable def vL24_0 : Nat :=
  fastBlock! L 23500 41 2 4 0 8 vL24_8

private theorem pL24_0 :
    Nodes.pack (L.take 8) 23500 41 2 4 vL24_8 = vL24_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_0 : Nodes.pack L 23500 41 2 4 0 = vL24_0 :=
  Nodes.first (count := 8) qL24_8 pL24_0

private noncomputable def vR24_232 : Nat :=
  fastBlock! R 23500 41 2 4 232 1 0

private theorem qR24_232 : Nodes.pack (R.drop 232) 23500 41 2 4 0 = vR24_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR24_224 : Nat :=
  fastBlock! R 23500 41 2 4 224 8 vR24_232

private theorem pR24_224 :
    Nodes.pack ((R.drop 224).take 8) 23500 41 2 4 vR24_232 = vR24_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_224 : Nodes.pack (R.drop 224) 23500 41 2 4 0 = vR24_224 :=
  Nodes.suffix (start := 224) (count := 8) qR24_232 pR24_224

private noncomputable def vR24_216 : Nat :=
  fastBlock! R 23500 41 2 4 216 8 vR24_224

private theorem pR24_216 :
    Nodes.pack ((R.drop 216).take 8) 23500 41 2 4 vR24_224 = vR24_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_216 : Nodes.pack (R.drop 216) 23500 41 2 4 0 = vR24_216 :=
  Nodes.suffix (start := 216) (count := 8) qR24_224 pR24_216

private noncomputable def vR24_208 : Nat :=
  fastBlock! R 23500 41 2 4 208 8 vR24_216

private theorem pR24_208 :
    Nodes.pack ((R.drop 208).take 8) 23500 41 2 4 vR24_216 = vR24_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_208 : Nodes.pack (R.drop 208) 23500 41 2 4 0 = vR24_208 :=
  Nodes.suffix (start := 208) (count := 8) qR24_216 pR24_208

private noncomputable def vR24_200 : Nat :=
  fastBlock! R 23500 41 2 4 200 8 vR24_208

private theorem pR24_200 :
    Nodes.pack ((R.drop 200).take 8) 23500 41 2 4 vR24_208 = vR24_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_200 : Nodes.pack (R.drop 200) 23500 41 2 4 0 = vR24_200 :=
  Nodes.suffix (start := 200) (count := 8) qR24_208 pR24_200

private noncomputable def vR24_192 : Nat :=
  fastBlock! R 23500 41 2 4 192 8 vR24_200

private theorem pR24_192 :
    Nodes.pack ((R.drop 192).take 8) 23500 41 2 4 vR24_200 = vR24_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_192 : Nodes.pack (R.drop 192) 23500 41 2 4 0 = vR24_192 :=
  Nodes.suffix (start := 192) (count := 8) qR24_200 pR24_192

private noncomputable def vR24_184 : Nat :=
  fastBlock! R 23500 41 2 4 184 8 vR24_192

private theorem pR24_184 :
    Nodes.pack ((R.drop 184).take 8) 23500 41 2 4 vR24_192 = vR24_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_184 : Nodes.pack (R.drop 184) 23500 41 2 4 0 = vR24_184 :=
  Nodes.suffix (start := 184) (count := 8) qR24_192 pR24_184

private noncomputable def vR24_176 : Nat :=
  fastBlock! R 23500 41 2 4 176 8 vR24_184

private theorem pR24_176 :
    Nodes.pack ((R.drop 176).take 8) 23500 41 2 4 vR24_184 = vR24_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_176 : Nodes.pack (R.drop 176) 23500 41 2 4 0 = vR24_176 :=
  Nodes.suffix (start := 176) (count := 8) qR24_184 pR24_176

private noncomputable def vR24_168 : Nat :=
  fastBlock! R 23500 41 2 4 168 8 vR24_176

private theorem pR24_168 :
    Nodes.pack ((R.drop 168).take 8) 23500 41 2 4 vR24_176 = vR24_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_168 : Nodes.pack (R.drop 168) 23500 41 2 4 0 = vR24_168 :=
  Nodes.suffix (start := 168) (count := 8) qR24_176 pR24_168

private noncomputable def vR24_160 : Nat :=
  fastBlock! R 23500 41 2 4 160 8 vR24_168

private theorem pR24_160 :
    Nodes.pack ((R.drop 160).take 8) 23500 41 2 4 vR24_168 = vR24_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_160 : Nodes.pack (R.drop 160) 23500 41 2 4 0 = vR24_160 :=
  Nodes.suffix (start := 160) (count := 8) qR24_168 pR24_160

private noncomputable def vR24_152 : Nat :=
  fastBlock! R 23500 41 2 4 152 8 vR24_160

private theorem pR24_152 :
    Nodes.pack ((R.drop 152).take 8) 23500 41 2 4 vR24_160 = vR24_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_152 : Nodes.pack (R.drop 152) 23500 41 2 4 0 = vR24_152 :=
  Nodes.suffix (start := 152) (count := 8) qR24_160 pR24_152

private noncomputable def vR24_144 : Nat :=
  fastBlock! R 23500 41 2 4 144 8 vR24_152

private theorem pR24_144 :
    Nodes.pack ((R.drop 144).take 8) 23500 41 2 4 vR24_152 = vR24_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_144 : Nodes.pack (R.drop 144) 23500 41 2 4 0 = vR24_144 :=
  Nodes.suffix (start := 144) (count := 8) qR24_152 pR24_144

private noncomputable def vR24_136 : Nat :=
  fastBlock! R 23500 41 2 4 136 8 vR24_144

private theorem pR24_136 :
    Nodes.pack ((R.drop 136).take 8) 23500 41 2 4 vR24_144 = vR24_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_136 : Nodes.pack (R.drop 136) 23500 41 2 4 0 = vR24_136 :=
  Nodes.suffix (start := 136) (count := 8) qR24_144 pR24_136

private noncomputable def vR24_128 : Nat :=
  fastBlock! R 23500 41 2 4 128 8 vR24_136

private theorem pR24_128 :
    Nodes.pack ((R.drop 128).take 8) 23500 41 2 4 vR24_136 = vR24_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_128 : Nodes.pack (R.drop 128) 23500 41 2 4 0 = vR24_128 :=
  Nodes.suffix (start := 128) (count := 8) qR24_136 pR24_128

private noncomputable def vR24_120 : Nat :=
  fastBlock! R 23500 41 2 4 120 8 vR24_128

private theorem pR24_120 :
    Nodes.pack ((R.drop 120).take 8) 23500 41 2 4 vR24_128 = vR24_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_120 : Nodes.pack (R.drop 120) 23500 41 2 4 0 = vR24_120 :=
  Nodes.suffix (start := 120) (count := 8) qR24_128 pR24_120

private noncomputable def vR24_112 : Nat :=
  fastBlock! R 23500 41 2 4 112 8 vR24_120

private theorem pR24_112 :
    Nodes.pack ((R.drop 112).take 8) 23500 41 2 4 vR24_120 = vR24_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_112 : Nodes.pack (R.drop 112) 23500 41 2 4 0 = vR24_112 :=
  Nodes.suffix (start := 112) (count := 8) qR24_120 pR24_112

private noncomputable def vR24_104 : Nat :=
  fastBlock! R 23500 41 2 4 104 8 vR24_112

private theorem pR24_104 :
    Nodes.pack ((R.drop 104).take 8) 23500 41 2 4 vR24_112 = vR24_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_104 : Nodes.pack (R.drop 104) 23500 41 2 4 0 = vR24_104 :=
  Nodes.suffix (start := 104) (count := 8) qR24_112 pR24_104

private noncomputable def vR24_96 : Nat :=
  fastBlock! R 23500 41 2 4 96 8 vR24_104

private theorem pR24_96 :
    Nodes.pack ((R.drop 96).take 8) 23500 41 2 4 vR24_104 = vR24_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_96 : Nodes.pack (R.drop 96) 23500 41 2 4 0 = vR24_96 :=
  Nodes.suffix (start := 96) (count := 8) qR24_104 pR24_96

private noncomputable def vR24_88 : Nat :=
  fastBlock! R 23500 41 2 4 88 8 vR24_96

private theorem pR24_88 :
    Nodes.pack ((R.drop 88).take 8) 23500 41 2 4 vR24_96 = vR24_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_88 : Nodes.pack (R.drop 88) 23500 41 2 4 0 = vR24_88 :=
  Nodes.suffix (start := 88) (count := 8) qR24_96 pR24_88

private noncomputable def vR24_80 : Nat :=
  fastBlock! R 23500 41 2 4 80 8 vR24_88

private theorem pR24_80 :
    Nodes.pack ((R.drop 80).take 8) 23500 41 2 4 vR24_88 = vR24_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_80 : Nodes.pack (R.drop 80) 23500 41 2 4 0 = vR24_80 :=
  Nodes.suffix (start := 80) (count := 8) qR24_88 pR24_80

private noncomputable def vR24_72 : Nat :=
  fastBlock! R 23500 41 2 4 72 8 vR24_80

private theorem pR24_72 :
    Nodes.pack ((R.drop 72).take 8) 23500 41 2 4 vR24_80 = vR24_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_72 : Nodes.pack (R.drop 72) 23500 41 2 4 0 = vR24_72 :=
  Nodes.suffix (start := 72) (count := 8) qR24_80 pR24_72

private noncomputable def vR24_64 : Nat :=
  fastBlock! R 23500 41 2 4 64 8 vR24_72

private theorem pR24_64 :
    Nodes.pack ((R.drop 64).take 8) 23500 41 2 4 vR24_72 = vR24_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_64 : Nodes.pack (R.drop 64) 23500 41 2 4 0 = vR24_64 :=
  Nodes.suffix (start := 64) (count := 8) qR24_72 pR24_64

private noncomputable def vR24_56 : Nat :=
  fastBlock! R 23500 41 2 4 56 8 vR24_64

private theorem pR24_56 :
    Nodes.pack ((R.drop 56).take 8) 23500 41 2 4 vR24_64 = vR24_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_56 : Nodes.pack (R.drop 56) 23500 41 2 4 0 = vR24_56 :=
  Nodes.suffix (start := 56) (count := 8) qR24_64 pR24_56

private noncomputable def vR24_48 : Nat :=
  fastBlock! R 23500 41 2 4 48 8 vR24_56

private theorem pR24_48 :
    Nodes.pack ((R.drop 48).take 8) 23500 41 2 4 vR24_56 = vR24_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_48 : Nodes.pack (R.drop 48) 23500 41 2 4 0 = vR24_48 :=
  Nodes.suffix (start := 48) (count := 8) qR24_56 pR24_48

private noncomputable def vR24_40 : Nat :=
  fastBlock! R 23500 41 2 4 40 8 vR24_48

private theorem pR24_40 :
    Nodes.pack ((R.drop 40).take 8) 23500 41 2 4 vR24_48 = vR24_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_40 : Nodes.pack (R.drop 40) 23500 41 2 4 0 = vR24_40 :=
  Nodes.suffix (start := 40) (count := 8) qR24_48 pR24_40

private noncomputable def vR24_32 : Nat :=
  fastBlock! R 23500 41 2 4 32 8 vR24_40

private theorem pR24_32 :
    Nodes.pack ((R.drop 32).take 8) 23500 41 2 4 vR24_40 = vR24_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_32 : Nodes.pack (R.drop 32) 23500 41 2 4 0 = vR24_32 :=
  Nodes.suffix (start := 32) (count := 8) qR24_40 pR24_32

private noncomputable def vR24_24 : Nat :=
  fastBlock! R 23500 41 2 4 24 8 vR24_32

private theorem pR24_24 :
    Nodes.pack ((R.drop 24).take 8) 23500 41 2 4 vR24_32 = vR24_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_24 : Nodes.pack (R.drop 24) 23500 41 2 4 0 = vR24_24 :=
  Nodes.suffix (start := 24) (count := 8) qR24_32 pR24_24

private noncomputable def vR24_16 : Nat :=
  fastBlock! R 23500 41 2 4 16 8 vR24_24

private theorem pR24_16 :
    Nodes.pack ((R.drop 16).take 8) 23500 41 2 4 vR24_24 = vR24_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_16 : Nodes.pack (R.drop 16) 23500 41 2 4 0 = vR24_16 :=
  Nodes.suffix (start := 16) (count := 8) qR24_24 pR24_16

private noncomputable def vR24_8 : Nat :=
  fastBlock! R 23500 41 2 4 8 8 vR24_16

private theorem pR24_8 :
    Nodes.pack ((R.drop 8).take 8) 23500 41 2 4 vR24_16 = vR24_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_8 : Nodes.pack (R.drop 8) 23500 41 2 4 0 = vR24_8 :=
  Nodes.suffix (start := 8) (count := 8) qR24_16 pR24_8

private noncomputable def vR24_0 : Nat :=
  fastBlock! R 23500 41 2 4 0 8 vR24_8

private theorem pR24_0 :
    Nodes.pack (R.take 8) 23500 41 2 4 vR24_8 = vR24_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_0 : Nodes.pack R 23500 41 2 4 0 = vR24_0 :=
  Nodes.first (count := 8) qR24_8 pR24_0

theorem verifyA24 : Nodes.widePack L 23500 41 2 4 0 = Nodes.widePack R 23500 41 2 4 0 := by
  exact (Nodes.widePack_eq L 23500 41 2 4 0).trans
    (qL24_0.trans ((show vL24_0 = vR24_0 from rfl).trans
      (qR24_0.symm.trans (Nodes.widePack_eq R 23500 41 2 4 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
